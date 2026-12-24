/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.BootLevelKeys.ExpandKey
import Keystore2Verify.Proofs.BootLevelKeys.AesKey
import Keystore2Verify.Proofs.BootLevelKeys.Finish

/-!
# Regression tests for `BootLevelKeyCache::{expand_key_spec, aes_key_spec}` and `finish_spec`

Tests contrasting the previous unconstrained `get_hkdf_key` ghost specifications with the
exported `GetHkdfKeyContract`-strengthened `expand_key_spec`, `aes_key_spec`, and `finish_spec`:
1. Wrong-answer rejection directly via `expand_key_spec` and `aes_key_spec`: rejecting `Ok none`
   on an accessible level-0 cache, rejecting an unextended 1-entry cache when expanding level 2,
   and restricting `Err e'` to `ErrRoot.crypto ce`.
2. Caller fact directly chaining `finish_spec` into `aes_key_spec`: after `finish` clears the
   cache (`view cache = []`), an inaccessible lookup yields `(Ok none, s_fin)` with no extra
   `get_hkdf_key` totality hypothesis.
3. Parametric witness satisfying `BootLevelKeys.GetHkdfKeyAssumption` showing the test premises
   are jointly satisfiable.
-/

namespace Keystore2Verify.Tests.BootLevelKeys.ExpandAndAes
open Aeneas Aeneas.Std Result keystore2 keystore2.boot_level_keys
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.BootLevelKeys
open keystore2.boot_level_keys.BootLevelKeyCache
open keystore2.keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8 renaming
  deref → zvecDeref

private theorem hkdfAdvanceChain_length {Z : Type} {deref : Z → Result (Slice Std.U8)}
    {expand : Std.Usize → Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result Z keystore2_crypto.error.Error)}
    {prev : Z} {n : Nat} {extra : List Z}
    (h : HkdfAdvanceChain deref expand prev n extra) : extra.length = n := by
  induction h with
  | zero _ => rfl
  | succ _ _ _ ih => simp only [List.length_cons, ih]

/-- Previous postcondition of `expand_key_spec` parameterized by an unconstrained ghost `r0`. -/
private def oldExpandPost (root : anyhow.Error → ErrRoot) (self1 : BootLevelKeyCache)
    (out_len : Std.Usize) (info : Slice Std.U8)
    (r0 : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error)
    (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error ×
      BootLevelKeyCache) : Prop :=
  result.2 = self1 ∧
  match r0 with
  | .Err e => ∃ e', result.1 = .Err e' ∧ root e' = root e
  | .Ok none => result.1 = .Ok none
  | .Ok (some k) =>
    ∃ sl, zvecDeref k = ok sl ∧
      match result.1 with
      | .Ok (some z) =>
        keystore2_crypto.hkdf_expand out_len sl info = ok (.Ok z) ∧
        ∃ s, zvecDeref z = ok s ∧ s.length = out_len.val
      | .Ok none => False
      | .Err e' =>
        ∃ ce, keystore2_crypto.hkdf_expand out_len sl info = ok (.Err ce) ∧
          root e' = ErrRoot.crypto ce

/-- Against the old specification: with unconstrained ghost `r0 = Ok none`, `oldExpandPost`
accepts returning `(Ok none, self)` even on a fresh accessible level-0 cache. -/
theorem old_expand_accepts_none_on_accessible (root : anyhow.Error → ErrRoot)
    (self : BootLevelKeyCache) (out_len : Std.Usize) (info : Slice Std.U8) :
    oldExpandPost root self out_len info (.Ok none) (.Ok none, self) :=
  ⟨rfl, rfl⟩

/-- Direct application of `expand_key_spec`: on an accessible level-0 cache (`current = 0`,
nonempty `view`), `expand_key` cannot return `Ok none`. -/
theorem new_expand_rejects_none_on_accessible (view : View)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_get_c : GetHkdfKeyContract view walks root)
    (h_ctx : ContextKeySpec walks root) (h_cc : ContextCryptoSpec root)
    (h_hkdf : KeystoreCryptoHkdfExpandSpec) (h_fmt : AllocFmtFormatSpec)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (self : BootLevelKeyCache) (out_len : Std.Usize) (info : Slice Std.U8)
    (hcur : self.current.val = 0) (hne : view self.cache ≠ [])
    (h_get : self.current.val ≤ (0#usize : BootLevel).val → view self.cache ≠ [] →
      ∃ r0 self1, get_hkdf_key self 0#usize = ok (r0, self1))
    (h_exp : ∀ k self1, get_hkdf_key self 0#usize = ok (.Ok (some k), self1) →
      ∃ sl r_exp, zvecDeref k = ok sl ∧ keystore2_crypto.hkdf_expand out_len sl info = ok r_exp) :
    expand_key self 0#usize out_len info ⦃ fun res => res.1 ≠ .Ok none ⦄ := by
  refine WP.spec_mono (expand_key_spec view walks root h_get_c h_ctx h_cc h_hkdf h_fmt h_args
    self 0#usize out_len info h_get h_exp) ?_
  intro res hpost hnone
  have hacc := (hpost.2 ⟨by rw [hcur]; scalar_tac, hne⟩).2.2
  rw [hnone] at hacc
  exact hacc

/-- Against the old specification: with ghost `self1 = self` (length 1) and `r0 = Ok (some k0)`,
`oldExpandPost` accepts returning an unextended 1-entry cache when expanding level 2. -/
theorem old_expand_accepts_unextended_level2 (root : anyhow.Error → ErrRoot)
    (self : BootLevelKeyCache) (out_len : Std.Usize) (info : Slice Std.U8)
    (k0 z : keystore2_crypto.zvec.ZVec) (sl s : Slice Std.U8)
    (hd : zvecDeref k0 = ok sl)
    (hexp : keystore2_crypto.hkdf_expand out_len sl info = ok (.Ok z))
    (hdz : zvecDeref z = ok s) (hlen : s.length = out_len.val) :
    oldExpandPost root self out_len info (.Ok (some k0)) (.Ok (some z), self) :=
  ⟨rfl, sl, hd, hexp, s, hdz, hlen⟩

/-- Direct application of `expand_key_spec`: expanding level 2 from a 1-entry level-0 cache
must extend `view result.2.cache` to length 3 on `Ok (some z)` (rejecting any 1-entry cache). -/
theorem new_expand_extends_level2_from_spec (view : View)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_get_c : GetHkdfKeyContract view walks root)
    (h_ctx : ContextKeySpec walks root) (h_cc : ContextCryptoSpec root)
    (h_hkdf : KeystoreCryptoHkdfExpandSpec) (h_fmt : AllocFmtFormatSpec)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (self : BootLevelKeyCache) (out_len : Std.Usize) (info : Slice Std.U8)
    (hcur : self.current.val = 0) (hlen0 : (view self.cache).length = 1)
    (h_get : self.current.val ≤ (2#usize : BootLevel).val → view self.cache ≠ [] →
      ∃ r0 self1, get_hkdf_key self 2#usize = ok (r0, self1))
    (h_exp : ∀ k self1, get_hkdf_key self 2#usize = ok (.Ok (some k), self1) →
      ∃ sl r_exp, zvecDeref k = ok sl ∧ keystore2_crypto.hkdf_expand out_len sl info = ok r_exp) :
    expand_key self 2#usize out_len info ⦃ fun res =>
      ∀ z, res.1 = .Ok (some z) →
        (view res.2.cache).length = 3 ∧ (view res.2.cache).length ≠ 1 ⦄ := by
  have hne : view self.cache ≠ [] := by intro he; rw [he] at hlen0; simp at hlen0
  refine WP.spec_mono (expand_key_spec view walks root h_get_c h_ctx h_cc h_hkdf h_fmt h_args
    self 2#usize out_len info h_get h_exp) ?_
  intro res hpost z hz
  have hacc := (hpost.2 ⟨by rw [hcur]; scalar_tac, hne⟩).2.2
  rw [hz] at hacc
  obtain ⟨_, extra, _, _, _, hch, hv, _⟩ := hacc
  have hex : extra.length = 2 := by
    have := hkdfAdvanceChain_length hch
    rw [hcur, hlen0] at this
    scalar_tac
  have hvlen : (view res.2.cache).length = 3 := by
    rw [hv, List.length_append, hlen0, hex]
  exact ⟨hvlen, by omega⟩

/-- Direct application of `aes_key_spec`: on a 1-entry level-0 cache at level 2, `aes_key` never
returns `Ok none`, extends the cache to length 3 with a 32-byte key on `Ok (some z)`, and pins
every `Err e'` to a `crypto` root cause `ErrRoot.crypto ce`. -/
theorem new_aes_key_level2_from_spec (view : View)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_get_c : GetHkdfKeyContract view walks root)
    (h_ctx : ContextKeySpec walks root) (h_cc : ContextCryptoSpec root)
    (h_hkdf : KeystoreCryptoHkdfExpandSpec) (h_fmt : AllocFmtFormatSpec)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (self : BootLevelKeyCache)
    (hcur : self.current.val = 0) (hlen0 : (view self.cache).length = 1)
    (h_get : self.current.val ≤ (2#usize : BootLevel).val → view self.cache ≠ [] →
      ∃ r0 self1, get_hkdf_key self 2#usize = ok (r0, self1))
    (h_exp : ∀ k self1, get_hkdf_key self 2#usize = ok (.Ok (some k), self1) →
      ∃ sl r_exp, zvecDeref k = ok sl ∧
        keystore2_crypto.hkdf_expand keystore2_crypto.AES_256_KEY_LENGTH sl HKDF_AES = ok r_exp)
    (h_walk_exp : ∀ e self1,
      expand_key self 2#usize keystore2_crypto.AES_256_KEY_LENGTH HKDF_AES =
        ok (.Err e, self1) → walks e) :
    aes_key self 2#usize ⦃ fun res =>
      res.1 ≠ .Ok none ∧
      (∀ z, res.1 = .Ok (some z) →
        (view res.2.cache).length = 3 ∧ ∃ s, zvecDeref z = ok s ∧ s.length = 32) ∧
      (∀ e', res.1 = .Err e' → ∃ ce, root e' = ErrRoot.crypto ce) ⦄ := by
  have hne : view self.cache ≠ [] := by intro he; rw [he] at hlen0; simp at hlen0
  refine WP.spec_mono (aes_key_spec view walks root h_get_c h_ctx h_cc h_hkdf h_fmt h_args
    self 2#usize h_get h_exp h_walk_exp) ?_
  intro res hpost
  have hacc := (hpost.2 ⟨by rw [hcur]; scalar_tac, hne⟩).2.2
  refine ⟨fun hnone => by rw [hnone] at hacc; exact hacc, fun z hz => ?_, fun e' he => ?_⟩
  · rw [hz] at hacc
    obtain ⟨_, extra, _, _, _, hch, hv, _, _, _, hs⟩ := hacc
    have hex : extra.length = 2 := by
      have := hkdfAdvanceChain_length hch
      rw [hcur, hlen0] at this
      scalar_tac
    exact ⟨by rw [hv, List.length_append, hlen0, hex], hs⟩
  · rw [he] at hacc
    rcases hacc with ⟨_, _, ce, _, _, _, hroot⟩ | ⟨_, _, _, _, ce, _, _, _, _, _, _, hroot⟩
    · exact ⟨ce, hroot⟩
    · exact ⟨ce, hroot⟩

/-- Direct caller chain using `finish_spec` and `aes_key_spec`: after `finish` clears the cache,
calling `aes_key` at any boot level returns `(Ok none, s_fin)` without needing `get_hkdf_key`
or `hkdf_expand` totality hypotheses. -/
theorem finish_then_aes_key_returns_none_from_spec (view : View)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_clear : ZVecQueueClearSpec view)
    (h_get_c : GetHkdfKeyContract view walks root)
    (h_ctx : ContextKeySpec walks root) (h_cc : ContextCryptoSpec root)
    (h_hkdf : KeystoreCryptoHkdfExpandSpec) (h_fmt : AllocFmtFormatSpec)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (self : BootLevelKeyCache) (boot_level : BootLevel) :
    finish self ⦃ fun s_fin =>
      aes_key s_fin boot_level ⦃ fun res => res = (.Ok none, s_fin) ⦄ ⦄ := by
  refine WP.spec_mono (finish_spec view h_clear self) ?_
  intro s_fin ⟨_, hempty⟩
  have hspec := aes_key_spec view walks root h_get_c h_ctx h_cc h_hkdf h_fmt h_args
    s_fin boot_level
    (fun _ hne => (hne hempty).elim)
    (fun k self1 hget => by
      have hnone := h_get_c.1 s_fin boot_level (fun h => h.2 hempty)
      rw [hnone] at hget
      have h := Result.ok_injective hget
      injection h with hopt _
      cases hopt)
    (fun e self1 hexp => by
      have hspec_e := expand_key_spec view walks root h_get_c h_ctx h_cc h_hkdf h_fmt h_args
        s_fin boot_level keystore2_crypto.AES_256_KEY_LENGTH HKDF_AES
        (fun _ hne => (hne hempty).elim)
        (fun k self2 hget => by
          have hnone := h_get_c.1 s_fin boot_level (fun h => h.2 hempty)
          rw [hnone] at hget
          have h := Result.ok_injective hget
          injection h with hopt _
          cases hopt)
      obtain ⟨y, hy, hpost_e⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hspec_e
      rw [hexp] at hy
      cases Result.ok_injective hy
      have hEq := hpost_e.1 (fun h => h.2 hempty)
      cases hEq)
  exact WP.spec_mono hspec (fun _ hpost => hpost.1 (fun h => h.2 hempty))

private def modelAdv : Nat → List (List Std.U8)
  | 0 => []
  | n + 1 => List.replicate 32 1#u8 :: modelAdv n

private theorem modelAdv_len (n : Nat) : (modelAdv n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [modelAdv, List.length_cons, ih]

/-- Parametric witness satisfying `GetHkdfKeyAssumption` showing a fresh 1-entry level-0 cache
extending to length 3 at level 2 and a cleared empty cache returning `Ok none`. -/
theorem expand_and_aes_test_premises_satisfiable :
    ∃ (C Q Z Err : Type) (current : C → BootLevel) (cache : C → Q) (view : Q → List Z)
      (walks : Err → Prop) (root : Err → ErrRoot)
      (deref : Z → Result (Slice Std.U8))
      (expand : Std.Usize → Slice Std.U8 → Slice Std.U8 →
        Result (core.result.Result Z keystore2_crypto.error.Error))
      (getKey : C → BootLevel → Result (core.result.Result (Option Z) Err × C)),
      GetHkdfKeyAssumption current cache view walks root deref expand getKey ∧
      (∃ s0 s1 k, (current s0).val = 0 ∧ (view (cache s0)).length = 1 ∧
        getKey s0 2#usize = ok (.Ok (some k), s1) ∧ (view (cache s1)).length = 3) ∧
      (∃ sEmpty, view (cache sEmpty) = [] ∧ getKey sEmpty 0#usize = ok (.Ok none, sEmpty)) := by
  let derefM : List Std.U8 → Result (Slice Std.U8) := fun l =>
    ok (if h : l.length ≤ Std.Usize.max then Slice.from l h
        else Slice.from [] (by simp))
  let expandM : Std.Usize → Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result (List Std.U8) keystore2_crypto.error.Error) :=
    fun len _ _ => ok (.Ok (List.replicate len.val 1#u8))
  have hadv_chain : ∀ prev n, HkdfAdvanceChain derefM expandM prev n (modelAdv n) := by
    intro prev n
    induction n generalizing prev with
    | zero => exact HkdfAdvanceChain.zero prev
    | succ n ih =>
      exact HkdfAdvanceChain.succ (deref := derefM) (expand := expandM)
        (sl := if h : prev.length ≤ Std.Usize.max then Slice.from prev h
          else Slice.from [] (by simp))
        rfl (by simp only [expandM, HKDF_KEY_SIZE]; rfl) (ih _)
  let getKeyM : (BootLevel × List (List Std.U8)) → BootLevel →
      Result (core.result.Result (Option (List Std.U8)) ErrRoot ×
        (BootLevel × List (List Std.U8))) :=
    fun s L =>
      if s.1.val ≤ L.val ∧ s.2 ≠ [] then
        let need := L.val + 1 - s.1.val - s.2.length
        let full := s.2 ++ modelAdv need
        match full[L.val - s.1.val]? with
        | some k => ok (.Ok (some k), (s.1, full))
        | none => ok (.Ok none, s)
      else ok (.Ok none, s)
  refine ⟨BootLevel × List (List Std.U8), List (List Std.U8), List Std.U8, ErrRoot,
    Prod.fst, Prod.snd, id, fun _ => True, id, derefM, expandM, getKeyM, ?_, ?_, ?_⟩
  · refine ⟨fun s L hna => by
      dsimp only [id] at hna
      dsimp only [getKeyM]; rw [ite_eq_right hna], ?_⟩
    intro s L r s1 hget hle last hlast
    dsimp only [id] at hlast
    have hne : s.2 ≠ [] := by intro h; rw [h] at hlast; cases hlast
    dsimp only [getKeyM] at hget
    rw [ite_eq_left ⟨hle, hne⟩] at hget
    have hlt : L.val - s.1.val < (s.2 ++ modelAdv (L.val + 1 - s.1.val - s.2.length)).length := by
      rw [List.length_append, modelAdv_len]
      have hpos : 0 < s.2.length := List.length_pos_of_ne_nil hne
      omega
    obtain ⟨k, hk⟩ : ∃ k, (s.2 ++ modelAdv (L.val + 1 - s.1.val - s.2.length))[L.val - s.1.val]? =
        some k := ⟨_, List.getElem?_eq_getElem hlt⟩
    rw [hk] at hget
    simp only [Result.ok.injEq, Prod.mk.injEq] at hget
    obtain ⟨rfl, rfl⟩ := hget
    exact ⟨rfl, modelAdv _, hadv_chain last _, rfl, hk⟩
  · refine ⟨(0#usize, [[1#u8]]),
      (0#usize, [[1#u8], List.replicate 32 1#u8, List.replicate 32 1#u8]),
      List.replicate 32 1#u8, by scalar_tac, rfl, ?_, rfl⟩
    dsimp only [getKeyM]
    have hcond : (0#usize : BootLevel).val ≤ (2#usize : BootLevel).val ∧
        ([[1#u8]] : List (List Std.U8)) ≠ [] := ⟨by scalar_tac, by decide⟩
    rw [ite_eq_left hcond]
    have hneed : (2#usize : BootLevel).val + 1 - (0#usize : BootLevel).val -
        ([[1#u8]] : List (List Std.U8)).length = 2 := by scalar_tac
    have hidx : (2#usize : BootLevel).val - (0#usize : BootLevel).val = 2 := by scalar_tac
    rw [hneed, hidx]
    rfl
  · refine ⟨(0#usize, []), rfl, ?_⟩
    simp [getKeyM]

end Keystore2Verify.Tests.BootLevelKeys.ExpandAndAes
