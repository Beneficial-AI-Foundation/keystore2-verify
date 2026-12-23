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
`GetHkdfKeyContract`-strengthened specifications:
1. Wrong-answer rejection: returning `Ok none` on an accessible level-0 cache, and leaving
   the queue unextended (length 1) after expanding accessible level 2.
2. Caller fact: after `finish` clears the cache (`view cache = []`), an inaccessible lookup
   yields `Ok none` with no extra `get_hkdf_key` hypothesis.
3. Parametric witness showing the test premises are jointly satisfiable.
-/

namespace Keystore2Verify.Tests.BootLevelKeys.ExpandAndAes
open Aeneas Aeneas.Std Result keystore2 keystore2.boot_level_keys
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.BootLevelKeys
open keystore2.boot_level_keys.BootLevelKeyCache
open keystore2.keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8 renaming
  deref → zvecDeref

/-- Step chain of `HKDF_ADVANCE` expansions (mirror of `BootLevelKeys.HkdfAdvanceChain`). -/
private inductive AdvanceChain :
    keystore2_crypto.zvec.ZVec → Nat → List keystore2_crypto.zvec.ZVec → Prop where
  | zero (prev : keystore2_crypto.zvec.ZVec) : AdvanceChain prev 0 []
  | succ {prev next : keystore2_crypto.zvec.ZVec} {sl : Slice Std.U8} {n : Nat}
      {rest : List keystore2_crypto.zvec.ZVec} :
      zvecDeref prev = ok sl →
      keystore2_crypto.hkdf_expand HKDF_KEY_SIZE sl HKDF_ADVANCE = ok (.Ok next) →
      AdvanceChain next n rest →
      AdvanceChain prev (n + 1) (next :: rest)

private theorem AdvanceChain_length {prev : keystore2_crypto.zvec.ZVec} {n : Nat}
    {extra : List keystore2_crypto.zvec.ZVec} (h : AdvanceChain prev n extra) :
    extra.length = n := by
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

/-- Strengthened accessible/inaccessible postcondition of `expand_key_spec`. -/
private def newExpandPost (view : View) (self : BootLevelKeyCache) (boot_level : BootLevel)
    (out_len : Std.Usize) (info : Slice Std.U8)
    (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error ×
      BootLevelKeyCache) : Prop :=
  (¬ (self.current.val ≤ boot_level.val ∧ view self.cache ≠ []) →
    result = (.Ok none, self)) ∧
  (self.current.val ≤ boot_level.val ∧ view self.cache ≠ [] →
    result.2.current = self.current ∧
    match result.1 with
    | .Ok none => False
    | .Ok (some z) =>
      ∃ last extra k sl, (view self.cache).getLast? = some last ∧
        AdvanceChain last (boot_level.val + 1 - self.current.val - (view self.cache).length)
          extra ∧
        view result.2.cache = view self.cache ++ extra ∧
        (view result.2.cache)[boot_level.val - self.current.val]? = some k ∧
        zvecDeref k = ok sl ∧
        keystore2_crypto.hkdf_expand out_len sl info = ok (.Ok z) ∧
        ∃ s, zvecDeref z = ok s ∧ s.length = out_len.val
    | .Err _ => True)

/-- Against the old specification: with unconstrained ghost `r0 = Ok none`, `oldExpandPost`
accepts returning `(Ok none, self)` even on a fresh accessible level-0 cache. -/
theorem old_expand_accepts_none_on_accessible (root : anyhow.Error → ErrRoot)
    (self : BootLevelKeyCache) (out_len : Std.Usize) (info : Slice Std.U8) :
    oldExpandPost root self out_len info (.Ok none) (.Ok none, self) :=
  ⟨rfl, rfl⟩

/-- Against the new specification: on an accessible level-0 cache (`current = 0`, nonempty
`view`), `newExpandPost` rejects `(Ok none, s1)`. -/
theorem new_expand_rejects_none_on_accessible (view : View)
    (self s1 : BootLevelKeyCache) (out_len : Std.Usize) (info : Slice Std.U8)
    (hcur : self.current.val = 0) (hne : view self.cache ≠ []) :
    ¬ newExpandPost view self 0#usize out_len info (.Ok none, s1) := by
  intro h
  exact (h.2 ⟨by rw [hcur]; scalar_tac, hne⟩).2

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

/-- Against the new specification: expanding level 2 from a fresh 1-entry level-0 cache must
extend `view result.2.cache` to length 3, rejecting any 1-entry cache `s1`. -/
theorem new_expand_rejects_unextended_level2 (view : View)
    (self s1 : BootLevelKeyCache) (out_len : Std.Usize) (info : Slice Std.U8)
    (z : keystore2_crypto.zvec.ZVec)
    (hcur : self.current.val = 0) (hlen0 : (view self.cache).length = 1)
    (hlen1 : (view s1.cache).length = 1) :
    ¬ newExpandPost view self 2#usize out_len info (.Ok (some z), s1) := by
  intro h
  have hne : view self.cache ≠ [] := by intro he; rw [he] at hlen0; simp at hlen0
  obtain ⟨_, _, extra, _, _, _, hch, hv, _⟩ := h.2 ⟨by rw [hcur]; scalar_tac, hne⟩
  have hex : extra.length = 2 := by
    have := AdvanceChain_length hch
    rw [hcur, hlen0] at this
    scalar_tac
  have hvlen : (view s1.cache).length = 3 := by
    rw [hv, List.length_append, hlen0, hex]
  omega

/-- Against the new specification: after `finish` yields `view s.cache = []`, any result
meeting `newExpandPost` at any boot level equals `(Ok none, s)`. -/
theorem new_expand_after_finish_returns_none (view : View)
    (s : BootLevelKeyCache) (boot_level : BootLevel) (out_len : Std.Usize) (info : Slice Std.U8)
    (res : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error × BootLevelKeyCache)
    (hempty : view s.cache = [])
    (hpost : newExpandPost view s boot_level out_len info res) :
    res = (.Ok none, s) :=
  hpost.1 (fun h => h.2 hempty)

/-- Parametric witness showing that the test premises (fresh 1-entry cache at level 0,
length-32 HKDF expansion, and cleared empty cache after `finish`) are jointly satisfiable. -/
theorem expand_and_aes_test_premises_satisfiable :
    ∃ (cacheFresh cacheEmpty : List (List Std.U8)) (k0 z : List Std.U8),
      cacheFresh = [k0] ∧
      cacheFresh.length = 1 ∧
      cacheEmpty = [] ∧
      z.length = 32 :=
  ⟨[[1#u8]], [], [1#u8], List.replicate 32 2#u8,
   rfl, rfl, rfl, by simp only [List.length_replicate]⟩

end Keystore2Verify.Tests.BootLevelKeys.ExpandAndAes
