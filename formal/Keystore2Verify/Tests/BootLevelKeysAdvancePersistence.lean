/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.BootLevelKeys.AdvanceBootLevel
import Keystore2Verify.Proofs.BootLevelKeys.AesKey

/-!
# Regression tests for `BootLevelKeyCache::advance_boot_level_spec` persistence

Tests contrasting the previous unconstrained `self1` ghost in `advance_boot_level_spec`
with the exported `GetHkdfKeyContract`-strengthened `advance_boot_level_spec`:
1. Wrong-answer rejection directly via `advance_boot_level_spec`: advancing a level-0 cache
   of length at least 11 to level 5 preserves the level-10 entry verbatim and rejects any
   resulting cache with a mutated entry at index 5.
2. Caller fact directly via `advance_boot_level_spec`: advancing an 11-entry level-0 cache
   to level 5 yields `(view res.2.cache)[5]? = (view s1.cache)[10]?` on `Ok ()`.
3. Parametric witness satisfying `BootLevelKeys.GetHkdfKeyAssumption` showing the test premises
   are jointly satisfiable.
-/

namespace Keystore2Verify.Tests.BootLevelKeys.AdvancePersistence
open Aeneas Aeneas.Std Result keystore2 keystore2.boot_level_keys
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.BootLevelKeys
open keystore2.boot_level_keys.BootLevelKeyCache
open keystore2.keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8 renaming
  deref → zvecDeref

/-- Previous accessible `Ok` postcondition of `advance_boot_level_spec`, parameterized by
an unconstrained ghost `self1`. -/
private def oldAdvanceOkPost (view : View) (self1 : BootLevelKeyCache)
    (new_boot_level : BootLevel) (resCache : BootLevelKeyCache) : Prop :=
  resCache.current = new_boot_level ∧
  view resCache.cache = (view self1.cache).drop (new_boot_level.val - self1.current.val)

/-- Against the old specification: with an arbitrary ghost `self1` whose level-10 entry
differs from `self`, `oldAdvanceOkPost` accepts a resulting cache whose level-10 entry
was replaced. -/
theorem old_advance_accepts_mutated_level10 (view : View)
    (self1 resCache : BootLevelKeyCache)
    (hcur1 : self1.current.val = 0)
    (hcurRes : resCache.current = 5#usize)
    (hdrop : view resCache.cache = (view self1.cache).drop 5) :
    oldAdvanceOkPost view self1 5#usize resCache := by
  refine ⟨hcurRes, ?_⟩
  rw [hcur1]
  simpa using hdrop

/-- Direct application of `advance_boot_level_spec`: advancing a level-0 cache `s1` of length at
least 11 to level 5 preserves `(view res.2.cache)[5]? = (view s1.cache)[10]?` on `Ok ()`. -/
theorem new_advance_caller_preserves_level10_from_spec (view : View)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_get_c : GetHkdfKeyContract view walks root)
    (h_empty : ZVecQueueIsEmptySpec view) (h_len : ZVecQueueLenSpec view)
    (h_split : ZVecQueueSplitOffSpec view)
    (h_max : LogMaxLevelSpec) (h_cmp : LogLevelPartialCmpSpec)
    (h_loc : LogLocSpec) (h_log : LogPrivateApiLogSpec)
    (h_ctx : ContextKeySpec walks root) (h_fmt : AllocFmtFormatSpec)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (s1 : BootLevelKeyCache)
    (hcur1 : s1.current.val = 0) (hlen1 : 11 ≤ (view s1.cache).length)
    (h_get : s1.current.val ≤ (5#usize : BootLevel).val → view s1.cache ≠ [] →
      ∃ r0 self1, get_hkdf_key s1 5#usize = ok (r0, self1)) :
    advance_boot_level s1 5#usize ⦃ fun res =>
      res.1 = .Ok () →
        res.2.current = 5#usize ∧ (view res.2.cache)[5]? = (view s1.cache)[10]? ⦄ := by
  have hne : view s1.cache ≠ [] := by intro he; rw [he] at hlen1; simp at hlen1
  refine WP.spec_mono (advance_boot_level_spec view walks root h_get_c h_empty h_len h_split
    h_max h_cmp h_loc h_log h_ctx h_fmt h_args s1 5#usize h_get) ?_
  intro res hpost hok
  have hacc := hpost.2 ⟨by rw [hcur1]; scalar_tac, hne⟩
  rw [hok] at hacc
  obtain ⟨hcur', _, extra, _, hch, hview⟩ := hacc
  have hneed : (5#usize : BootLevel).val + 1 - s1.current.val - (view s1.cache).length = 0 := by
    rw [hcur1]; scalar_tac
  rw [hneed] at hch
  cases hch
  simp only [List.append_nil] at hview
  rw [hcur1] at hview
  have h5 : (5#usize : BootLevel).val - 0 = 5 := by scalar_tac
  rw [h5] at hview
  exact ⟨hcur', by rw [hview, List.getElem?_drop]⟩

/-- Direct application of `advance_boot_level_spec`: when `(view s1.cache)[10]? = some k10`,
advancing to level 5 rejects any `Ok ()` result whose index-5 entry is `some kBad` with
`kBad ≠ k10`. -/
theorem new_advance_rejects_mutated_level10_from_spec (view : View)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_get_c : GetHkdfKeyContract view walks root)
    (h_empty : ZVecQueueIsEmptySpec view) (h_len : ZVecQueueLenSpec view)
    (h_split : ZVecQueueSplitOffSpec view)
    (h_max : LogMaxLevelSpec) (h_cmp : LogLevelPartialCmpSpec)
    (h_loc : LogLocSpec) (h_log : LogPrivateApiLogSpec)
    (h_ctx : ContextKeySpec walks root) (h_fmt : AllocFmtFormatSpec)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (s1 : BootLevelKeyCache) (k10 kBad : keystore2_crypto.zvec.ZVec)
    (hcur1 : s1.current.val = 0) (hlen1 : 11 ≤ (view s1.cache).length)
    (hk10 : (view s1.cache)[10]? = some k10) (hne : kBad ≠ k10)
    (h_get : s1.current.val ≤ (5#usize : BootLevel).val → view s1.cache ≠ [] →
      ∃ r0 self1, get_hkdf_key s1 5#usize = ok (r0, self1)) :
    advance_boot_level s1 5#usize ⦃ fun res =>
      res.1 = .Ok () → (view res.2.cache)[5]? ≠ some kBad ⦄ := by
  refine WP.spec_mono (new_advance_caller_preserves_level10_from_spec view walks root h_get_c
    h_empty h_len h_split h_max h_cmp h_loc h_log h_ctx h_fmt h_args s1 hcur1 hlen1 h_get) ?_
  intro res hpres hok hbad
  have heq := (hpres hok).2
  rw [hk10] at heq
  rw [heq] at hbad
  exact hne (Option.some.inj hbad).symm

private def modelAdv : Nat → List (List Std.U8)
  | 0 => []
  | n + 1 => List.replicate 32 1#u8 :: modelAdv n

private theorem modelAdv_len (n : Nat) : (modelAdv n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [modelAdv, List.length_cons, ih]

/-- Parametric witness satisfying `GetHkdfKeyAssumption` showing an 11-entry level-0 cache
preserves its level-10 entry across a level-5 lookup and drop, distinguishing `kBad ≠ k10`. -/
theorem advance_persistence_test_premises_satisfiable :
    ∃ (C Q Z Err : Type) (current : C → BootLevel) (cache : C → Q) (view : Q → List Z)
      (walks : Err → Prop) (root : Err → ErrRoot)
      (deref : Z → Result (Slice Std.U8))
      (expand : Std.Usize → Slice Std.U8 → Slice Std.U8 →
        Result (core.result.Result Z keystore2_crypto.error.Error))
      (getKey : C → BootLevel → Result (core.result.Result (Option Z) Err × C))
      (s0 s1 : C) (k5 k10 kBad : Z),
      GetHkdfKeyAssumption current cache view walks root deref expand getKey ∧
      (current s0).val = 0 ∧ (view (cache s0)).length = 11 ∧
      getKey s0 5#usize = ok (.Ok (some k5), s1) ∧
      (view (cache s0))[10]? = some k10 ∧
      ((view (cache s1)).drop 5)[5]? = some k10 ∧
      kBad ≠ k10 := by
  let derefM : List Std.U8 → Result (Slice Std.U8) := fun l =>
    ok (if h : l.length ≤ Std.Usize.max then Slice.from l h else Slice.from [] (by simp))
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
  let c11 : List (List Std.U8) := List.replicate 11 [10#u8]
  refine ⟨BootLevel × List (List Std.U8), List (List Std.U8), List Std.U8, ErrRoot,
    Prod.fst, Prod.snd, id, fun _ => True, id, derefM, expandM, getKeyM,
    (0#usize, c11), (0#usize, c11), [10#u8], [10#u8], [99#u8],
    ?_, by scalar_tac, by simp [c11], ?_, by simp [c11], by simp [c11], by decide⟩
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
  · dsimp only [getKeyM]
    have hcond : (0#usize : BootLevel).val ≤ (5#usize : BootLevel).val ∧ c11 ≠ [] :=
      ⟨by scalar_tac, by decide⟩
    rw [ite_eq_left hcond]
    have hneed : (5#usize : BootLevel).val + 1 - (0#usize : BootLevel).val - c11.length = 0 := by
      simp only [c11, List.length_replicate]; scalar_tac
    have hidx : (5#usize : BootLevel).val - (0#usize : BootLevel).val = 5 := by scalar_tac
    rw [hneed, hidx]
    simp [modelAdv, c11]

end Keystore2Verify.Tests.BootLevelKeys.AdvancePersistence
