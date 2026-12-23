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
with the `GetHkdfKeyContract`-strengthened specification:
1. Wrong-answer rejection: advancing from level 0 to level 5 on an 11-entry cache while
   altering the retained level-10 entry is accepted by the old postcondition (via an
   unconstrained `self1`), but rejected by the new postcondition.
2. Caller fact: under the strengthened postcondition, advancing an 11-entry level-0 cache
   to level 5 preserves the entry at level 10 verbatim (`(view s2)[5]? = (view s1)[10]?`).
3. Parametric witness showing the test premises are jointly satisfiable.
-/

namespace Keystore2Verify.Tests.BootLevelKeys.AdvancePersistence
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

/-- Previous accessible `Ok` postcondition of `advance_boot_level_spec`, parameterized by
an unconstrained ghost `self1`. -/
private def oldAdvanceOkPost (view : View) (self1 : BootLevelKeyCache)
    (new_boot_level : BootLevel) (resCache : BootLevelKeyCache) : Prop :=
  resCache.current = new_boot_level ∧
  view resCache.cache = (view self1.cache).drop (new_boot_level.val - self1.current.val)

/-- Strengthened accessible `Ok` postcondition of `advance_boot_level_spec`. -/
private def newAdvanceOkPost (view : View) (self : BootLevelKeyCache)
    (new_boot_level : BootLevel) (resCache : BootLevelKeyCache) : Prop :=
  resCache.current = new_boot_level ∧
  ∃ last extra, (view self.cache).getLast? = some last ∧
    AdvanceChain last (new_boot_level.val + 1 - self.current.val - (view self.cache).length)
      extra ∧
    view resCache.cache = (view self.cache ++ extra).drop (new_boot_level.val - self.current.val)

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

/-- Against the new specification: advancing a level-0 cache `s1` of length at least 11
to level 5 preserves the level-10 entry, rejecting any `resCache` with a different entry
at index 5. -/
theorem new_advance_rejects_mutated_level10 (view : View)
    (s1 resCache : BootLevelKeyCache) (k10 kBad : keystore2_crypto.zvec.ZVec)
    (hcur1 : s1.current.val = 0) (hlen1 : 11 ≤ (view s1.cache).length)
    (hk10 : (view s1.cache)[10]? = some k10)
    (hbad : (view resCache.cache)[5]? = some kBad)
    (hne : kBad ≠ k10) :
    ¬ newAdvanceOkPost view s1 5#usize resCache := by
  rintro ⟨_, _, extra, _, hch, hview⟩
  have hneed : (5#usize : BootLevel).val + 1 - s1.current.val - (view s1.cache).length = 0 := by
    rw [hcur1]; scalar_tac
  rw [hneed] at hch
  cases hch
  simp only [List.append_nil] at hview
  rw [hcur1] at hview
  have h5 : (5#usize : BootLevel).val - 0 = 5 := by scalar_tac
  rw [h5] at hview
  rw [hview, List.getElem?_drop] at hbad
  change (view s1.cache)[10]? = some kBad at hbad
  rw [hk10] at hbad
  cases hbad
  exact hne rfl

/-- Against the new specification: from `newAdvanceOkPost` alone, advancing a level-0 cache
`s1` of length at least 11 to level 5 keeps `(view resCache.cache)[5]? = (view s1.cache)[10]?`. -/
theorem new_advance_caller_preserves_level10 (view : View)
    (s1 resCache : BootLevelKeyCache)
    (hcur1 : s1.current.val = 0) (hlen1 : 11 ≤ (view s1.cache).length)
    (hpost : newAdvanceOkPost view s1 5#usize resCache) :
    (view resCache.cache)[5]? = (view s1.cache)[10]? := by
  obtain ⟨_, _, extra, _, hch, hview⟩ := hpost
  have hneed : (5#usize : BootLevel).val + 1 - s1.current.val - (view s1.cache).length = 0 := by
    rw [hcur1]; scalar_tac
  rw [hneed] at hch
  cases hch
  simp only [List.append_nil] at hview
  rw [hcur1] at hview
  have h5 : (5#usize : BootLevel).val - 0 = 5 := by scalar_tac
  rw [h5] at hview
  rw [hview, List.getElem?_drop]

/-- Parametric witness showing that the test premises (an 11-entry level-0 cache, a distinct
replacement entry `kBad ≠ k10`, and the dropped suffix at index 5) are jointly satisfiable. -/
theorem advance_persistence_test_premises_satisfiable :
    ∃ (cacheGood cacheBad : List (List Std.U8)) (k10 kBad : List Std.U8),
      cacheGood.length = 11 ∧
      cacheGood[10]? = some k10 ∧
      (cacheBad.drop 5)[5]? = some kBad ∧
      kBad ≠ k10 :=
  ⟨List.replicate 11 [10#u8], List.replicate 11 [99#u8], [10#u8], [99#u8],
   by simp only [List.length_replicate],
   by simp only [List.getElem?_replicate]; rfl,
   by simp only [List.drop_replicate, List.getElem?_replicate]; rfl,
   by decide⟩

end Keystore2Verify.Tests.BootLevelKeys.AdvancePersistence
