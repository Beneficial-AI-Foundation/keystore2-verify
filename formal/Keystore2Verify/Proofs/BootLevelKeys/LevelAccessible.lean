/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.BootLevelKeys
import Keystore2Verify.Proofs.BootLevelKeys.BootLevel
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `BootLevelKeyCache::level_accessible`

Specifications for checking whether a boot level is still accessible.

Source: "keystore2/src/boot_level_keys.rs"
-/

namespace Keystore2Verify.BootLevelKeys
open Aeneas Aeneas.Std Result keystore2 keystore2.boot_level_keys Keystore2Verify.Externals
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open keystore2.boot_level_keys.BootLevel.Insts
open CoreCloneClone renaming clone → bootLevelClone
open CoreCmpPartialEqBootLevel renaming eq → bootLevelEq
open CoreCmpOrd renaming cmp → bootLevelCmp
open CoreCmpPartialOrdBootLevel renaming partial_cmp → bootLevelPartialCmp
open keystore2.alloc.collections.vec_deque
open core.cmp.PartialOrd.ge renaming trait_default → geTraitDefault, «default» → geDefault
open core.cmp.PartialOrd renaming ge_body → geBody

/-- `L >= c` on boot levels never fails and compares the `usize` values. -/
theorem boot_level_ge (L c : BootLevel) :
    geTraitDefault CoreCmpPartialOrdBootLevel L c
      = ok (decide (L.val ≥ c.val)) := by
  have h := boot_level_partial_cmp L c
  simp only [geTraitDefault, geDefault,
    geBody]
  change (do let cmp ← bootLevelPartialCmp L c
             ok (decide (cmp = some Ordering.gt ∨ cmp = some Ordering.eq))) = _
  rw [h]
  rcases hc : compare L.val c.val with _ | _ | _
  all_goals simp_all [compare_gt_iff_gt, compare_lt_iff_lt]
  all_goals omega

/-- exact: a level below the current level is never accessible, whatever the queue holds. -/
theorem BootLevelKeyCache_level_accessible_lt (s : BootLevelKeyCache) (L : BootLevel)
    (h : L.val < s.current.val) : BootLevelKeyCache.level_accessible s L = ok false := by
  have hge : ¬ L.val ≥ s.current.val := by omega
  simp [BootLevelKeyCache.level_accessible, boot_level_ge, hge]

/-- conditional: `level_accessible` never fails, and it returns `true` exactly when the level is
at least the current level and the queue is not empty. This covers a level equal to the current
level, a level above it, an empty queue after `finish`, and a fresh cache (current level 0).
The hypothesis is the shared assumption for `VecDeque::is_empty`, for the view `view` of the
queue. -/
theorem BootLevelKeyCache_level_accessible_iff (view : View)
    (hempty : ZVecQueueIsEmptySpec view) (s : BootLevelKeyCache)
    (L : BootLevel) :
    ∃ b, BootLevelKeyCache.level_accessible s L = ok b ∧
      (b = true ↔ s.current.val ≤ L.val ∧ view s.cache ≠ []) := by
  obtain ⟨b, hb, hv⟩ := hempty s.cache
  by_cases hge : L.val ≥ s.current.val
  · refine ⟨!b, ?_, ?_⟩
    · simp [BootLevelKeyCache.level_accessible, boot_level_ge, hge, hb]
    · simp only [hge, true_and, Bool.not_eq_true']
      rw [ne_eq, ← hv]; simp
  · exact ⟨false, by simp [BootLevelKeyCache.level_accessible, boot_level_ge, hge], by simp; omega⟩

end Keystore2Verify.BootLevelKeys

namespace keystore2.boot_level_keys.BootLevelKeyCache
open Aeneas Aeneas.Std Result keystore2 keystore2.boot_level_keys
open Keystore2Verify.Externals Keystore2Verify.BootLevelKeys Keystore2Verify.SpecStyle

/-- **Spec theorem for `keystore2::boot_level_keys::BootLevelKeyCache::level_accessible`**

Reports whether `boot_level` can be inferred from `self`: `true` if and only if
`self.current.val ≤ boot_level.val` and the cache queue is non-empty under `view`.
The emptiness check comes from the external `VecDeque::is_empty` contract (`h_empty`).
Intent: boot_level_keys.rs:208-213. -/
@[step]
theorem level_accessible_spec (view : View)
    (h_empty : ZVecQueueIsEmptySpec view)
    (self : BootLevelKeyCache)
    (boot_level : BootLevel) :
    level_accessible self boot_level ⦃ (result : Bool) =>
      result = true ↔ self.current.val ≤ boot_level.val ∧ view self.cache ≠ [] ⦄ := by
  obtain ⟨empty, hempty, hiff⟩ := h_empty self.cache
  unfold level_accessible
  step with of_eq_ok (boot_level_ge boot_level self.current) as ⟨b, hb⟩
  subst hb
  split
  · rename_i hge
    step with of_eq_ok hempty as ⟨b1, hb1⟩
    subst hb1
    step*
  · rename_i hlt
    step*

end keystore2.boot_level_keys.BootLevelKeyCache
