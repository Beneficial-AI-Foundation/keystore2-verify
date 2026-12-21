/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.BootLevelKeys
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `BootLevelKeyCache::finish`

Specifications for closing the boot-level key cache.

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

/-- exact: if `finish` returns a cache, its current level is unchanged. -/
theorem BootLevelKeyCache_finish_current (s s' : BootLevelKeyCache)
    (h : BootLevelKeyCache.finish s = ok s') : s'.current = s.current := by
  unfold BootLevelKeyCache.finish at h
  cases h1 : VecDeque.clear s.cache with
  | ret _ => simp only [h1, bind_ok, ok.injEq] at h; subst h; rfl
  | vis _ _ => simp [h1] at h
  | div => simp [h1] at h

/-- conditional: `finish` returns a cache with the same current level and an empty queue. The
hypothesis is the shared assumption for `VecDeque::clear`, for the view `view` of the queue. -/
theorem BootLevelKeyCache_finish_ok (view : View)
    (hclear : ZVecQueueClearSpec view) (s : BootLevelKeyCache) :
    ∃ s', BootLevelKeyCache.finish s = ok s' ∧ s'.current = s.current ∧ view s'.cache = [] := by
  obtain ⟨q, hq, hv⟩ := hclear s.cache
  exact ⟨{ s with cache := q }, by simp [BootLevelKeyCache.finish, hq], rfl, hv⟩

end Keystore2Verify.BootLevelKeys

namespace keystore2.boot_level_keys.BootLevelKeyCache
open Aeneas Aeneas.Std Result keystore2 keystore2.boot_level_keys
open Keystore2Verify.Externals Keystore2Verify.BootLevelKeys Keystore2Verify.SpecStyle

/-- **Spec theorem for `keystore2::boot_level_keys::BootLevelKeyCache::finish`**

Clears all cached keys while preserving `self.current`, making no boot levels accessible
afterward. The empty queue comes from the external `VecDeque::clear` contract (`h_clear`).
Intent: boot_level_keys.rs:268-270. -/
@[step]
theorem finish_spec (view : View)
    (h_clear : ZVecQueueClearSpec view)
    (self : BootLevelKeyCache) :
    finish self ⦃ (result : BootLevelKeyCache) =>
      result.current = self.current ∧
      view result.cache = [] ⦄ := by
  obtain ⟨q, hq, hv⟩ := h_clear self.cache
  unfold finish
  step with of_eq_ok hq as ⟨vd, hvd⟩
  subst hvd
  step*

end keystore2.boot_level_keys.BootLevelKeyCache
