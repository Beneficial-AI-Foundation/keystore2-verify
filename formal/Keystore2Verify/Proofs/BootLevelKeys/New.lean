/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.BootLevelKeys
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `BootLevelKeyCache::new`

Specifications for constructing a `BootLevelKeyCache` at level 0.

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

/-- exact: if `new` returns a cache, its current level is 0. -/
theorem BootLevelKeyCache_new_current (k : keystore2_crypto.zvec.ZVec) (s : BootLevelKeyCache)
    (h : BootLevelKeyCache.new k = ok s) : s.current.val = 0 := by
  unfold BootLevelKeyCache.new at h
  cases h1 : VecDequeTGlobal.new keystore2_crypto.zvec.ZVec with
  | ret c =>
    simp only [h1, bind_ok] at h
    cases h2 : VecDeque.push_back c k with
    | ret _ => simp only [h2, bind_ok, ok.injEq] at h; subst h; rfl
    | vis _ _ => simp [h2] at h
    | div => simp [h2] at h
  | vis _ _ => simp [h1] at h
  | div => simp [h1] at h

/-- conditional: `new k` returns a cache at level 0 whose queue holds exactly the key `k`. The
hypotheses are the shared assumptions for `VecDeque::new` and `VecDeque::push_back`, for the view
`view` of the queue. -/
theorem BootLevelKeyCache_new_ok (view : View)
    (hnew : ZVecQueueNewSpec view)
    (hpush : ZVecQueuePushBackSpec view)
    (k : keystore2_crypto.zvec.ZVec) :
    ∃ s, BootLevelKeyCache.new k = ok s ∧ s.current.val = 0 ∧ view s.cache = [k] := by
  obtain ⟨q, hq, hv⟩ := hnew
  have hb : (view q).length < queueBound := by
    rw [hv]; simp only [List.length_nil, queueBound]; scalar_tac
  obtain ⟨q', hq', hv'⟩ := hpush q k hb
  refine ⟨{ current := 0#usize, cache := q' }, ?_, rfl, ?_⟩
  · simp [BootLevelKeyCache.new, hq, hq']
  · simpa [hv] using hv'

end Keystore2Verify.BootLevelKeys

namespace keystore2.boot_level_keys.BootLevelKeyCache
open Aeneas Aeneas.Std Result keystore2 keystore2.boot_level_keys
open Keystore2Verify.Externals Keystore2Verify.BootLevelKeys Keystore2Verify.SpecStyle
open keystore2.alloc.collections.vec_deque

/-- **Spec theorem for `keystore2::boot_level_keys::BootLevelKeyCache::new`**

Creates a cache initialized at boot level `0` whose queue contains exactly `[level_zero_key]`.
The queue contents come from the external `VecDeque::new` (`h_new`) and `VecDeque::push_back`
(`h_push`) contracts over the queue view `view`.
Intent: boot_level_keys.rs:201-205. -/
@[step]
theorem new_spec (view : View)
    (h_new : ZVecQueueNewSpec view)
    (h_push : ZVecQueuePushBackSpec view)
    (level_zero_key : keystore2_crypto.zvec.ZVec) :
    new level_zero_key ⦃ (result : BootLevelKeyCache) =>
      result.current.val = 0 ∧
      view result.cache = [level_zero_key] ⦄ := by
  obtain ⟨q, hq, hv⟩ := h_new
  have hb : (view q).length < queueBound := by
    rw [hv]
    simp only [List.length_nil, queueBound]
    scalar_tac
  obtain ⟨q', hq', hv'⟩ := h_push q level_zero_key hb
  unfold new
  step with of_eq_ok hq as ⟨c, hc⟩
  subst hc
  step with of_eq_ok hq' as ⟨c1, hc1⟩
  subst hc1
  step*

end keystore2.boot_level_keys.BootLevelKeyCache
