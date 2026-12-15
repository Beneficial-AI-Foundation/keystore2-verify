import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Proofs.BootLevelKeys.LevelAccessible

/-!
# Spec theorems for `SuperKeyManager::level_accessible`

`level_accessible` tells whether the key for a boot level can still be inferred from the boot
level key cache of the manager. The statement is for a manager with no cache and for a manager
with a cache.

Source: "keystore2/src/super_key.rs"
-/

namespace keystore2.super_key.SuperKeyManager
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey
open std.sync.poison.mutex
open std.sync.poison.mutex.MutexGuard.Insts

/-- **Spec theorem for `keystore2::super_key::{keystore2::super_key::SuperKeyManager}::level_accessible`**

boundary(MutexGuard::deref): the statement pins the cache `c` that the guard of the lock gives
(the content of the mutex, one read, idealisation I3).
conditional: if the manager has no boot level cache, the function returns `false`. In the
Rust source this path returns before the lock is taken. If the manager has a cache in the mutex
`m`, `m.lock()` returns the guard `g`, and the guard gives the cache `c`, the function never fails
and returns `true` exactly when `boot_level` is at least the current level of `c` and the queue of
`c` is not empty. The queue is read through `view`. The statement is about the cache `c` that the
guard gives; the translation does not tie `c` to the mutex, and does not show that the lock is
released. Hypotheses: the assumption about `Option::as_ref` at the mutex of the cache; only when
the manager has a cache in `m`: `m.lock()` returns a guard and the dereference of the guard
returns a cache `c` (a poisoned lock, which the `unwrap` at super_key.rs:372 turns into a panic,
is not stated); only when, in addition, `boot_level` is at least the current level of `c`: the
assumption about `VecDeque::is_empty`. Below the current level the `&&` of
boot_level_keys.rs:212 returns `false` before `is_empty` is called.
Intent: the doc comment boot_level_keys.rs:207 ("Report whether the key for the given level can be
inferred") with the comment boot_level_keys.rs:209-211 (not below the current level, and not at
the end of the cache), reached through super_key.rs:368-373. -/
@[step]
theorem level_accessible_spec
    (hasref : OptionAsRefSpec (Mutex boot_level_keys.BootLevelKeyCache))
    (view : ZVecQueue → List keystore2_crypto.zvec.ZVec)
    (self : SuperKeyManager) (boot_level : boot_level_keys.BootLevel)
    (hcache : ∀ m, self.data.boot_level_key_cache = some m →
      ∃ g c, Mutex.lock m = ok (.Ok g) ∧ CoreOpsDerefDeref.deref g = ok c ∧
        (c.current.val ≤ boot_level.val → ZVecQueueIsEmptySpec view)) :
    level_accessible self boot_level ⦃ (result : Bool) =>
      (self.data.boot_level_key_cache = none → result = false) ∧
      (∀ m g c, self.data.boot_level_key_cache = some m → Mutex.lock m = ok (.Ok g) →
        CoreOpsDerefDeref.deref g = ok c →
        (result = true ↔ c.current.val ≤ boot_level.val ∧ view c.cache ≠ [])) ⦄ := by
  unfold OptionAsRefSpec OptionAsRefAssumption at hasref
  cases hopt : self.data.boot_level_key_cache with
  | none =>
    have heq : level_accessible self boot_level = ok false := by
      unfold level_accessible
      simp [hopt, hasref, core.option.Option.is_some_and]
    rw [heq, WP.spec_ok]
    exact ⟨fun _ => rfl, fun _ _ _ hm => nomatch hm⟩
  | some m =>
    obtain ⟨g, c, hlock, hderef, hempty⟩ := hcache m hopt
    by_cases hle : c.current.val ≤ boot_level.val
    · obtain ⟨b, hb_eq, hb_iff⟩ :=
        Keystore2Verify.BootLevelKeys.BootLevelKeyCache_level_accessible_iff view (hempty hle) c boot_level
      have heq : level_accessible self boot_level = ok b := by
        unfold level_accessible
        simp [hopt, hasref, core.option.Option.is_some_and,
          level_accessible.closure.Insts.CoreOpsFunctionFnOnceTupleShared0MutexBootLevelKeyCacheBool.call_once,
          hlock, core.result.Result.unwrap, hderef, hb_eq]
      rw [heq, WP.spec_ok]
      refine ⟨(fun h => nomatch h), fun m' g' c' hm' hlock' hderef' => ?_⟩
      obtain rfl := Option.some.inj hm'
      rw [hlock] at hlock'
      obtain rfl := core.result.Result.Ok.inj (Result.ok_injective hlock')
      rw [hderef] at hderef'
      obtain rfl := Result.ok_injective hderef'
      exact hb_iff
    · have hlt : boot_level.val < c.current.val := by omega
      have hb_eq := Keystore2Verify.BootLevelKeys.BootLevelKeyCache_level_accessible_lt c boot_level hlt
      have heq : level_accessible self boot_level = ok false := by
        unfold level_accessible
        simp [hopt, hasref, core.option.Option.is_some_and,
          level_accessible.closure.Insts.CoreOpsFunctionFnOnceTupleShared0MutexBootLevelKeyCacheBool.call_once,
          hlock, core.result.Result.unwrap, hderef, hb_eq]
      rw [heq, WP.spec_ok]
      refine ⟨(fun h => nomatch h), fun m' g' c' hm' hlock' hderef' => ?_⟩
      obtain rfl := Option.some.inj hm'
      rw [hlock] at hlock'
      obtain rfl := core.result.Result.Ok.inj (Result.ok_injective hlock')
      rw [hderef] at hderef'
      obtain rfl := Result.ok_injective hderef'
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro hle' _
      exact hle hle'

end keystore2.super_key.SuperKeyManager
