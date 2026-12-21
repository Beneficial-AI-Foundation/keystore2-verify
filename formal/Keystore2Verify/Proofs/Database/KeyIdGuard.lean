/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `KeyIdGuard` and `KeyIdLockDb`

`KeyIdLockDb::try_get` locks a key id in a shared set and returns a `KeyIdGuard` for it,
or `None` when the id is already locked. The statements cover `KeyIdGuard::id` and the two
outcomes of `try_get`.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeyIdGuard
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyIdGuard}::id`**

exact: `id` never fails and returns the locked key id. -/
@[step]
theorem id_spec (self : database.KeyIdGuard) :
    id self ⦃ (result : Std.I64) =>
      result = self ⦄ := by
  unfold id
  step*

end keystore2.database.KeyIdGuard

namespace keystore2.database.KeyIdLockDb
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyIdLockDb}::try_get`**

dropped write: `try_get` inserts `key_id` into the set of locked ids through the mutex guard;
the translation discards the new set (idealisation I2), so no statement says that the id is now
locked, that a second `try_get` for it returns `None`, or that dropping the guard releases it.
conditional: if locking the mutex gives a guard `g`, `try_get` returns `Some(KeyIdGuard(key_id))`
when `key_id` is not in the set behind `g`, and `None` when it is. One read of the set
(idealisation I3). Hypotheses: `KeySetDerefMutSpec held` (the guard gives the set `held g`),
`KeySetInsertSpec elems`, `lock` returns `ok (Ok g)`, and, when `key_id` is not in the set, the
set has fewer than `usize::MAX` ids (a set never holds more; the insertion assumption is stated
below that size). The pre-condition on `lock` leaves out a poisoned mutex: `lock().unwrap()` panics
only if the private `Mutex<HashSet<i64>>` is poisoned, which is unreachable under I5, because every
operation under the lock is a `HashSet<i64>` operation or `Condvar::wait`, and `KeyIdGuard` drops
the guard before returning.
Intent: doc comment database.rs:608-611 (if the id is not taken, `try_get` returns a guard for
it; if it is already taken, `try_get` returns `None` immediately). -/
@[step]
theorem try_get_spec (self : database.KeyIdLockDb) (key_id : Std.I64)
    (held : KeySetGuard → KeySet) (elems : KeySet → List Std.I64)
    (hdm : KeySetDerefMutSpec held) (hins : KeySetInsertSpec elems)
    (g : KeySetGuard) (hlock : keySetLock self.locked_keys = ok (.Ok g))
    (hsize : key_id ∉ elems (held g) → (elems (held g)).length < Std.Usize.max) :
    try_get self key_id ⦃ (result : Option database.KeyIdGuard) =>
      (key_id ∉ elems (held g) → result = some key_id) ∧
      (key_id ∈ elems (held g) → result = none) ⦄ := by
  have hdom : key_id ∈ elems (held g) ∨ (elems (held g)).length < Std.Usize.max := by
    by_cases hmem : key_id ∈ elems (held g)
    · exact Or.inl hmem
    · exact Or.inr (hsize hmem)
  have hlock_spec := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hlock
  have hdm_spec : keySetDerefMut g ⦃ p => p.1 = held g ⦄ := by
    obtain ⟨back, hback, _⟩ := hdm g
    exact Keystore2Verify.SpecStyle.spec_of_ok hback rfl
  have hins_spec : keySetInsert (held g) key_id ⦃ p => p.1 = true ↔ key_id ∉ elems (held g) ⦄ := by
    obtain ⟨b, s', hins_eq, hb, _⟩ := hins (held g) key_id hdom
    exact Keystore2Verify.SpecStyle.spec_of_ok hins_eq hb
  unfold try_get
  step with hlock_spec as ⟨r, hr⟩
  subst hr
  unfold core.result.Result.unwrap
  step with hdm_spec as ⟨s, back, hs⟩
  subst hs
  step with hins_spec as ⟨b, s', hb⟩
  cases b
  · step*
  · step*

end keystore2.database.KeyIdLockDb
