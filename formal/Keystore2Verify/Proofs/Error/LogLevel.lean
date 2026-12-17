/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Error

/-!
# Spec theorem for `keystore2::error::Error::log_level`

`Error::log_level` gives the level at which an error is logged, or `None` for an error that is not
logged: `Rc KEY_NOT_FOUND` is not logged, `Km KEY_USER_NOT_AUTHENTICATED` and
`Km ROLLBACK_RESISTANCE_UNAVAILABLE` are logged at `Info`, and every other error at `Error`.

Source: "keystore2/src/error.rs"
-/

namespace keystore2.error.Error
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::error::{keystore2::error::Error}::log_level`**

exact: `Error::log_level` of `Rc c` is `None` for `KEY_NOT_FOUND` (7) and `Some Error` for
every other code. `Error::log_level` of `Km c` is `Some Info` for `KEY_USER_NOT_AUTHENTICATED`
(-26) and `ROLLBACK_RESISTANCE_UNAVAILABLE` (-67), and `Some Error` for every other code.
`Error::log_level` of a `Binder` or a `BinderTransaction` error is `Some Error`. -/
@[step]
theorem log_level_spec (self : error.Error) :
    log_level self ⦃ (result : Option log.Level) =>
      (∀ rc, self = .Rc rc → result = (if rc = 7#i32 then none else some log.Level.Error)) ∧
      (∀ ec, self = .Km ec →
        result = (if ec = (-26)#i32 ∨ ec = (-67)#i32 then some log.Level.Info
          else some log.Level.Error)) ∧
      (∀ c n, self = .Binder c n → result = some log.Level.Error) ∧
      (∀ s, self = .BinderTransaction s → result = some log.Level.Error) ⦄ := by
  unfold log_level
  split
  · split
    · step*
      simp only [error.Error.Rc.injEq, reduceCtorEq, false_implies, implies_true, forall_eq',
        and_true]
      rw [ite_eq_left (by decide)]
    · rename_i rc _ h7
      step*
      have h7' : rc ≠ 7#i32 := h7
      simpa using h7'
  · split
    · step*
      simp only [error.Error.Km.injEq, reduceCtorEq, false_implies, implies_true, forall_eq',
        and_true, true_and]
      rw [ite_eq_left (Or.inl (by decide))]
    · step*
      simp only [error.Error.Km.injEq, reduceCtorEq, false_implies, implies_true, forall_eq',
        and_true, true_and]
      rw [ite_eq_left (Or.inr (by decide))]
    · rename_i ec _ h26 h67
      step*
      have h26' : ec ≠ (-26)#i32 := h26
      have h67' : ec ≠ (-67)#i32 := h67
      simp_all
  all_goals step*; simp

end keystore2.error.Error
