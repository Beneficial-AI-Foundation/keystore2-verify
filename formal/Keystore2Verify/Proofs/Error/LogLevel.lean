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
  cases self with
  | Rc rc =>
    dsimp only
    split
    · simp; decide
    · rename_i h7
      have h7' : rc ≠ 7#i32 := h7
      simp [h7']
  | Km ec =>
    dsimp only
    split
    · simp; decide
    · simp; decide
    · rename_i h26 h67
      have h26' : ec ≠ (-26)#i32 := h26
      have h67' : ec ≠ (-67)#i32 := h67
      simp [h26', h67']
  | Binder _ _ => simp
  | BinderTransaction _ => simp

end keystore2.error.Error
