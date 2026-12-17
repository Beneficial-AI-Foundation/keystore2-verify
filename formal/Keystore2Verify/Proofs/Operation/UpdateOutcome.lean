import Keystore2Verify.Specs.Defs.Operation
import Keystore2Verify.Proofs.Error.ErrorToSerializedError

/-!
# Spec theorem for `Operation::update_outcome`

`update_outcome` leaves an `Ok` result and the outcome unchanged. For an `Err e` it returns the
error unchanged and records `ErrorCode se` as the outcome, where `se` is the serialized form of
`e`.

Source: "keystore2/src/operation.rs"
-/

namespace keystore2.operation.Operation
open Aeneas Aeneas.Std Result
open android_system_keystore2.aidl.android.system.keystore2

/-- **Spec theorem for `keystore2::operation::{keystore2::operation::Operation}::update_outcome`**

exact: `update_outcome` returns `err` unchanged. If `err` is `Ok`, the outcome `locked_outcome` is
unchanged. If `err` is `Err e`, the outcome becomes `ErrorCode se`, whatever it was before. The
serialized error `se` is the response code `r` for `Rc r`, the error code `ec` for `Km ec`, and
`ResponseCode::SYSTEM_ERROR` for the two binder errors (`Binder` and `BinderTransaction`). -/
@[step]
theorem update_outcome_spec {T : Type} (self : operation.Operation)
    (locked_outcome : operation.Outcome) (err : core.result.Result T error.Error) :
    update_outcome self locked_outcome err ⦃
        ((res : core.result.Result T error.Error), (outcome : operation.Outcome)) =>
      res = err ∧
      match res with
      | .Ok _ => outcome = locked_outcome
      | .Err e =>
          ∃ se, outcome = .ErrorCode se ∧
            (∀ r, e = .Rc r → se = r) ∧ (∀ ec, e = .Km ec → se = ec) ∧
            (∀ a b, e = .Binder a b → se = ResponseCode.ResponseCode.SYSTEM_ERROR) ∧
            (∀ a, e = .BinderTransaction a →
              se = ResponseCode.ResponseCode.SYSTEM_ERROR) ⦄ := by
  cases err with
  | Ok _ =>
    unfold update_outcome
    simp
  | Err e =>
    cases e with
    | Rc r =>
      unfold update_outcome error.error_to_serialized_error
      simp
    | Km ec =>
      unfold update_outcome error.error_to_serialized_error
      simp
    | Binder _ _ =>
      unfold update_outcome error.error_to_serialized_error
      simp
    | BinderTransaction _ =>
      unfold update_outcome error.error_to_serialized_error
      simp

end keystore2.operation.Operation
