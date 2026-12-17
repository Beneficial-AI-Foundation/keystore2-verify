import Keystore2Verify.Specs.Defs.Error
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `keystore2::error::error_to_serialized_error`

`error_to_serialized_error` gives the code that a keystore2 `Error` has on the wire: the code of an
`Rc` or `Km` error, and `SYSTEM_ERROR` for a `Binder` or `BinderTransaction` error.

Source: "keystore2/src/error.rs"
-/

namespace keystore2.error
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::error::error_to_serialized_error`**

exact: `error_to_serialized_error` keeps the code of an `Rc` or a `Km` error, and maps a `Binder`
or a `BinderTransaction` error to `SYSTEM_ERROR`, the code 4. -/
@[step]
theorem error_to_serialized_error_spec (e : error.Error) :
    error_to_serialized_error e ⦃ (result : SerializedError) =>
      (∀ rcode, e = .Rc rcode → result = rcode) ∧
      (∀ ec, e = .Km ec → result = ec) ∧
      (∀ c n, e = .Binder c n → result = 4#i32) ∧
      (∀ s, e = .BinderTransaction s → result = 4#i32) ⦄ := by
  unfold error_to_serialized_error
  cases e <;> step* <;>
    simp [android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.SYSTEM_ERROR]

end keystore2.error
