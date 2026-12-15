import Keystore2Verify.Specs.Defs.Error

/-!
# Spec theorem for `keystore2::error::Error::sys`

`Error::sys()` is the short hand for `Error::Rc(ResponseCode::SYSTEM_ERROR)`.

Source: "keystore2/src/error.rs"
-/

namespace keystore2.error.Error
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::error::{keystore2::error::Error}::sys`**

exact: `Error::sys()` returns `Error::Rc` with the code 4, `ResponseCode::SYSTEM_ERROR`. -/
@[step]
theorem sys_spec :
    sys ⦃ (result : error.Error) =>
      result = error.Error.Rc 4#i32 ⦄ := by
  sorry

end keystore2.error.Error
