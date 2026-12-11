import Keystore2Verify.Specs.Defs.Error

namespace Keystore2Verify.Error
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode

/-- conditional: `Error::perm()` returns `Error::Rc(PERMISSION_DENIED)`, the code 6. Hypothesis:
the assumption about the `ResponseCode` constants (`KsResponseCodesSpec`).
Intent: doc comment error.rs:94 (short hand for `Error::Rc(ResponseCode::PERMISSION_DENIED)`) and
ResponseCode.aidl (`PERMISSION_DENIED = 6`). -/
theorem Error_perm (h : ExternalsMore.KsResponseCodesSpec) :
    error.Error.perm = ok (error.Error.Rc 6#i32) := by
  sorry

end Keystore2Verify.Error
