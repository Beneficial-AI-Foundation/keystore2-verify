import Keystore2Verify.Specs.Defs.Utils

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open android_system_keystore2.aidl.android.system.keystore2
open ResponseCode.ResponseCode renaming PERMISSION_DENIED → permissionDenied

/-- boundary(IPermissionController::checkPermission): the statement pins the permission and the
outcome `answer` of the permission check for the calling app; the permissions granted to apps are
ambient state that the model does not represent.
conditional: if the constant `ResponseCode::PERMISSION_DENIED` is `ok c`, `check_android_permission`
returns for the permission `android.permission.DUMP` and the error `Rc(c)`, and the permission is
granted, then `check_dump_permission` returns `Ok(())`. Hypotheses: the contract for
`check_android_permission` with the observation `answer`; the outcome of the constant; the call
returns (a returning path); the answer is `granted`.
Intent: the doc comment utils.rs:217-218 (an error if the permission cannot be verified or the
caller lacks it, otherwise silent success) and utils.rs:219-221. -/
theorem check_dump_permission_ok (root : anyhow.Error → ErrRoot) (answer : Str → PermAnswer)
    (hperm : CheckAndroidPermissionContract root answer) (c : ResponseCode.ResponseCode)
    (hc : permissionDenied = ok c) (r : core.result.Result Unit anyhow.Error)
    (hcall : utils.check_android_permission
      (toStr "android.permission.DUMP") (error.Error.Rc c) = ok r)
    (hans : answer (toStr "android.permission.DUMP") = .granted) :
    utils.check_dump_permission = ok (ROk ()) := by
  sorry

/-- boundary(IPermissionController::checkPermission): the statement pins the permission and the
outcome `answer` of the permission check for the calling app; the permissions granted to apps are
ambient state that the model does not represent.
conditional: if the constant `ResponseCode::PERMISSION_DENIED` is `ok c`, `check_android_permission`
returns for the permission `android.permission.DUMP` and the error `Rc(c)`, and the permission is
not granted, then `check_dump_permission` returns an error whose root class is `permOutcome (Rc c)
(answer perm)`: `Rc(c)` when the permission is denied, the Binder status code (`other`) when the
permission controller cannot be looked up, and the mapped Binder error when `checkPermission` fails.
Hypotheses: the contract for `check_android_permission` with the observation `answer`; the outcome
of the constant; the call returns (a returning path); the answer gives the error class `cl`.
Intent: the doc comment utils.rs:217-218 (an error if the permission cannot be verified or the
caller lacks it); utils.rs:219-221. -/
theorem check_dump_permission_err (root : anyhow.Error → ErrRoot) (answer : Str → PermAnswer)
    (hperm : CheckAndroidPermissionContract root answer) (c : ResponseCode.ResponseCode)
    (hc : permissionDenied = ok c) (r : core.result.Result Unit anyhow.Error)
    (hcall : utils.check_android_permission
      (toStr "android.permission.DUMP") (error.Error.Rc c) = ok r)
    (cl : ErrRoot)
    (hans : permOutcome (error.Error.Rc c)
      (answer (toStr "android.permission.DUMP")) = some cl) :
    ∃ e, utils.check_dump_permission = ok (RErr e) ∧ root e = cl := by
  sorry

end Keystore2Verify.Utils
