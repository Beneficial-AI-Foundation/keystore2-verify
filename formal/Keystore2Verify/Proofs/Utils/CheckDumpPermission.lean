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
theorem check_dump_permission_ok (root : anyhow.Error → ErrRoot) (reads : BinderStatusReads) (answer : Str → PermAnswer)
    (hperm : CheckAndroidPermissionContract root reads answer) (c : ResponseCode.ResponseCode)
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
not granted, then `check_dump_permission` returns an error whose root class is `permOutcome reads (Rc c)
(answer perm)`: `Rc(c)` when the permission is denied, the Binder status code (`other`) when the
permission controller cannot be looked up, and the mapped Binder error when `checkPermission` fails.
Hypotheses: the contract for `check_android_permission` with the observation `answer`; the outcome
of the constant; the call returns (a returning path); the answer gives the error class `cl`.
Intent: the doc comment utils.rs:217-218 (an error if the permission cannot be verified or the
caller lacks it); utils.rs:219-221. -/
theorem check_dump_permission_err (root : anyhow.Error → ErrRoot) (reads : BinderStatusReads) (answer : Str → PermAnswer)
    (hperm : CheckAndroidPermissionContract root reads answer) (c : ResponseCode.ResponseCode)
    (hc : permissionDenied = ok c) (r : core.result.Result Unit anyhow.Error)
    (hcall : utils.check_android_permission
      (toStr "android.permission.DUMP") (error.Error.Rc c) = ok r)
    (cl : ErrRoot)
    (hans : permOutcome reads (error.Error.Rc c)
      (answer (toStr "android.permission.DUMP")) = some cl) :
    ∃ e, utils.check_dump_permission = ok (RErr e) ∧ root e = cl := by
  sorry

/-- conditional: if the constant `ResponseCode::PERMISSION_DENIED` is `ok c` and
`check_android_permission` fails with `x` for the permission `android.permission.DUMP` and the error
`Rc(c)`, `check_dump_permission` fails with the same `x`. One source of the failure: after the
lookup of the permission controller, `check_android_permission` arms a watch point around
`checkPermission`, and arming panics when the lock of the watchdog state is poisoned
(keystore2/watchdog/src/lib.rs:303-320); the lookup and the Binder call can panic too. Hypotheses:
the outcome of the constant and the failure of the call.
Intent: utils.rs:219-221 (the function is the call of `check_android_permission`; a panic in it is
not caught). -/
theorem check_dump_permission_fail (c : ResponseCode.ResponseCode)
    (hc : permissionDenied = ok c) (x : Error)
    (hcall : utils.check_android_permission
      (toStr "android.permission.DUMP") (error.Error.Rc c) = fail x) :
    utils.check_dump_permission = fail x := by
  sorry

end Keystore2Verify.Utils
