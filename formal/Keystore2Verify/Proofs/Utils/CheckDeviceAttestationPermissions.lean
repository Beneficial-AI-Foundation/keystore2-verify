import Keystore2Verify.Specs.Defs.Utils

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open ErrorCode.ErrorCode renaming CANNOT_ATTEST_IDS → cannotAttestIds

/-- boundary(IPermissionController::checkPermission): the statement pins the permission and the
outcome `answer` of the permission check for the calling app; the permissions granted to apps are
ambient state that the model does not represent.
conditional: if the constant `ErrorCode::CANNOT_ATTEST_IDS` is `ok c`, `check_android_permission`
returns for the permission `android.permission.READ_PRIVILEGED_PHONE_STATE` and the error `Km(c)`,
and the permission is granted, then `check_device_attestation_permissions` returns `Ok(())`.
Hypotheses: the contract for `check_android_permission` with the observation `answer`; the outcome
of the constant; the call returns (a returning path); the answer is `granted`.
Intent: the doc comment utils.rs:185-187 (an error if the permission cannot be verified or the
caller lacks it, otherwise silent success) and utils.rs:188-193. -/
theorem check_device_attestation_permissions_ok (root : anyhow.Error → ErrRoot)
    (reads : BinderStatusReads) (answer : Str → PermAnswer)
    (hperm : CheckAndroidPermissionContract root reads answer) (c : ErrorCode.ErrorCode)
    (hc : cannotAttestIds = ok c) (r : core.result.Result Unit anyhow.Error)
    (hcall : utils.check_android_permission
      (toStr "android.permission.READ_PRIVILEGED_PHONE_STATE") (error.Error.Km c) = ok r)
    (hans : answer (toStr "android.permission.READ_PRIVILEGED_PHONE_STATE") = .granted) :
    utils.check_device_attestation_permissions = ok (ROk ()) := by
  sorry

/-- boundary(IPermissionController::checkPermission): the statement pins the permission and the
outcome `answer` of the permission check for the calling app; the permissions granted to apps are
ambient state that the model does not represent.
conditional: if the constant `ErrorCode::CANNOT_ATTEST_IDS` is `ok c`, `check_android_permission`
returns for the permission `android.permission.READ_PRIVILEGED_PHONE_STATE` and the error `Km(c)`,
and the permission is not granted, then `check_device_attestation_permissions` returns an error
whose root class is `permOutcome reads (Km c) (answer perm)`: `Km(c)` when the permission is denied, the
Binder status code (`other`) when the permission controller cannot be looked up, and the mapped
Binder error when `checkPermission` fails. Hypotheses: the contract for `check_android_permission`
with the observation `answer`; the outcome of the constant; the call returns (a returning path); the
answer gives the error class `cl`.
Intent: the doc comment utils.rs:185-187 (an error if the permission cannot be verified or the
caller lacks it); the test `check_device_attestation_permissions_test` (utils/tests.rs:20-29), which
expects the root cause `Km(CANNOT_ATTEST_IDS)` when the permission is missing; utils.rs:188-193. -/
theorem check_device_attestation_permissions_err (root : anyhow.Error → ErrRoot)
    (reads : BinderStatusReads) (answer : Str → PermAnswer)
    (hperm : CheckAndroidPermissionContract root reads answer) (c : ErrorCode.ErrorCode)
    (hc : cannotAttestIds = ok c) (r : core.result.Result Unit anyhow.Error)
    (hcall : utils.check_android_permission
      (toStr "android.permission.READ_PRIVILEGED_PHONE_STATE") (error.Error.Km c) = ok r)
    (cl : ErrRoot)
    (hans : permOutcome reads (error.Error.Km c)
      (answer (toStr "android.permission.READ_PRIVILEGED_PHONE_STATE")) = some cl) :
    ∃ e, utils.check_device_attestation_permissions = ok (RErr e) ∧ root e = cl := by
  sorry

/-- conditional: if the constant `ErrorCode::CANNOT_ATTEST_IDS` is `ok c` and
`check_android_permission` fails with `x` for the permission
`android.permission.READ_PRIVILEGED_PHONE_STATE` and the error `Km(c)`,
`check_device_attestation_permissions` fails with the same `x`. One source of the failure: after the
lookup of the permission controller, `check_android_permission` arms a watch point around
`checkPermission`, and arming panics when the lock of the watchdog state is poisoned
(keystore2/watchdog/src/lib.rs:303-320); the lookup and the Binder call can panic too. Hypotheses:
the outcome of the constant and the failure of the call.
Intent: utils.rs:188-193 (the function is the call of `check_android_permission`; a panic in it is
not caught). -/
theorem check_device_attestation_permissions_fail (c : ErrorCode.ErrorCode)
    (hc : cannotAttestIds = ok c) (x : Error)
    (hcall : utils.check_android_permission
      (toStr "android.permission.READ_PRIVILEGED_PHONE_STATE") (error.Error.Km c) = fail x) :
    utils.check_device_attestation_permissions = fail x := by
  sorry

end Keystore2Verify.Utils
