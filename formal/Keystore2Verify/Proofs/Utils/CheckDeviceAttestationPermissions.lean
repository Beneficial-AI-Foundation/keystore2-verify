/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Specs.Defs.Utils

/-!
# Spec theorems for `keystore2::utils::check_device_attestation_permissions`

`check_device_attestation_permissions` checks that the caller holds the permission
`android.permission.READ_PRIVILEGED_PHONE_STATE` through `check_android_permission`, and returns an
error with the keystore2 error `Km(CANNOT_ATTEST_IDS)` when it does not. The spec theorem covers the
runs where the permission check returns; a separate statement covers a panic in it.

Source: "keystore2/src/utils.rs"
-/

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Utils
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open ErrorCode.ErrorCode renaming CANNOT_ATTEST_IDS → cannotAttestIds

/-- **Spec theorem for `keystore2::utils::check_device_attestation_permissions`**

boundary(IPermissionController::checkPermission): the statement pins the permission and the
outcome `answer` of the permission check for the calling app; the permissions granted to apps are
ambient state that the model does not represent.
conditional: if the constant `ErrorCode::CANNOT_ATTEST_IDS` is `ok c` and `check_android_permission`
returns for the permission `android.permission.READ_PRIVILEGED_PHONE_STATE` and the error `Km(c)`,
then `check_device_attestation_permissions` returns `Ok(())` when the permission is granted, and
otherwise an error whose root class is `permOutcome reads (Km c) (answer perm)`: `Km(c)` when the
permission is denied, the Binder status code (`other`) when the permission controller cannot be
looked up, and the mapped Binder error when `checkPermission` fails. A panic of
`check_android_permission` is `check_device_attestation_permissions_fail`. Hypotheses: the contract
for `check_android_permission` with the observation `answer`; the outcome of the constant; the call
returns (a returning path).
Intent: the doc comment utils.rs:185-187 (an error if the permission cannot be verified or the
caller lacks it, otherwise silent success); the test `check_device_attestation_permissions_test`
(utils/tests.rs:20-29), which expects the root cause `Km(CANNOT_ATTEST_IDS)` when the permission is
missing; utils.rs:188-193. -/
@[step]
theorem check_device_attestation_permissions_spec (root : anyhow.Error → ErrRoot)
    (reads : BinderStatusReads) (answer : Str → PermAnswer)
    (hperm : CheckAndroidPermissionContract root reads answer) (c : ErrorCode.ErrorCode)
    (hc : cannotAttestIds = ok c)
    (hcall : check_android_permission
      (toStr "android.permission.READ_PRIVILEGED_PHONE_STATE") (error.Error.Km c)
      ⦃ fun _ => True ⦄) :
    check_device_attestation_permissions ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok _ => answer (toStr "android.permission.READ_PRIVILEGED_PHONE_STATE") = .granted
      | .Err e => permOutcome reads (error.Error.Km c)
          (answer (toStr "android.permission.READ_PRIVILEGED_PHONE_STATE")) =
          some (root e) ⦄ := by
  unfold check_device_attestation_permissions
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hc as ⟨c', hc'⟩
  subst hc'
  step with Keystore2Verify.StepAdapters.spec_with_eq hcall as ⟨r, hr⟩
  have hout := hperm.2 _ _ _ hr
  cases h : answer (toStr "android.permission.READ_PRIVILEGED_PHONE_STATE") with
  | granted =>
    simp only [h, permOutcome] at hout
    subst r
    rfl
  | denied | noController | failed =>
    simp only [h, permOutcome] at hout
    obtain ⟨e, rfl, he⟩ := hout
    simp only [permOutcome, he]

end keystore2.utils

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open ErrorCode.ErrorCode renaming CANNOT_ATTEST_IDS → cannotAttestIds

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
  simp [keystore2.utils.check_device_attestation_permissions, hc, hcall]

end Keystore2Verify.Utils
