/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Specs.Defs.Utils

/-!
# Spec theorems for `keystore2::utils::check_dump_permission`

`check_dump_permission` checks that the caller holds the permission `android.permission.DUMP`
through `check_android_permission`, and returns an error with the keystore2 error
`Rc(PERMISSION_DENIED)` when it does not. The spec theorem covers the runs where the permission
check returns; a separate statement covers a panic in it.

Source: "keystore2/src/utils.rs"
-/

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Utils
open android_system_keystore2.aidl.android.system.keystore2
open ResponseCode.ResponseCode renaming PERMISSION_DENIED → permissionDenied

/-- **Spec theorem for `keystore2::utils::check_dump_permission`**

boundary(IPermissionController::checkPermission): the statement pins the permission and the
outcome `answer` of the permission check for the calling app; the permissions granted to apps are
ambient state that the model does not represent.
conditional: if the constant `ResponseCode::PERMISSION_DENIED` is `ok c` and
`check_android_permission` returns for the permission `android.permission.DUMP` and the error
`Rc(c)`, then `check_dump_permission` returns `Ok(())` when the permission is granted, and otherwise
an error whose root class is `permOutcome reads (Rc c) (answer perm)`: `Rc(c)` when the permission
is denied, the Binder status code (`other`) when the permission controller cannot be looked up, and
the mapped Binder error when `checkPermission` fails. A panic of `check_android_permission` is
`check_dump_permission_fail`. Hypotheses: the contract for `check_android_permission` with the
observation `answer`; the outcome of the constant; the call returns (a returning path).
Intent: the doc comment utils.rs:217-218 (an error if the permission cannot be verified or the
caller lacks it, otherwise silent success); utils.rs:219-221. -/
@[step]
theorem check_dump_permission_spec (root : anyhow.Error → ErrRoot)
    (reads : BinderStatusReads) (answer : Str → PermAnswer)
    (hperm : CheckAndroidPermissionContract root reads answer) (c : ResponseCode.ResponseCode)
    (hc : permissionDenied = ok c)
    (hcall : check_android_permission
      (toStr "android.permission.DUMP") (error.Error.Rc c)
      ⦃ fun _ => True ⦄) :
    check_dump_permission ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok _ => answer (toStr "android.permission.DUMP") = .granted
      | .Err e => permOutcome reads (error.Error.Rc c)
          (answer (toStr "android.permission.DUMP")) =
          some (root e) ⦄ := by
  unfold check_dump_permission
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hc as ⟨c', hc'⟩
  subst hc'
  step with Keystore2Verify.StepAdapters.spec_with_eq hcall as ⟨r, hr⟩
  have hout := hperm.2 _ _ _ hr
  cases h : answer (toStr "android.permission.DUMP") with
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
open android_system_keystore2.aidl.android.system.keystore2
open ResponseCode.ResponseCode renaming PERMISSION_DENIED → permissionDenied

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
  simp [keystore2.utils.check_dump_permission, hc, hcall]

end Keystore2Verify.Utils
