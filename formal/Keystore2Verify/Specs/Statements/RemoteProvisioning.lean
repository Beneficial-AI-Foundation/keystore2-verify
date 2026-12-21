/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.RemoteProvisioning.RemProvState
import Keystore2Verify.Proofs.RemoteProvisioning.IsRkpOnly
import Keystore2Verify.Proofs.RemoteProvisioning.IsRkpEnabled
import Keystore2Verify.Proofs.RemoteProvisioning.IsAsymmetricKey
import Keystore2Verify.Proofs.RemoteProvisioning.GetRkpdAttestationKey

/-!
# Exported statements for `RemoteProvisioning`

The statements of `Proofs/RemoteProvisioning/`, restated with `recall`.
-/

namespace keystore2.remote_provisioning.RemProvState.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open Keystore2Verify.RemoteProvisioning (SecurityLevelDefaultSpec)

recall default_spec (h : SecurityLevelDefaultSpec) :
    default ⦃ (result : RemProvState) =>
      result = { security_level := (0#i32 : SecurityLevel.SecurityLevel) } ⦄

/-- info: 'keystore2.remote_provisioning.RemProvState.Insts.CoreDefaultDefault.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 SecurityLevel.SecurityLevel.Insts.CoreDefaultDefault.default] -/
#guard_msgs (whitespace := lax) in
#print axioms default_spec

end keystore2.remote_provisioning.RemProvState.Insts.CoreDefaultDefault

namespace keystore2.remote_provisioning.RemProvState
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open keystore2.rustutils.android.system_properties
open Keystore2Verify.RemoteProvisioning
  (propBool StringIsEmptySpec CoreSliceIterAnySpec IsAsymParam)
open keystore2.remote_provisioning.RemProvState.is_asymmetric_key.closure.Insts
  renaming CoreOpsFunctionFnMutTupleShared0KeyParameterBool → asymClosure

recall new_spec (security_level : SecurityLevel.SecurityLevel) :
    new security_level ⦃ (result : RemProvState) =>
      result = { security_level := security_level } ⦄

/-- info: 'keystore2.remote_provisioning.RemProvState.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms new_spec

recall is_rkp_only_spec (self : RemProvState)
    (h_strongbox : self.security_level = 2#i32 →
      read_bool (toStr "remote_provisioning.strongbox.rkp_only") false ⦃ fun _ => True ⦄)
    (h_tee : self.security_level = 1#i32 →
      read_bool (toStr "remote_provisioning.tee.rkp_only") false ⦃ fun _ => True ⦄) :
    is_rkp_only self ⦃ (result : Bool) =>
      (self.security_level = 2#i32 → ∃ r,
        read_bool (toStr "remote_provisioning.strongbox.rkp_only") false = ok r ∧
        result = propBool r) ∧
      (self.security_level = 1#i32 → ∃ r,
        read_bool (toStr "remote_provisioning.tee.rkp_only") false = ok r ∧
        result = propBool r) ∧
      (self.security_level ≠ 1#i32 → self.security_level ≠ 2#i32 → result = false) ⦄

/-- info: 'keystore2.remote_provisioning.RemProvState.is_rkp_only_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 read_bool] -/
#guard_msgs (whitespace := lax) in
#print axioms is_rkp_only_spec

recall is_rkp_enabled_spec (self : RemProvState)
    (h_read : read (toStr "remote_provisioning.hostname") ⦃ fun _ => True ⦄)
    (hie : ∀ value, read (toStr "remote_provisioning.hostname") = ok (.Ok (some value)) →
      StringIsEmptySpec) :
    is_rkp_enabled self ⦃ (result : Bool) =>
      ∃ r, read (toStr "remote_provisioning.hostname") = ok r ∧
      (∀ value, r = .Ok (some value) → result = decide (value ≠ "")) ∧
      (r = .Ok none ∨ (∃ e, r = .Err e) → result = false) ⦄

/-- info: 'keystore2.remote_provisioning.RemProvState.is_rkp_enabled_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.string.String.is_empty,
 rustutils.android.system_properties.read] -/
#guard_msgs (whitespace := lax) in
#print axioms is_rkp_enabled_spec

recall is_asymmetric_key_spec (self : RemProvState) (params : Slice KeyParameter.KeyParameter)
    (hany : CoreSliceIterAnySpec asymClosure) :
    is_asymmetric_key self params ⦃ (result : Bool) =>
      (result = true ↔ ∃ p ∈ params.val, IsAsymParam p) ⦄

/-- info: 'keystore2.remote_provisioning.RemProvState.is_asymmetric_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.path.PathBuf,
 std.time.SystemTime,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms is_asymmetric_key_spec

end keystore2.remote_provisioning.RemProvState

namespace keystore2.remote_provisioning
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.SpecStyle
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open keystore2.android_security_rkp_aidl.aidl.android.security.rkp.RemotelyProvisionedKey
  renaming RemotelyProvisionedKey → RemotelyProvisionedKey

recall get_rkpd_attestation_key_spec (root : anyhow.Error → ErrRoot)
    (security_level : SecurityLevel.SecurityLevel) (caller_uid : utils.AppUid)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (h_name : globals.get_remotely_provisioned_component_name security_level
      ⦃ (r : core.result.Result String anyhow.Error) => StringCtxKeeps root r ⦄)
    (drops : watchdog_rs.WatchPoint → Prop)
    (h_watch : ∀ rpc_name, globals.get_remotely_provisioned_component_name security_level =
        ok (.Ok rpc_name) →
      watchdog_helper.watchdog.watch_millis (toStr "Calling get_rkpd_attestation_key()")
        1000#u64 ⦃ (w : Option watchdog_rs.WatchPoint) =>
          DatabaseKeystoreDb.WatchDropReturns drops w ⦄)
    (h_deref : ∀ rpc_name, globals.get_remotely_provisioned_component_name security_level =
        ok (.Ok rpc_name) →
      ExternalsMore.StringDerefSpec ∧ (ExternalsMore.utf8Bytes rpc_name).length ≤ Std.Usize.max)
    (h_rkpd : ∀ rpc_name (s : Str),
      globals.get_remotely_provisioned_component_name security_level = ok (.Ok rpc_name) →
      s.val = ExternalsMore.utf8Bytes rpc_name →
      rkpd_client.get_rkpd_attestation_key s (IScalar.hcast .U32 caller_uid)
        ⦃ fun _ => True ⦄) :
    get_rkpd_attestation_key security_level caller_uid
      ⦃ (result : core.result.Result RemotelyProvisionedKey anyhow.Error) =>
      match result with
      | .Ok v => ∃ (rpc_name : String) (s : Str),
          globals.get_remotely_provisioned_component_name security_level = ok (.Ok rpc_name) ∧
          s.val = ExternalsMore.utf8Bytes rpc_name ∧
          rkpd_client.get_rkpd_attestation_key s (IScalar.hcast .U32 caller_uid) = ok (.Ok v)
      | .Err e =>
          (∃ x, globals.get_remotely_provisioned_component_name security_level = ok (.Err x) ∧
            WithStringContext String x e ∧ root e = root x) ∨
          (∃ (rpc_name : String) (s : Str),
            globals.get_remotely_provisioned_component_name security_level = ok (.Ok rpc_name) ∧
            s.val = ExternalsMore.utf8Bytes rpc_name ∧
            rkpd_client.get_rkpd_attestation_key s (IScalar.hcast .U32 caller_uid) =
              ok (.Err e)) ⦄

/-- info: 'keystore2.remote_provisioning.get_rkpd_attestation_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 binder.is_declared,
 rkpd_client.get_rkpd_attestation_key,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 watchdog_helper.watchdog.watch_millis,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.string.String.push_str,
 core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 anyhow.Error.Insts.CoreConvertFrom.from,
 binder.StatusCode.Insts.CoreFmtDebug.fmt,
 binder.StatusCode.Insts.CoreFmtDisplay.fmt,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_hardware_security_rkp.aidl.android.hardware.security.keymint.IRemotelyProvisionedComponent.BpRemotelyProvisionedComponent,
 ErrorCode.ErrorCode.HARDWARE_TYPE_UNAVAILABLE,
 SecurityLevel.SecurityLevel.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms get_rkpd_attestation_key_spec

end keystore2.remote_provisioning
