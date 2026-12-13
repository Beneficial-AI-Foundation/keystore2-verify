import Keystore2Verify.Proofs.RemoteProvisioning.RemProvState
import Keystore2Verify.Proofs.RemoteProvisioning.IsRkpOnly
import Keystore2Verify.Proofs.RemoteProvisioning.IsRkpEnabled
import Keystore2Verify.Proofs.RemoteProvisioning.IsAsymmetricKey
import Keystore2Verify.Proofs.RemoteProvisioning.GetRkpdAttestationKey

namespace keystore2.remote_provisioning.RemProvState.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open Keystore2Verify.RemoteProvisioning (SecurityLevelDefaultSpec)

recall default_spec (h : SecurityLevelDefaultSpec) :
    default ⦃ (result : RemProvState) =>
      result = { security_level := (0#i32 : SecurityLevel.SecurityLevel) } ⦄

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

recall is_rkp_enabled_spec (self : RemProvState)
    (h_read : read (toStr "remote_provisioning.hostname") ⦃ fun _ => True ⦄)
    (hie : ∀ value, read (toStr "remote_provisioning.hostname") = ok (.Ok (some value)) →
      StringIsEmptySpec) :
    is_rkp_enabled self ⦃ (result : Bool) =>
      ∃ r, read (toStr "remote_provisioning.hostname") = ok r ∧
      (∀ value, r = .Ok (some value) → result = decide (value ≠ "")) ∧
      (r = .Ok none ∨ (∃ e, r = .Err e) → result = false) ⦄

recall is_asymmetric_key_spec (self : RemProvState) (params : Slice KeyParameter.KeyParameter)
    (hany : CoreSliceIterAnySpec asymClosure) :
    is_asymmetric_key self params ⦃ (result : Bool) =>
      (result = true ↔ ∃ p ∈ params.val, IsAsymParam p) ⦄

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

end keystore2.remote_provisioning

namespace Keystore2Verify.RemoteProvisioning

section GetRkpdAttestationKey
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open remote_provisioning renaming get_rkpd_attestation_key → getRkpdKey
open android_security_rkp_aidl.aidl.android.security.rkp.RemotelyProvisionedKey
  renaming RemotelyProvisionedKey → RemotelyProvisionedKey

recall get_rkpd_attestation_key_downstream_fail (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : ExternalsMore.AnyWalkedCtxSpec walks root String)
    (security_level : SecurityLevel.SecurityLevel) (caller_uid : utils.AppUid)
    (nm : String)
    (hname : globals.get_remotely_provisioned_component_name security_level = ok (.Ok nm))
    (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis (toStr "Calling get_rkpd_attestation_key()")
      1000#u64 = ok w)
    (drops : watchdog_rs.WatchPoint → Prop)
    (hwdrop : DatabaseKeystoreDb.WatchDropReturns drops w)
    (hderef : ExternalsMore.StringDerefSpec)
    (hlen : (ExternalsMore.utf8Bytes nm).length ≤ Std.Usize.max)
    (s : Str) (hs : s.val = ExternalsMore.utf8Bytes nm)
    (x : Error)
    (hrkpd : rkpd_client.get_rkpd_attestation_key s (IScalar.hcast .U32 caller_uid) =
      fail x) :
    getRkpdKey security_level caller_uid = fail x

recall get_rkpd_attestation_key_watch_fail (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : ExternalsMore.AnyWalkedCtxSpec walks root String)
    (security_level : SecurityLevel.SecurityLevel) (caller_uid : utils.AppUid)
    (nm : String)
    (hname : globals.get_remotely_provisioned_component_name security_level = ok (.Ok nm))
    (x : Error)
    (hw : watchdog_helper.watchdog.watch_millis (toStr "Calling get_rkpd_attestation_key()")
      1000#u64 = fail x) :
    getRkpdKey security_level caller_uid = fail x

end GetRkpdAttestationKey

end Keystore2Verify.RemoteProvisioning
