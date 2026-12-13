import Keystore2Verify.Proofs.Utils.AndroidUserId
import Keystore2Verify.Proofs.Utils.AppUid
import Keystore2Verify.Proofs.Utils.SecureUserId
import Keystore2Verify.Proofs.Utils.Challenge
import Keystore2Verify.Proofs.Utils.IsImeiAttestationTag
import Keystore2Verify.Proofs.Utils.CheckDeviceAttestationPermissions
import Keystore2Verify.Proofs.Utils.CheckUniqueIdAttestationPermissions
import Keystore2Verify.Proofs.Utils.CheckGetAppUidsAffectedBySidPermissions
import Keystore2Verify.Proofs.Utils.CheckDumpPermission
import Keystore2Verify.Proofs.Utils.KeyCharacteristicsToInternal
import Keystore2Verify.Proofs.Utils.KeyParametersToAuthorizations
import Keystore2Verify.Proofs.Utils.Compat2ResponseCode
import Keystore2Verify.Proofs.Utils.UiOpts2Compat
import Keystore2Verify.Proofs.Utils.AesGcm
import Keystore2Verify.Proofs.Utils.AppInfo
import Keystore2Verify.Proofs.Utils.Getpriority
import Keystore2Verify.Proofs.Utils.Setpriority

namespace keystore2.utils.AndroidUserId.Insts.CoreCmpPartialEqAndroidUserId
open Aeneas Aeneas.Std Result

recall eq_spec (self other : utils.AndroidUserId) :
    eq self other ⦃ (result : Bool) =>
      result = decide (self = other) ⦄

end keystore2.utils.AndroidUserId.Insts.CoreCmpPartialEqAndroidUserId

namespace keystore2.utils.AndroidUserId.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : utils.AndroidUserId) :
    clone self ⦃ (result : utils.AndroidUserId) =>
      result = self ⦄

end keystore2.utils.AndroidUserId.Insts.CoreCloneClone

namespace keystore2.utils.AndroidUserId.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

recall cmp_spec (self other : utils.AndroidUserId) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄

end keystore2.utils.AndroidUserId.Insts.CoreCmpOrd

namespace keystore2.utils.AndroidUserId.Insts.CoreCmpPartialOrdAndroidUserId
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : utils.AndroidUserId) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄

end keystore2.utils.AndroidUserId.Insts.CoreCmpPartialOrdAndroidUserId

namespace keystore2.utils.AppUid.Insts.CoreCmpPartialEqAppUid
open Aeneas Aeneas.Std Result

recall eq_spec (self other : utils.AppUid) :
    eq self other ⦃ (result : Bool) =>
      result = decide (self = other) ⦄

end keystore2.utils.AppUid.Insts.CoreCmpPartialEqAppUid

namespace keystore2.utils.AppUid.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : utils.AppUid) :
    clone self ⦃ (result : utils.AppUid) =>
      result = self ⦄

end keystore2.utils.AppUid.Insts.CoreCloneClone

namespace keystore2.utils.AppUid.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

recall cmp_spec (self other : utils.AppUid) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄

end keystore2.utils.AppUid.Insts.CoreCmpOrd

namespace keystore2.utils.AppUid.Insts.CoreCmpPartialOrdAppUid
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : utils.AppUid) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄

end keystore2.utils.AppUid.Insts.CoreCmpPartialOrdAppUid

namespace keystore2.utils.AppUid
open Aeneas Aeneas.Std Result
open Keystore2Verify.Utils

recall owning_user_spec (self : utils.AppUid) (hmu : MultiuserGetUserIdSpec) :
    owning_user self ⦃ (result : utils.AndroidUserId) =>
      result.val = self.val % 2 ^ 32 / 100000 ⦄

recall calling_spec (u : Std.U32) (hcall : binder.ThreadState.get_calling_uid = ok u) :
    calling ⦃ (result : utils.AppUid) =>
      result.val = u.val ⦄

end keystore2.utils.AppUid

namespace keystore2.utils.SecureUserId.Insts.CoreCmpPartialEqSecureUserId
open Aeneas Aeneas.Std Result

recall eq_spec (self other : utils.SecureUserId) :
    eq self other ⦃ (result : Bool) =>
      result = decide (self = other) ⦄

end keystore2.utils.SecureUserId.Insts.CoreCmpPartialEqSecureUserId

namespace keystore2.utils.SecureUserId.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : utils.SecureUserId) :
    clone self ⦃ (result : utils.SecureUserId) =>
      result = self ⦄

end keystore2.utils.SecureUserId.Insts.CoreCloneClone

namespace keystore2.utils.SecureUserId.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

recall cmp_spec (self other : utils.SecureUserId) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄

end keystore2.utils.SecureUserId.Insts.CoreCmpOrd

namespace keystore2.utils.SecureUserId.Insts.CoreCmpPartialOrdSecureUserId
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : utils.SecureUserId) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄

end keystore2.utils.SecureUserId.Insts.CoreCmpPartialOrdSecureUserId

namespace keystore2.utils.Challenge.Insts.CoreCmpPartialEqChallenge
open Aeneas Aeneas.Std Result

recall eq_spec (self other : utils.Challenge) :
    eq self other ⦃ (result : Bool) =>
      result = decide (self = other) ⦄

end keystore2.utils.Challenge.Insts.CoreCmpPartialEqChallenge

namespace keystore2.utils.Challenge.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : utils.Challenge) :
    clone self ⦃ (result : utils.Challenge) =>
      result = self ⦄

end keystore2.utils.Challenge.Insts.CoreCloneClone

namespace keystore2.utils.Challenge.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

recall cmp_spec (self other : utils.Challenge) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄

end keystore2.utils.Challenge.Insts.CoreCmpOrd

namespace keystore2.utils.Challenge.Insts.CoreCmpPartialOrdChallenge
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : utils.Challenge) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄

end keystore2.utils.Challenge.Insts.CoreCmpPartialOrdChallenge

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

recall is_imei_attestation_tag_spec (tag : Tag.Tag) :
    is_imei_attestation_tag tag ⦃ (result : Bool) =>
      result = decide (tag.val = -1879047478 ∨ tag.val = -1879047469) ⦄

end keystore2.utils

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Utils
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open ErrorCode.ErrorCode renaming CANNOT_ATTEST_IDS → cannotAttestIds

recall check_device_attestation_permissions_spec (root : anyhow.Error → ErrRoot)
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
          some (root e) ⦄

end keystore2.utils

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open ErrorCode.ErrorCode renaming CANNOT_ATTEST_IDS → cannotAttestIds

recall check_device_attestation_permissions_fail (c : ErrorCode.ErrorCode)
    (hc : cannotAttestIds = ok c) (x : Error)
    (hcall : utils.check_android_permission
      (toStr "android.permission.READ_PRIVILEGED_PHONE_STATE") (error.Error.Km c) = fail x) :
    utils.check_device_attestation_permissions = fail x

end Keystore2Verify.Utils

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Utils
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open ErrorCode.ErrorCode renaming CANNOT_ATTEST_IDS → cannotAttestIds

recall check_unique_id_attestation_permissions_spec (root : anyhow.Error → ErrRoot)
    (reads : BinderStatusReads) (answer : Str → PermAnswer)
    (hperm : CheckAndroidPermissionContract root reads answer) (c : ErrorCode.ErrorCode)
    (hc : cannotAttestIds = ok c)
    (hcall : check_android_permission
      (toStr "android.permission.REQUEST_UNIQUE_ID_ATTESTATION") (error.Error.Km c)
      ⦃ fun _ => True ⦄) :
    check_unique_id_attestation_permissions ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok _ => answer (toStr "android.permission.REQUEST_UNIQUE_ID_ATTESTATION") = .granted
      | .Err e => permOutcome reads (error.Error.Km c)
          (answer (toStr "android.permission.REQUEST_UNIQUE_ID_ATTESTATION")) =
          some (root e) ⦄

end keystore2.utils

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open ErrorCode.ErrorCode renaming CANNOT_ATTEST_IDS → cannotAttestIds

recall check_unique_id_attestation_permissions_fail (c : ErrorCode.ErrorCode)
    (hc : cannotAttestIds = ok c) (x : Error)
    (hcall : utils.check_android_permission
      (toStr "android.permission.REQUEST_UNIQUE_ID_ATTESTATION") (error.Error.Km c) = fail x) :
    utils.check_unique_id_attestation_permissions = fail x

end Keystore2Verify.Utils

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Utils
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open ErrorCode.ErrorCode renaming CANNOT_ATTEST_IDS → cannotAttestIds

recall check_get_app_uids_affected_by_sid_permissions_spec (root : anyhow.Error → ErrRoot)
    (reads : BinderStatusReads) (answer : Str → PermAnswer)
    (hperm : CheckAndroidPermissionContract root reads answer) (c : ErrorCode.ErrorCode)
    (hc : cannotAttestIds = ok c)
    (hcall : check_android_permission
      (toStr "android.permission.MANAGE_USERS") (error.Error.Km c)
      ⦃ fun _ => True ⦄) :
    check_get_app_uids_affected_by_sid_permissions
      ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok _ => answer (toStr "android.permission.MANAGE_USERS") = .granted
      | .Err e => permOutcome reads (error.Error.Km c)
          (answer (toStr "android.permission.MANAGE_USERS")) =
          some (root e) ⦄

end keystore2.utils

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open ErrorCode.ErrorCode renaming CANNOT_ATTEST_IDS → cannotAttestIds

recall check_get_app_uids_affected_by_sid_permissions_fail (c : ErrorCode.ErrorCode)
    (hc : cannotAttestIds = ok c) (x : Error)
    (hcall : utils.check_android_permission
      (toStr "android.permission.MANAGE_USERS") (error.Error.Km c) = fail x) :
    utils.check_get_app_uids_affected_by_sid_permissions = fail x

end Keystore2Verify.Utils

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Utils
open android_system_keystore2.aidl.android.system.keystore2
open ResponseCode.ResponseCode renaming PERMISSION_DENIED → permissionDenied

recall check_dump_permission_spec (root : anyhow.Error → ErrRoot)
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
          some (root e) ⦄

end keystore2.utils

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open android_system_keystore2.aidl.android.system.keystore2
open ResponseCode.ResponseCode renaming PERMISSION_DENIED → permissionDenied

recall check_dump_permission_fail (c : ResponseCode.ResponseCode)
    (hc : permissionDenied = ok c) (x : Error)
    (hcall : utils.check_android_permission
      (toStr "android.permission.DUMP") (error.Error.Rc c) = fail x) :
    utils.check_dump_permission = fail x

end Keystore2Verify.Utils

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open Keystore2Verify.Utils
open utils.key_characteristics_to_internal
open core.iter.adapters
open alloc.vec
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open closure.closure.Insts renaming CoreOpsFunctionFnMutTupleKeyParameterKeyParameter → innerFnMut

recall key_characteristics_to_internal_spec
    (key_characteristics : Vec KeyCharacteristics.KeyCharacteristics)
    (srcI : map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure →
      into_iter.IntoIter KeyParameter.KeyParameter)
    (fnI : map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure →
      closure.closure)
    (src : flatten.FlatMap (into_iter.IntoIter KeyCharacteristics.KeyCharacteristics)
      (map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure) closure
      key_parameter.KeyParameter
      (map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure) →
      into_iter.IntoIter KeyCharacteristics.KeyCharacteristics)
    (fn : flatten.FlatMap (into_iter.IntoIter KeyCharacteristics.KeyCharacteristics)
      (map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure) closure
      key_parameter.KeyParameter
      (map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure) → closure)
    (front : flatten.FlatMap (into_iter.IntoIter KeyCharacteristics.KeyCharacteristics)
      (map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure) closure
      key_parameter.KeyParameter
      (map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure) →
      Option (map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure))
    (valid : flatten.FlatMap (into_iter.IntoIter KeyCharacteristics.KeyCharacteristics)
      (map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure) closure
      key_parameter.KeyParameter
      (map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure) → Prop)
    (hmapDef : MapDefaultSpec innerFnMut srcI fnI) (hmapNext : MapNextSpec innerFnMut srcI fnI)
    (hflatDef : FlatMapDefaultSpec src fn front valid)
    (hflatNext : FlatMapNextSpec src fn front valid)
    (hconv : Keystore2Verify.KeyParameter.ValueFromKmParamContract)
    (sz : Std.Usize) (hsz : core.mem.size_of key_parameter.KeyParameter = ok sz) (hpos : 0 < sz.val)
    (hbound :
      max 4 (2 * (key_characteristics.val.flatMap (fun kc => kc.authorizations.val)).length) *
        sz.val ≤ Std.Isize.max) :
    key_characteristics_to_internal key_characteristics
      ⦃ (result : Vec key_parameter.KeyParameter) =>
      List.Forall₂ (fun (ckp : KeyCharacteristics.KeyCharacteristics × KeyParameter.KeyParameter)
          (r : key_parameter.KeyParameter) =>
        Keystore2Verify.KeyParameter.DecodesTo ckp.2 r.value ∧
          r.security_level = ckp.1.securityLevel)
        (key_characteristics.val.flatMap
          (fun kc => (kc.authorizations).val.map (fun kp => (kc, kp)))) result.val ⦄

end keystore2.utils

namespace keystore2.utils.key_characteristics_to_internal.closure.Insts.CoreOpsFunctionFnMutTupleKeyCharacteristicsMapIntoIterKeyParameterGlobalclosure
open Aeneas Aeneas.Std Result
open Keystore2Verify.Utils
open core.iter.adapters
open alloc.vec
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open utils.key_characteristics_to_internal.closure.closure.Insts renaming
  CoreOpsFunctionFnMutTupleKeyParameterKeyParameter → innerFnMut

recall call_mut_spec (kc : KeyCharacteristics.KeyCharacteristics)
    (srcI : map.Map (into_iter.IntoIter KeyParameter.KeyParameter)
        utils.key_characteristics_to_internal.closure.closure →
      into_iter.IntoIter KeyParameter.KeyParameter)
    (fnI : map.Map (into_iter.IntoIter KeyParameter.KeyParameter)
        utils.key_characteristics_to_internal.closure.closure →
      utils.key_characteristics_to_internal.closure.closure)
    (hmapDef : MapDefaultSpec innerFnMut srcI fnI) :
    call_mut () kc
      ⦃ (result : map.Map (into_iter.IntoIter KeyParameter.KeyParameter)
          utils.key_characteristics_to_internal.closure.closure ×
          utils.key_characteristics_to_internal.closure) =>
      ∃ m, result = (m, ()) ∧ srcI m = kc.authorizations ∧ fnI m = kc.securityLevel ⦄

end keystore2.utils.key_characteristics_to_internal.closure.Insts.CoreOpsFunctionFnMutTupleKeyCharacteristicsMapIntoIterKeyParameterGlobalclosure

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open Keystore2Verify.Utils
open utils.key_parameters_to_authorizations
open closure.Insts renaming CoreOpsFunctionFnMutTupleKeyParameterAuthorization → authFnMut
open core.iter.adapters
open alloc.vec

recall key_parameters_to_authorizations_spec (parameters : Vec key_parameter.KeyParameter)
    (src : map.Map (into_iter.IntoIter key_parameter.KeyParameter) closure →
      into_iter.IntoIter key_parameter.KeyParameter)
    (fn : map.Map (into_iter.IntoIter key_parameter.KeyParameter) closure → closure)
    (hdef : MapDefaultSpec authFnMut src fn) (hnext : MapNextSpec authFnMut src fn)
    (hconv : Keystore2Verify.KeyParameter.KmParamFromValueContract) :
    key_parameters_to_authorizations parameters
      ⦃ (result : Vec
          android_system_keystore2.aidl.android.system.keystore2.Authorization.Authorization) =>
      List.Forall₂ (fun p a =>
        a.keyParameter =
            { tag := Keystore2Verify.KeyParameter.tagNum p.value,
              value := Keystore2Verify.KeyParameter.kmArm p.value } ∧
          a.securityLevel = p.security_level) parameters.val result.val ⦄

end keystore2.utils

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Utils

recall compat_2_response_code_spec (rc : Std.U32)
    (hc : rc.val ≤ 2 → ApcCompatCodesSpec)
    (hr : 3 ≤ rc.val → ExternalsMore.ApcResponseCodesSpec) :
    compat_2_response_code rc
      ⦃ (result : android_security_apc.aidl.android.security.apc.ResponseCode.ResponseCode) =>
      (rc.val = 0 → result = 0#i32) ∧ (rc.val = 1 → result = 1#i32) ∧
      (rc.val = 2 → result = 2#i32) ∧ (rc.val = 3 → result = 3#i32) ∧
      (rc.val = 4 → result = 4#i32) ∧ (5 ≤ rc.val → result = 5#i32) ⦄

end keystore2.utils

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open Keystore2Verify.Utils

recall ui_opts_2_compat_spec (opt : Std.I32) (hf : UiOptionFlagsSpec) :
    ui_opts_2_compat opt ⦃ (result : keystore2_apc_compat.ApcCompatUiOptions) =>
      (result.inverted = true ↔ (opt &&& 1#i32) ≠ 0#i32) ∧
      (result.magnified = true ↔ (opt &&& 2#i32) ≠ 0#i32) ⦄

end keystore2.utils

namespace keystore2.utils.AesGcm.Blanket
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Utils

recall decrypt_spec {T : Type} (inst : utils.AesGcmKey T) (self : T)
    (data iv tag k : Slice Std.U8)
    (r : core.result.Result keystore2_crypto.zvec.ZVec keystore2_crypto.error.Error)
    (root : anyhow.Error → ErrRoot) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : CryptoCtxLaw root keystore2_crypto.zvec.ZVec)
    (hk : inst.key self = ok k)
    (hdec : keystore2_crypto.aes_gcm_decrypt data iv tag k = ok r) :
    decrypt inst self data iv tag
      ⦃ (result : core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) =>
      match result with
      | .Ok z => r = .Ok z
      | .Err e => ∃ x, r = .Err x ∧ root e = ErrRoot.crypto x ⦄

recall encrypt_spec {T : Type} (inst : utils.AesGcmKey T) (self : T)
    (plaintext k : Slice Std.U8)
    (r : core.result.Result
      (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8)
      keystore2_crypto.error.Error)
    (root : anyhow.Error → ErrRoot) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : CryptoCtxLaw root
      (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8))
    (gcmOpen : Keystore2Verify.SuperKey.GcmOpenFn) (ivGen : Slice Std.U8 → Slice Std.U8 → Bool)
    (hlen : ∀ c, r = .Ok c → Keystore2Verify.EcCrypto.AesGcmEncryptSpec)
    (hseal : ∀ c, r = .Ok c → Keystore2Verify.SuperKey.AesGcmSealSpec gcmOpen)
    (hkey : ∀ c, r = .Ok c → AesGcmEncryptKeySpec ivGen)
    (hk : inst.key self = ok k)
    (henc : keystore2_crypto.aes_gcm_encrypt plaintext k = ok r) :
    encrypt inst self plaintext
      ⦃ (result : core.result.Result
          (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8) anyhow.Error) =>
      match result with
      | .Ok c => r = .Ok c ∧ c.1.val.length = plaintext.length ∧
          c.2.1.val.length = 12 ∧ c.2.2.val.length = 16 ∧ (k.length = 16 ∨ k.length = 32) ∧
          gcmOpen k.val c.2.1.val c.1.val c.2.2.val = some plaintext.val
      | .Err e => ∃ x, r = .Err x ∧ root e = ErrRoot.crypto x ⦄

end keystore2.utils.AesGcm.Blanket

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open utils.AesGcm renaming Blanket.decrypt → aesGcmDecrypt, Blanket.encrypt → aesGcmEncrypt

recall AesGcm_encrypt_key_fails {T : Type} (inst : utils.AesGcmKey T) (self : T)
    (plaintext : Slice Std.U8) (e : Error) (hk : inst.key self = fail e) :
    aesGcmEncrypt inst self plaintext = fail e

end Keystore2Verify.Utils

namespace keystore2.utils.AppInfo.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify.Utils

recall default_spec (hdef : OptionDefaultI32Spec) :
    utils.AppInfo.Insts.CoreDefaultDefault.default ⦃ (result : utils.AppInfo) =>
      result = { target_sdk := none, is_system_app := false } ⦄

end keystore2.utils.AppInfo.Insts.CoreDefaultDefault

namespace keystore2.utils.AppInfo.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : utils.AppInfo) :
    clone self ⦃ (result : utils.AppInfo) =>
      result = self ⦄

end keystore2.utils.AppInfo.Insts.CoreCloneClone

namespace keystore2.utils.AppInfo.Insts.CoreCmpPartialEqAppInfo
open Aeneas Aeneas.Std Result
open Keystore2Verify.Utils

recall eq_spec (self other : utils.AppInfo)
    (heq : self.is_system_app = other.is_system_app → OptionEqI32Spec) :
    eq self other ⦃ (result : Bool) =>
      (result = true ↔ self = other) ⦄

end keystore2.utils.AppInfo.Insts.CoreCmpPartialEqAppInfo

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Utils
open libc.unix.linux_like.linux.gnu renaming PRIO_PROCESS → prioProcess,
  getpriority → libcGetpriority

recall getpriority_spec (s0 s1 s2 : ThreadPrioState)
    (hprio : GetprioritySpec s0 s1 s2)
    (p : Std.U32) (r e : Std.I32)
    (hcl : errno_clear = ok ()) (hp : prioProcess = ok p)
    (hr : libcGetpriority p 0#u32 = ok r) (he : errno_read = ok e)
    (logged : Str → log.Level → Bool)
    (hdispatch : e ≠ 0#i32 → ExternalsMore.LogDispatchSpec logged)
    (hlogRet : e ≠ 0#i32 →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::utils") log.Level.Warn) :
    getpriority ⦃ (result : Option Std.I32) =>
      (e = 0#i32 → result = some r ∧
        GetpriorityTrace s0 s1 s2 r 0#i32 ∧ s2.errno = 0#i32 ∧
        r.val = s1.nice ∧ s2.nice = s1.nice ∧ ValidNice r.val ∧
        (EnvNiceUnchanged s0 s1 → r.val = s0.nice ∧ s2.nice = s0.nice)) ∧
      (e ≠ 0#i32 → result = none ∧
        GetpriorityTrace s0 s1 s2 (-1)#i32 e ∧ s2.errno = e ∧ s2.errno ≠ 0#i32 ∧
        s2.nice = s1.nice ∧ (EnvNiceUnchanged s0 s1 → s2.nice = s0.nice) ∧
        (ExternalsMore.LogLevelEnabled log.Level.Warn →
          logged (toStr "keystore2::utils") log.Level.Warn = true)) ⦄

end keystore2.utils

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open libc.unix.linux_like.linux.gnu renaming PRIO_PROCESS → prioProcess,
  getpriority → libcGetpriority

recall getpriority_ok (s0 s1 s2 : ThreadPrioState)
    (hprio : GetprioritySpec s0 s1 s2) (r : Std.I32) :
    utils.getpriority = ok (some r) →
      GetpriorityTrace s0 s1 s2 r 0#i32 ∧ s2.errno = 0#i32 ∧
      r.val = s1.nice ∧ s2.nice = s1.nice ∧ ValidNice r.val ∧
      (EnvNiceUnchanged s0 s1 → r.val = s0.nice ∧ s2.nice = s0.nice)

recall getpriority_errno (s0 s1 s2 : ThreadPrioState)
    (hprio : GetprioritySpec s0 s1 s2)
    (logged : Str → log.Level → Bool) (hdispatch : ExternalsMore.LogDispatchSpec logged) :
    utils.getpriority = ok none →
      ∃ e, GetpriorityTrace s0 s1 s2 (-1)#i32 e ∧ s2.errno ≠ 0#i32 ∧
        s2.nice = s1.nice ∧ (EnvNiceUnchanged s0 s1 → s2.nice = s0.nice) ∧
        (ExternalsMore.LogLevelEnabled log.Level.Warn →
          logged (toStr "keystore2::utils") log.Level.Warn = true)

end Keystore2Verify.Utils

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Utils
open libc.unix.linux_like.linux.gnu renaming PRIO_PROCESS → prioProcess,
  setpriority → libcSetpriority

recall setpriority_spec (prio : Std.I32) (s0 s1 s2 : ThreadPrioState)
    (canRaise : Int → Int → Prop)
    (hprio : SetprioritySpec s0 s1 s2 prio canRaise)
    (p : Std.U32) (r : Std.I32)
    (hcl : errno_clear = ok ()) (hp : prioProcess = ok p)
    (hr : libcSetpriority p 0#u32 prio = ok r)
    (he : r ≠ 0#i32 → errno_read ⦃ fun _ => True ⦄)
    (logged : Str → log.Level → Bool)
    (hdispatch : r ≠ 0#i32 → ExternalsMore.LogDispatchSpec logged)
    (hlogRet : r ≠ 0#i32 →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::utils") log.Level.Warn) :
    setpriority prio ⦃ (result : Unit) =>
      result = () ∧
      (r = 0#i32 →
        SetpriorityTrace s0 s1 s2 prio 0#i32 canRaise ∧
        (clampNice prio.val < s1.nice → canRaise s1.nice (clampNice prio.val)) ∧
        s2.nice = clampNice prio.val ∧ s2.errno = 0#i32 ∧ ValidNice s2.nice ∧
        (EnvNiceUnchanged s0 s1 →
          clampNice prio.val < s0.nice → canRaise s0.nice (clampNice prio.val))) ∧
      (r ≠ 0#i32 →
        SetpriorityTrace s0 s1 s2 prio (-1)#i32 canRaise ∧
        s2.errno ≠ 0#i32 ∧ s2.nice = s1.nice ∧
        (EnvNiceUnchanged s0 s1 → s2.nice = s0.nice) ∧
        (ExternalsMore.LogLevelEnabled log.Level.Warn →
          logged (toStr "keystore2::utils") log.Level.Warn = true)) ⦄

end keystore2.utils

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open libc.unix.linux_like.linux.gnu renaming PRIO_PROCESS → prioProcess,
  setpriority → libcSetpriority

recall setpriority_ok (s0 s1 s2 : ThreadPrioState) (prio : Std.I32)
    (canRaise : Int → Int → Prop)
    (hprio : SetprioritySpec s0 s1 s2 prio canRaise)
    (hsuc : s2.errno = 0#i32) :
    utils.setpriority prio = ok () →
      SetpriorityTrace s0 s1 s2 prio 0#i32 canRaise ∧
      (clampNice prio.val < s1.nice → canRaise s1.nice (clampNice prio.val)) ∧
      s2.nice = clampNice prio.val ∧ ValidNice s2.nice ∧
      (EnvNiceUnchanged s0 s1 →
        clampNice prio.val < s0.nice → canRaise s0.nice (clampNice prio.val))

recall setpriority_failed (s0 s1 s2 : ThreadPrioState) (prio : Std.I32)
    (canRaise : Int → Int → Prop)
    (hprio : SetprioritySpec s0 s1 s2 prio canRaise)
    (hfail : s2.errno ≠ 0#i32)
    (logged : Str → log.Level → Bool) (hdispatch : ExternalsMore.LogDispatchSpec logged) :
    utils.setpriority prio = ok () →
      SetpriorityTrace s0 s1 s2 prio (-1)#i32 canRaise ∧
      s2.nice = s1.nice ∧ (EnvNiceUnchanged s0 s1 → s2.nice = s0.nice) ∧
      (∃ e : Std.I32, utils.errno_read = ok e) ∧
      (ExternalsMore.LogLevelEnabled log.Level.Warn →
        logged (toStr "keystore2::utils") log.Level.Warn = true)

end Keystore2Verify.Utils
