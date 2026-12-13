import Keystore2Verify.Proofs.AttestationKeyUtils.GetUserGeneratedAttestationKey
import Keystore2Verify.Proofs.AttestationKeyUtils.LoadAttestKeyBlobAndCert

namespace keystore2.attestation_key_utils.load_attest_key_blob_and_cert.closure.Insts.CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals
open Keystore2Verify.AttestationKeyUtils (PermissionInputsReady CheckKeyPermissionContract)
open android_system_keystore2.aidl.android.system.keystore2

recall call_spec (root : anyhow.Error → ErrRoot)
    (uid : utils.AppUid) (ready : PermissionInputsReady)
    (hperm : CheckKeyPermissionContract root uid none ready)
    (k : KeyDescriptor.KeyDescriptor) (av : Option permission.KeyPermSet) (hr : ready .Use k av) :
    call () (k, av) ⦃ (result : core.result.Result Unit anyhow.Error) =>
      ∃ e, result = .Err e ∧ root e = ErrRoot.ks Permission.sysError ⦄

end keystore2.attestation_key_utils.load_attest_key_blob_and_cert.closure.Insts.CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError

namespace keystore2.attestation_key_utils

section GetUserGeneratedAttestationKey
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.SpecStyle
open Keystore2Verify.AttestationKeyUtils (Loaded ParseSubjectSpec)
open android_system_keystore2.aidl.android.system.keystore2

recall get_user_generated_attestation_key_spec (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (subject : List Std.U8 → Option (List Std.U8)) (dropsGuard : database.KeyIdGuard → Prop)
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db : database.KeystoreDB)
    (hload : load_attest_key_blob_and_cert key caller_uid db ⦃ (r, _) => StringCtxKeeps root r ⦄)
    (hparse : ∀ key_id_guard blob cert blob_metadata db1,
      load_attest_key_blob_and_cert key caller_uid db =
        ok (.Ok (key_id_guard, blob, cert, blob_metadata), db1) →
      CryptoCtxLaw root (alloc.vec.Vec Std.U8) ∧ ParseSubjectSpec subject)
    (hdrop : ∀ key_id_guard blob cert blob_metadata db1,
      load_attest_key_blob_and_cert key caller_uid db =
        ok (.Ok (key_id_guard, blob, cert, blob_metadata), db1) →
      subject cert.val = none → dropsGuard key_id_guard) :
    get_user_generated_attestation_key key caller_uid db ⦃ (res, db1) =>
      match res with
      | .Ok info => ∃ key_id_guard blob cert blob_metadata issuer_subject,
          load_attest_key_blob_and_cert key caller_uid db =
            ok (.Ok (key_id_guard, blob, cert, blob_metadata), db1) ∧
          subject cert.val = some issuer_subject.val ∧
          info = .UserGenerated key_id_guard blob blob_metadata issuer_subject
      | .Err e =>
          (∃ x, load_attest_key_blob_and_cert key caller_uid db = ok (.Err x, db1) ∧
            WithStringContext Loaded x e ∧ root e = root x) ∨
          (∃ key_id_guard blob cert blob_metadata,
            load_attest_key_blob_and_cert key caller_uid db =
              ok (.Ok (key_id_guard, blob, cert, blob_metadata), db1) ∧
            subject cert.val = none ∧
            root e = ErrRoot.crypto keystore2_crypto.error.Error.ExtractSubjectFailed) ⦄

end GetUserGeneratedAttestationKey

section LoadAttestKeyBlobAndCert
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.SpecStyle
open Keystore2Verify.AttestationKeyUtils (KsCtxAssumption Loaded)
open Keystore2Verify.Permission (invalidArgumentError)
open android_system_keystore2.aidl.android.system.keystore2
open load_attest_key_blob_and_cert.closure.Insts
  renaming CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError → loadCheck
open database.KeystoreDB renaming load_key_entry → loadKeyEntry

recall load_attest_key_blob_and_cert_spec (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db : database.KeystoreDB)
    (dropsGuard : database.KeyIdGuard → Prop)
    (hblob : key.domain = 3#i32 → KsCtxAssumption root Loaded ∧ ExternalsMore.KmErrorCodesSpec)
    (hload : key.domain ≠ 3#i32 →
      loadKeyEntry loadCheck db key database.KeyType.Client database.KeyEntryLoadBits.BOTH
        caller_uid () ⦃ (r, _) => StringCtxKeeps root r ⦄)
    (hks : ∀ key_id_guard key_entry db1, key.domain ≠ 3#i32 →
      loadKeyEntry loadCheck db key database.KeyType.Client database.KeyEntryLoadBits.BOTH
        caller_uid () = ok (.Ok (key_id_guard, key_entry), db1) →
      KsCtxAssumption root (alloc.vec.Vec Std.U8 × database.BlobMetaData))
    (hks2 : ∀ key_id_guard key_entry db1 kb, key.domain ≠ 3#i32 →
      loadKeyEntry loadCheck db key database.KeyType.Client database.KeyEntryLoadBits.BOTH
        caller_uid () = ok (.Ok (key_id_guard, key_entry), db1) →
      key_entry.key_blob_info = some kb →
      KsCtxAssumption root (alloc.vec.Vec Std.U8))
    (hdrop : ∀ key_id_guard key_entry db1, key.domain ≠ 3#i32 →
      loadKeyEntry loadCheck db key database.KeyType.Client database.KeyEntryLoadBits.BOTH
        caller_uid () = ok (.Ok (key_id_guard, key_entry), db1) →
      key_entry.key_blob_info = none ∨ key_entry.cert = none →
      dropsGuard key_id_guard) :
    load_attest_key_blob_and_cert key caller_uid db ⦃ (res, db1) =>
      match res with
      | .Ok (key_id_guard, blob, cert, blob_metadata) => key.domain ≠ 3#i32 ∧ ∃ key_entry,
          loadKeyEntry loadCheck db key database.KeyType.Client database.KeyEntryLoadBits.BOTH
            caller_uid () = ok (.Ok (key_id_guard, key_entry), db1) ∧
          key_entry.key_blob_info = some (blob, blob_metadata) ∧ key_entry.cert = some cert
      | .Err e =>
          (key.domain = 3#i32 ∧ db1 = db ∧ root e = ErrRoot.ks (error.Error.Km (-38)#i32)) ∨
          (key.domain ≠ 3#i32 ∧ ∃ x,
            loadKeyEntry loadCheck db key database.KeyType.Client database.KeyEntryLoadBits.BOTH
              caller_uid () = ok (.Err x, db1) ∧
            WithStringContext (database.KeyIdGuard × database.KeyEntry) x e ∧
            root e = root x) ∨
          (key.domain ≠ 3#i32 ∧ ∃ key_id_guard key_entry,
            loadKeyEntry loadCheck db key database.KeyType.Client database.KeyEntryLoadBits.BOTH
              caller_uid () = ok (.Ok (key_id_guard, key_entry), db1) ∧
            key_entry.key_blob_info = none ∧ root e = ErrRoot.ks invalidArgumentError) ∨
          (key.domain ≠ 3#i32 ∧ ∃ key_id_guard key_entry kb,
            loadKeyEntry loadCheck db key database.KeyType.Client database.KeyEntryLoadBits.BOTH
              caller_uid () = ok (.Ok (key_id_guard, key_entry), db1) ∧
            key_entry.key_blob_info = some kb ∧ key_entry.cert = none ∧
            root e = ErrRoot.ks invalidArgumentError) ⦄

end LoadAttestKeyBlobAndCert

end keystore2.attestation_key_utils

namespace Keystore2Verify.AttestationKeyUtils

section GetUserGeneratedAttestationKey
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open android_system_keystore2.aidl.android.system.keystore2
open attestation_key_utils renaming load_attest_key_blob_and_cert → loadAttest

recall get_user_generated_attestation_key_load_fail
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db : database.KeystoreDB)
    (er : Error) (hload : loadAttest key caller_uid db = fail er) :
    attestation_key_utils.get_user_generated_attestation_key key caller_uid db = fail er

end GetUserGeneratedAttestationKey

section LoadAttestKeyBlobAndCert
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.Permission
open android_system_keystore2.aidl.android.system.keystore2
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open attestation_key_utils.load_attest_key_blob_and_cert.closure.Insts
  renaming CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError → loadCheck
open database.KeystoreDB renaming load_key_entry → loadKeyEntry

recall load_attest_key_blob_and_cert_load_fail
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db : database.KeystoreDB)
    (hd : key.domain ≠ 3#i32) (er : Error)
    (hload : loadKeyEntry loadCheck db key database.KeyType.Client
      database.KeyEntryLoadBits.BOTH caller_uid () = fail er) :
    attestation_key_utils.load_attest_key_blob_and_cert key caller_uid db = fail er

recall load_attest_key_blob_and_cert_closure_decision (root : anyhow.Error → ErrRoot)
    (uid : utils.AppUid) (ctx : core.ffi.c_str.CStr)
    (ready : PermissionInputsReady) (hperm : CheckKeyPermissionContract root uid (some ctx) ready)
    (k : KeyDescriptor.KeyDescriptor) (av : Option permission.KeyPermSet) (hr : ready .Use k av) :
    loadCheck.call () (k, av) = permission.check_key_permission uid ctx permission.KeyPerm.Use k av

recall load_attest_key_blob_and_cert_closure_fail (root : anyhow.Error → ErrRoot)
    (uid : utils.AppUid) (ctx : core.ffi.c_str.CStr)
    (ready : PermissionInputsReady) (hperm : CheckKeyPermissionContract root uid (some ctx) ready)
    (k : KeyDescriptor.KeyDescriptor) (av : Option permission.KeyPermSet) (hr : ready .Use k av) (x : Error)
    (hx : permission.check_key_permission uid ctx permission.KeyPerm.Use k av = fail x) :
    loadCheck.call () (k, av) = fail x

end LoadAttestKeyBlobAndCert

end Keystore2Verify.AttestationKeyUtils
