import Keystore2Verify.Proofs.AttestationKeyUtils.GetUserGeneratedAttestationKey
import Keystore2Verify.Proofs.AttestationKeyUtils.LoadAttestKeyBlobAndCert

namespace Keystore2Verify.AttestationKeyUtils

section GetUserGeneratedAttestationKey
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open android_system_keystore2.aidl.android.system.keystore2
open attestation_key_utils renaming load_attest_key_blob_and_cert → loadAttest

recall get_user_generated_attestation_key_load_err (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : ExternalsMore.AnyWalkedCtxSpec walks root (database.KeyIdGuard × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 ×
      database.BlobMetaData))
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db db1 : database.KeystoreDB)
    (e : anyhow.Error) (hwalk : walks e) (hload : loadAttest key caller_uid db = ok (.Err e, db1)) :
    ∃ e', attestation_key_utils.get_user_generated_attestation_key key caller_uid db =
        ok (.Err e', db1) ∧ root e' = root e

recall get_user_generated_attestation_key_load_fail
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db : database.KeystoreDB)
    (er : Error) (hload : loadAttest key caller_uid db = fail er) :
    attestation_key_utils.get_user_generated_attestation_key key caller_uid db = fail er

recall get_user_generated_attestation_key_parse_err (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : ExternalsMore.AnyWalkedCtxSpec (fun _ => False) root (database.KeyIdGuard × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 ×
      database.BlobMetaData))
    (hcrypto : CryptoCtxLaw root (alloc.vec.Vec Std.U8))
    (subject : List Std.U8 → Option (List Std.U8)) (hps : ParseSubjectSpec subject)
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db db1 : database.KeystoreDB)
    (g : database.KeyIdGuard) (blob cert : alloc.vec.Vec Std.U8) (bmeta : database.BlobMetaData)
    (hload : loadAttest key caller_uid db = ok (.Ok (g, blob, cert, bmeta), db1))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hsub : subject cert.val = none) :
    ∃ e, attestation_key_utils.get_user_generated_attestation_key key caller_uid db =
        ok (.Err e, db1) ∧
      root e = ErrRoot.crypto keystore2_crypto.error.Error.ExtractSubjectFailed

recall get_user_generated_attestation_key_ok (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : ExternalsMore.AnyWalkedCtxSpec (fun _ => False) root (database.KeyIdGuard × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 ×
      database.BlobMetaData))
    (hcrypto : CryptoCtxLaw root (alloc.vec.Vec Std.U8))
    (subject : List Std.U8 → Option (List Std.U8)) (hps : ParseSubjectSpec subject)
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db db1 : database.KeystoreDB)
    (g : database.KeyIdGuard) (blob cert : alloc.vec.Vec Std.U8) (bmeta : database.BlobMetaData)
    (hload : loadAttest key caller_uid db = ok (.Ok (g, blob, cert, bmeta), db1))
    (s : List Std.U8) (hsub : subject cert.val = some s) :
    ∃ v, attestation_key_utils.get_user_generated_attestation_key key caller_uid db =
        ok (.Ok (attestation_key_utils.AttestationKeyInfo.UserGenerated g blob bmeta v), db1) ∧
      v.val = s

end GetUserGeneratedAttestationKey

section LoadAttestKeyBlobAndCert
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.Permission
open android_system_keystore2.aidl.android.system.keystore2
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open attestation_key_utils.load_attest_key_blob_and_cert.closure.Insts
  renaming CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError → loadCheck
open database.KeystoreDB renaming load_key_entry → loadKeyEntry

recall load_attest_key_blob_and_cert_blob (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : KsCtxAssumption root Loaded) (hec : ExternalsMore.KmErrorCodesSpec)
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db : database.KeystoreDB)
    (hd : key.domain = 3#i32) :
    ∃ e, attestation_key_utils.load_attest_key_blob_and_cert key caller_uid db =
        ok (.Err e, db) ∧ root e = ErrRoot.ks (error.Error.Km (-38)#i32)

recall load_attest_key_blob_and_cert_load_err (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root (database.KeyIdGuard × database.KeyEntry))
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db db1 : database.KeystoreDB)
    (hd : key.domain ≠ 3#i32) (e : anyhow.Error) (hwalk : walks e)
    (hload : loadKeyEntry loadCheck db key database.KeyType.Client
      database.KeyEntryLoadBits.BOTH caller_uid () = ok (.Err e, db1)) :
    ∃ e', attestation_key_utils.load_attest_key_blob_and_cert key caller_uid db =
        ok (.Err e', db1) ∧ root e' = root e

recall load_attest_key_blob_and_cert_load_fail
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db : database.KeystoreDB)
    (hd : key.domain ≠ 3#i32) (er : Error)
    (hload : loadKeyEntry loadCheck db key database.KeyType.Client
      database.KeyEntryLoadBits.BOTH caller_uid () = fail er) :
    attestation_key_utils.load_attest_key_blob_and_cert key caller_uid db = fail er

recall load_attest_key_blob_and_cert_no_blob (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : ExternalsMore.AnyWalkedCtxSpec (fun _ => False) root (database.KeyIdGuard × database.KeyEntry))
    (hks : KsCtxAssumption root (alloc.vec.Vec Std.U8 × database.BlobMetaData))
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db db1 : database.KeystoreDB)
    (hd : key.domain ≠ 3#i32) (g : database.KeyIdGuard) (entry : database.KeyEntry)
    (hload : loadKeyEntry loadCheck db key database.KeyType.Client
      database.KeyEntryLoadBits.BOTH caller_uid () = ok (.Ok (g, entry), db1))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hblob : entry.key_blob_info = none) :
    ∃ e, attestation_key_utils.load_attest_key_blob_and_cert key caller_uid db =
        ok (.Err e, db1) ∧ root e = ErrRoot.ks invalidArgumentError

recall load_attest_key_blob_and_cert_no_cert (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : ExternalsMore.AnyWalkedCtxSpec (fun _ => False) root (database.KeyIdGuard × database.KeyEntry))
    (hks : KsCtxAssumption root (alloc.vec.Vec Std.U8 × database.BlobMetaData))
    (hks2 : KsCtxAssumption root (alloc.vec.Vec Std.U8))
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db db1 : database.KeystoreDB)
    (hd : key.domain ≠ 3#i32) (g : database.KeyIdGuard) (entry : database.KeyEntry)
    (hload : loadKeyEntry loadCheck db key database.KeyType.Client
      database.KeyEntryLoadBits.BOTH caller_uid () = ok (.Ok (g, entry), db1))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (blob : alloc.vec.Vec Std.U8 × database.BlobMetaData)
    (hblob : entry.key_blob_info = some blob) (hcert : entry.cert = none) :
    ∃ e, attestation_key_utils.load_attest_key_blob_and_cert key caller_uid db =
        ok (.Err e, db1) ∧ root e = ErrRoot.ks invalidArgumentError

recall load_attest_key_blob_and_cert_ok (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : ExternalsMore.AnyWalkedCtxSpec (fun _ => False) root (database.KeyIdGuard × database.KeyEntry))
    (hks : KsCtxAssumption root (alloc.vec.Vec Std.U8 × database.BlobMetaData))
    (hks2 : KsCtxAssumption root (alloc.vec.Vec Std.U8))
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db db1 : database.KeystoreDB)
    (hd : key.domain ≠ 3#i32) (g : database.KeyIdGuard) (entry : database.KeyEntry)
    (hload : loadKeyEntry loadCheck db key database.KeyType.Client
      database.KeyEntryLoadBits.BOTH caller_uid () = ok (.Ok (g, entry), db1))
    (blob : alloc.vec.Vec Std.U8) (bmeta : database.BlobMetaData)
    (cert : alloc.vec.Vec Std.U8)
    (hblob : entry.key_blob_info = some (blob, bmeta)) (hcert : entry.cert = some cert) :
    attestation_key_utils.load_attest_key_blob_and_cert key caller_uid db =
      ok (.Ok (g, blob, cert, bmeta), db1)

recall load_attest_key_blob_and_cert_closure_no_sid (root : anyhow.Error → ErrRoot)
    (uid : utils.AppUid) (ready : PermissionInputsReady) (hperm : CheckKeyPermissionContract root uid none ready)
    (k : KeyDescriptor.KeyDescriptor) (av : Option permission.KeyPermSet) (hr : ready .Use k av) :
    ∃ e, loadCheck.call () (k, av) = ok (.Err e) ∧ root e = ErrRoot.ks Permission.sysError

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
