/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.AttestationKeyUtils.GetUserGeneratedAttestationKey
import Keystore2Verify.Proofs.AttestationKeyUtils.LoadAttestKeyBlobAndCert

/-!
# Exported statements for `AttestationKeyUtils`

The statements of `Proofs/AttestationKeyUtils/`, restated with `recall`.
-/

namespace keystore2.attestation_key_utils.load_attest_key_blob_and_cert.closure.Insts
namespace CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError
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

/-- info: 'keystore2.attestation_key_utils.load_attest_key_blob_and_cert.closure.Insts.CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError.call_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_selinux.check_permission,
 keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context,
 utils.check_key_permission,
 alloc.fmt.format,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.ffi.c_str.CString,
 core.ffi.c_str.CStr,
 core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt,
 keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms call_spec

end CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError
end keystore2.attestation_key_utils.load_attest_key_blob_and_cert.closure.Insts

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
      CryptoCtxSpec root (alloc.vec.Vec Std.U8) ∧ ParseSubjectSpec subject)
    (hdrop : ∀ key_id_guard blob cert blob_metadata db1,
      load_attest_key_blob_and_cert key caller_uid db =
        ok (.Ok (key_id_guard, blob, cert, blob_metadata), db1) →
      subject cert.val = none → dropsGuard key_id_guard) :
    get_user_generated_attestation_key key caller_uid db ⦃
        ((res : core.result.Result attestation_key_utils.AttestationKeyInfo anyhow.Error),
         (db1 : database.KeystoreDB)) =>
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

/-- info: 'keystore2.attestation_key_utils.get_user_generated_attestation_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_crypto.parse_subject_from_certificate,
 rusqlite.Connection,
 utils.check_key_permission,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.time.Duration,
 database.KeystoreDB.is_locked_error,
 database.KeystoreDB.load_key_entry_internal,
 watchdog_helper.watchdog.watch,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.from_micros,
 std.hash.random.RandomState,
 std.thread.functions.sleep,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode.INVALID_ARGUMENT] -/
#guard_msgs (whitespace := lax) in
#print axioms get_user_generated_attestation_key_spec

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
open Keystore2Verify.AttestationKeyUtils (loadAttestationEntry AttestationEntryUseContract)

recall load_attest_key_blob_and_cert_spec (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db : database.KeystoreDB)
    (dropsGuard : database.KeyIdGuard → Prop)
    (hblob : key.domain = 3#i32 → KsCtxAssumption root Loaded ∧ ExternalsMore.KmErrorCodesSpec)
    (hload : key.domain ≠ 3#i32 →
      loadAttestationEntry db key caller_uid ⦃ (r, _) => StringCtxKeeps root r ⦄)
    (hentry : ∀ key_id_guard key_entry db1, key.domain ≠ 3#i32 →
      loadAttestationEntry db key caller_uid = ok (.Ok (key_id_guard, key_entry), db1) →
      AttestationEntryUseContract root dropsGuard key_id_guard key_entry) :
    load_attest_key_blob_and_cert key caller_uid db ⦃
        ((res : core.result.Result (database.KeyIdGuard × alloc.vec.Vec Std.U8 ×
            alloc.vec.Vec Std.U8 × database.BlobMetaData) anyhow.Error),
         (db1 : database.KeystoreDB)) =>
      match res with
      | .Ok (key_id_guard, blob, cert, blob_metadata) => key.domain ≠ 3#i32 ∧ ∃ key_entry,
          loadAttestationEntry db key caller_uid = ok (.Ok (key_id_guard, key_entry), db1) ∧
          key_entry.key_blob_info = some (blob, blob_metadata) ∧ key_entry.cert = some cert
      | .Err e =>
          (key.domain = 3#i32 ∧ db1 = db ∧ root e = ErrRoot.ks (error.Error.Km (-38)#i32)) ∨
          (key.domain ≠ 3#i32 ∧ ∃ x, loadAttestationEntry db key caller_uid = ok (.Err x, db1) ∧
            WithStringContext (database.KeyIdGuard × database.KeyEntry) x e ∧ root e = root x) ∨
          (key.domain ≠ 3#i32 ∧ ∃ key_id_guard key_entry,
            loadAttestationEntry db key caller_uid = ok (.Ok (key_id_guard, key_entry), db1) ∧
            key_entry.key_blob_info = none ∧ root e = ErrRoot.ks invalidArgumentError) ∨
          (key.domain ≠ 3#i32 ∧ ∃ key_id_guard key_entry kb,
            loadAttestationEntry db key caller_uid = ok (.Ok (key_id_guard, key_entry), db1) ∧
            key_entry.key_blob_info = some kb ∧ key_entry.cert = none ∧
            root e = ErrRoot.ks invalidArgumentError) ⦄

/-- info: 'keystore2.attestation_key_utils.load_attest_key_blob_and_cert_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 utils.check_key_permission,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.time.Duration,
 database.KeystoreDB.is_locked_error,
 database.KeystoreDB.load_key_entry_internal,
 watchdog_helper.watchdog.watch,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.from_micros,
 std.hash.random.RandomState,
 std.thread.functions.sleep,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode.INVALID_ARGUMENT,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode.UNSUPPORTED_KEY_FORMAT] -/
#guard_msgs (whitespace := lax) in
#print axioms load_attest_key_blob_and_cert_spec

end LoadAttestKeyBlobAndCert

end keystore2.attestation_key_utils

namespace Keystore2Verify.AttestationKeyUtils

section LoadAttestKeyBlobAndCert
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.Permission
open android_system_keystore2.aidl.android.system.keystore2
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open attestation_key_utils.load_attest_key_blob_and_cert.closure.Insts
  renaming CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError → loadCheck
open database.KeystoreDB renaming load_key_entry → loadKeyEntry

recall load_attest_key_blob_and_cert_closure_decision (root : anyhow.Error → ErrRoot)
    (uid : utils.AppUid) (ctx : core.ffi.c_str.CStr)
    (ready : PermissionInputsReady) (hperm : CheckKeyPermissionContract root uid (some ctx) ready)
    (k : KeyDescriptor.KeyDescriptor) (av : Option permission.KeyPermSet) (hr : ready .Use k av) :
    loadCheck.call () (k, av) = permission.check_key_permission uid ctx permission.KeyPerm.Use k av

/-- info: 'Keystore2Verify.AttestationKeyUtils.load_attest_key_blob_and_cert_closure_decision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_selinux.check_permission,
 keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context,
 utils.check_key_permission,
 alloc.fmt.format,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.ffi.c_str.CString,
 core.ffi.c_str.CStr,
 core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt,
 keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms load_attest_key_blob_and_cert_closure_decision

end LoadAttestKeyBlobAndCert

end Keystore2Verify.AttestationKeyUtils
