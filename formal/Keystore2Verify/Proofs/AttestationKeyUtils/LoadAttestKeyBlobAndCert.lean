import Keystore2Verify.Specs.Defs.AttestationKeyUtils

namespace Keystore2Verify.AttestationKeyUtils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.Permission
open android_system_keystore2.aidl.android.system.keystore2
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open attestation_key_utils.load_attest_key_blob_and_cert.closure.Insts
  renaming CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError → loadCheck
open database.KeystoreDB renaming load_key_entry → loadKeyEntry

/-- conditional: for the domain `BLOB` (3), `load_attest_key_blob_and_cert` returns an error whose
root cause is the keystore2 error `Km(INVALID_ARGUMENT)`, the code -38, and the database `db`
unchanged. In the Rust source this path returns before `load_key_entry` is called. The context
message is not stated (message text not specified, idealisation I6).
Hypotheses: the assumption about the KeyMint `ErrorCode` constants (`KmErrorCodesSpec`); `format`
and `from_str_nonconst` do not fail; the assumption about `context` for a keystore2 error
(`KsCtxAssumption`).
Intent: attestation_key_utils.rs:102-104 ("Domain::BLOB attestation keys not supported", rejected
with `Km(INVALID_ARGUMENT)`) and KeyMint ErrorCode.aidl (`INVALID_ARGUMENT = -38`). -/
theorem load_attest_key_blob_and_cert_blob (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : KsCtxAssumption root Loaded) (hec : ExternalsMore.KmErrorCodesSpec)
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db : database.KeystoreDB)
    (hd : key.domain = 3#i32) :
    ∃ e, attestation_key_utils.load_attest_key_blob_and_cert key caller_uid db =
        ok (.Err e, db) ∧ root e = ErrRoot.ks (error.Error.Km (-38)#i32) := by
  sorry

/-- conditional: for a domain other than `BLOB`, if `load_key_entry` (with the key type `Client`,
the load bits `BOTH` and the permission check `Use`) returns an error `e`, the result is an error
with the same root cause, and the database that `load_key_entry` returned. The context message is
not stated (message text not specified, idealisation I6).
Hypotheses: the outcome of `load_key_entry` (a database read that may sleep and retry);
`format` and `from_str_nonconst` do not fail. The cause chain of `e` is stable and terminates, and
String context preserves its root.
Intent: attestation_key_utils.rs:106-116 propagates the contextualized load error before reading
the blob from the entry. -/
theorem load_attest_key_blob_and_cert_load_err (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root (database.KeyIdGuard × database.KeyEntry))
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db db1 : database.KeystoreDB)
    (hd : key.domain ≠ 3#i32) (e : anyhow.Error) (hwalk : walks e)
    (hload : loadKeyEntry loadCheck db key database.KeyType.Client
      database.KeyEntryLoadBits.BOTH caller_uid () = ok (.Err e, db1)) :
    ∃ e', attestation_key_utils.load_attest_key_blob_and_cert key caller_uid db =
        ok (.Err e', db1) ∧ root e' = root e := by
  sorry

/-- conditional: for a domain other than `BLOB`, if `load_key_entry` (with the key type `Client`,
the load bits `BOTH` and the permission check `Use`) fails with `er` (a panic, for example on a
poisoned lock of the key ids), `load_attest_key_blob_and_cert` fails with `er`: nothing after the
load runs. Hypothesis: the outcome of `load_key_entry`.
Intent: the body attestation_key_utils.rs:106-114: the load is the first step of this path, and a
panic in it is not caught. -/
theorem load_attest_key_blob_and_cert_load_fail
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db : database.KeystoreDB)
    (hd : key.domain ≠ 3#i32) (er : Error)
    (hload : loadKeyEntry loadCheck db key database.KeyType.Client
      database.KeyEntryLoadBits.BOTH caller_uid () = fail er) :
    attestation_key_utils.load_attest_key_blob_and_cert key caller_uid db = fail er := by
  sorry

/-- dropped effect: key-id lock release: the guard `g` of the loaded entry drops on this path, and
in Rust its destructor releases the lock on the key id (database.rs:629-636); the translation runs
no destructor (idealisation I1). The destructor locks the mutex of the key id lock and panics when
that lock is poisoned: the premise `dropsGuard g` says that the drop returns, and the run in which
it panics is not stated.
conditional: for a domain other than `BLOB`, if `load_key_entry` returns an entry with no key
blob (`key_blob_info = none`), the result is an error whose root cause is the keystore2 error
`Rc(INVALID_ARGUMENT)`, and the database that `load_key_entry` returned. The context message is not
stated (message text not specified, idealisation I6).
Hypotheses: the outcome of `load_key_entry`; `format` and `from_str_nonconst` do not fail. String
context preserves the successful load, and `KsCtxAssumption` covers context on a keystore2 result;
`dropsGuard g`.
Intent: attestation_key_utils.rs:116-119 (an attestation key entry without a KeyMint blob is
rejected with `Rc(INVALID_ARGUMENT)`, "KM blob was missing"). -/
theorem load_attest_key_blob_and_cert_no_blob (root : anyhow.Error → ErrRoot)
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
        ok (.Err e, db1) ∧ root e = ErrRoot.ks invalidArgumentError := by
  sorry

/-- dropped effect: key-id lock release: the guard `g` of the loaded entry drops on this path, and
in Rust its destructor releases the lock on the key id (database.rs:629-636); the translation runs
no destructor (idealisation I1). The destructor locks the mutex of the key id lock and panics when
that lock is poisoned: the premise `dropsGuard g` says that the drop returns, and the run in which
it panics is not stated.
conditional: for a domain other than `BLOB`, if `load_key_entry` returns an entry with a key
blob and no certificate (`cert = none`), the result is an error whose root cause is the keystore2
error `Rc(INVALID_ARGUMENT)`, and the database that `load_key_entry` returned. The context message
is not stated (message text not specified, idealisation I6).
Hypotheses: the outcome of `load_key_entry`; `format` and `from_str_nonconst` do not fail. String
context preserves the successful load, and `KsCtxAssumption` covers context on a keystore2 result;
`dropsGuard g`.
Intent: attestation_key_utils.rs:120-123 (an attestation key entry without a certificate is
rejected with `Rc(INVALID_ARGUMENT)`, "cert was missing"). -/
theorem load_attest_key_blob_and_cert_no_cert (root : anyhow.Error → ErrRoot)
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
        ok (.Err e, db1) ∧ root e = ErrRoot.ks invalidArgumentError := by
  sorry

/-- conditional: for a domain other than `BLOB`, if `load_key_entry` returns an entry with a key
blob `(blob, bmeta)` and a certificate `cert`, the result is `Ok (g, blob, cert, bmeta)`, with the
guard `g` of the entry, and the database that `load_key_entry` returned. The entry is consumed.
Hypotheses: the outcome of `load_key_entry`; `format` and `from_str_nonconst` do not fail. String
context preserves the successful load, and `KsCtxAssumption` covers context on a keystore2 result
at each success type.
Intent: attestation_key_utils.rs:106-124 returns the guard from the load alongside the blob,
certificate and blob metadata taken from the entry. -/
theorem load_attest_key_blob_and_cert_ok (root : anyhow.Error → ErrRoot)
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
      ok (.Ok (g, blob, cert, bmeta), db1) := by
  sorry

/-- boundary(ThreadState::with_calling_sid): the statement pins the outcomes of the two Binder reads
of `utils::check_key_permission`, the caller's SELinux context (here none) and uid; the Binder
transaction they come from is ambient state that the model does not represent.
conditional: if the caller has no SELinux context, the permission check that
`load_attest_key_blob_and_cert` passes to `load_key_entry` returns an error
whose root cause is `Error::sys()` (`SYSTEM_ERROR`), whatever the descriptor and the access
vector, also one that holds `Use`. Hypotheses: the contract for `utils::check_key_permission` with
these read outcomes and completed context construction.
Intent: the closure at attestation_key_utils.rs:112 (`|k, av| check_key_permission(KeyPerm::Use, k,
&av)`) and utils.rs:155-160 (a missing caller context is `Error::sys()`, "Cannot check permission
without calling_sid"). -/
theorem load_attest_key_blob_and_cert_closure_no_sid (root : anyhow.Error → ErrRoot)
    (uid : utils.AppUid) (ready : PermissionInputsReady) (hperm : CheckKeyPermissionContract root uid none ready)
    (k : KeyDescriptor.KeyDescriptor) (av : Option permission.KeyPermSet) (hr : ready .Use k av) :
    ∃ e, loadCheck.call () (k, av) = ok (.Err e) ∧ root e = ErrRoot.ks Permission.sysError := by
  sorry

/-- boundary(ThreadState::with_calling_sid): the statement pins the outcomes of the two Binder reads
of `utils::check_key_permission`, the caller's SELinux context `ctx` and uid `uid`; the Binder
transaction they come from is ambient state that the model does not represent.
conditional: if the caller has the SELinux context `ctx` and the uid `uid`, the result of the
permission check that `load_attest_key_blob_and_cert` passes to `load_key_entry`
is the decision of the translated `permission::check_key_permission` for `uid`, `ctx`, the
permission `Use`, the descriptor and the access vector: `Ok(())` exactly when that function grants
`Use`, and its error otherwise. Hypotheses: the contract for `utils::check_key_permission` with these
read outcomes and completed context construction.
Intent: the closure at attestation_key_utils.rs:112: the caller needs the `Use` permission on the
attestation key; utils.rs:147-149, 155-165 (the namesake in `permission` decides, for the caller's
uid and context). -/
theorem load_attest_key_blob_and_cert_closure_decision (root : anyhow.Error → ErrRoot)
    (uid : utils.AppUid) (ctx : core.ffi.c_str.CStr)
    (ready : PermissionInputsReady) (hperm : CheckKeyPermissionContract root uid (some ctx) ready)
    (k : KeyDescriptor.KeyDescriptor) (av : Option permission.KeyPermSet) (hr : ready .Use k av) :
    loadCheck.call () (k, av) = permission.check_key_permission uid ctx permission.KeyPerm.Use k av := by
  sorry

/-- boundary(ThreadState::with_calling_sid): the statement pins the outcomes of the two Binder reads
of `utils::check_key_permission`, the caller's SELinux context `ctx` and uid `uid`.
conditional: if the caller has the SELinux context `ctx` and the uid `uid`, and the translated
`permission::check_key_permission` fails with `x` for them, the permission `Use`, the descriptor
and the access vector (for example a panic when the SELinux key contexts cannot be opened,
permission.rs:45-48), the permission check that `load_attest_key_blob_and_cert` passes to
`load_key_entry` fails with the same `x`. Hypotheses: the contract for `utils::check_key_permission`
with these read outcomes; the failure of the inner check.
Intent: utils.rs:155-165 (the result of the namesake in `permission` is returned as it is; a panic
in it is not caught); the closure at attestation_key_utils.rs:112. -/
theorem load_attest_key_blob_and_cert_closure_fail (root : anyhow.Error → ErrRoot)
    (uid : utils.AppUid) (ctx : core.ffi.c_str.CStr)
    (ready : PermissionInputsReady) (hperm : CheckKeyPermissionContract root uid (some ctx) ready)
    (k : KeyDescriptor.KeyDescriptor) (av : Option permission.KeyPermSet) (hr : ready .Use k av) (x : Error)
    (hx : permission.check_key_permission uid ctx permission.KeyPerm.Use k av = fail x) :
    loadCheck.call () (k, av) = fail x := by
  sorry
