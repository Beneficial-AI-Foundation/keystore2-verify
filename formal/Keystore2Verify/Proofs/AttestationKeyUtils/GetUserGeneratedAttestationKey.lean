import Keystore2Verify.Specs.Defs.AttestationKeyUtils

namespace Keystore2Verify.AttestationKeyUtils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open android_system_keystore2.aidl.android.system.keystore2
open attestation_key_utils renaming load_attest_key_blob_and_cert → loadAttest

/-- conditional: if `load_attest_key_blob_and_cert` returns an error `e`, then
`get_user_generated_attestation_key` returns an error with the same root cause, and the database
that the load returned. In the Rust source this path returns before the certificate is parsed.
The context messages that the error carries are not stated (message text not specified,
idealisation I6). Hypotheses: the outcome of the load; `format` and `from_str_nonconst` do not
fail. The cause chain of `e` is stable and terminates, and String context preserves its root.
Intent: attestation_key_utils.rs:87-92 propagates the load error before parsing the certificate. -/
theorem get_user_generated_attestation_key_load_err (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : ExternalsMore.AnyWalkedCtxSpec walks root (database.KeyIdGuard × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 ×
      database.BlobMetaData))
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db db1 : database.KeystoreDB)
    (e : anyhow.Error) (hwalk : walks e) (hload : loadAttest key caller_uid db = ok (.Err e, db1)) :
    ∃ e', attestation_key_utils.get_user_generated_attestation_key key caller_uid db =
        ok (.Err e', db1) ∧ root e' = root e := by
  sorry

/-- conditional: if `load_attest_key_blob_and_cert` fails with `er` (a panic of `load_key_entry`,
for example on a poisoned lock of the key ids), `get_user_generated_attestation_key` fails with
`er`: the certificate is not parsed. Hypothesis: the outcome of the load.
Intent: the body attestation_key_utils.rs:87-89: the load is the first step, and a panic in it is
not caught. -/
theorem get_user_generated_attestation_key_load_fail
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db : database.KeystoreDB)
    (er : Error) (hload : loadAttest key caller_uid db = fail er) :
    attestation_key_utils.get_user_generated_attestation_key key caller_uid db = fail er := by
  sorry

/-- dropped effect: key-id lock release: the guard `g` of the loaded key drops on this path, and
in Rust its destructor releases the lock on the key id (database.rs:629-636); the translation runs
no destructor (idealisation I1). The destructor locks the mutex of the key id lock and panics when
that lock is poisoned: the premise `dropsGuard g` says that the drop returns, and the run in which
it panics is not stated.
conditional: if the load returns the guard `g`, the key blob `blob`, the certificate `cert` and the
blob metadata `bmeta`, and BoringSSL does not accept `cert` as a certificate (`subject` gives
`none`), then `get_user_generated_attestation_key` returns an error whose root cause is the crypto
error `ExtractSubjectFailed`, and the database that the load returned. The context messages are not
stated (message text not specified, idealisation I6).
Hypotheses: the outcome of the load; the assumption about `parse_subject_from_certificate`
(`ParseSubjectSpec subject`) and `subject` of the bytes of `cert` is `none`; `format` and
`from_str_nonconst` do not fail. String context preserves the successful load, and `CryptoCtxLaw`
describes context on a crypto error; `dropsGuard g`.
Intent: the body attestation_key_utils.rs:91-92 and the doc comment of
`parse_subject_from_certificate` (crypto/lib.rs:458): a certificate that cannot be parsed fails
the attestation key load with `ExtractSubjectFailed`. -/
theorem get_user_generated_attestation_key_parse_err (root : anyhow.Error → ErrRoot)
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
      root e = ErrRoot.crypto keystore2_crypto.error.Error.ExtractSubjectFailed := by
  sorry

/-- conditional: if the load returns the guard `g`, the key blob `blob`, the certificate `cert`
and the blob metadata `bmeta`, and BoringSSL accepts `cert` as a certificate whose DER subject is
`s` (`subject` gives `some s`), then `get_user_generated_attestation_key` returns
`Ok (UserGenerated g blob bmeta v)` with the issuer subject `v` holding exactly the bytes `s`, and
the database that the load returned. The blob and the certificate are moved, not changed.
Hypotheses: the outcome of the load; the assumption about `parse_subject_from_certificate`
(`ParseSubjectSpec subject`) and `subject` of the bytes of `cert` is `some s`; `format` and
`from_str_nonconst` do not fail. String context preserves the successful load, and `CryptoCtxLaw`
describes context on a crypto error.
Intent: the body attestation_key_utils.rs:81-96 and the doc comment of
`parse_subject_from_certificate` (crypto/lib.rs:458, "extract the DER-encoded subject"); the caller
passes these bytes to KeyMint as `issuerSubjectName` (security_level.rs:732-750). -/
theorem get_user_generated_attestation_key_ok (root : anyhow.Error → ErrRoot)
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
      v.val = s := by
  sorry
