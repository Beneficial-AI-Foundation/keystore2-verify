/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Permission
import Keystore2Verify.Specs.Defs.ExternalsMore

/-!
# Definitions for the statements about `attestation_key_utils.rs`

The `context` call on a keystore2 error with a `String` message, for any success type. The
statements about other files that add a context to a keystore2 error use it too. Nothing here is
an axiom.
-/

namespace Keystore2Verify.AttestationKeyUtils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open core.result.Result.Insts.AnyhowContext
open anyhow.context.ext.StdError
open error.Error.Insts
open alloc.string.String.Insts renaming CoreFmtDisplay → StringDisplay

/-- The `context` assumption at the call `result.context(s)` where `result` holds a keystore2
error and a value of type `T`, and the message `s` is a `String`. The root cause of the new
error is that keystore2 error: a keystore2 error has no source (error.rs:49-63), so the walk of
the cause chain ends at it. Source: `anyhow` 1.0.102, src/context.rs:46-56 (`Ok` is kept and the
message dropped; `Err` gets the message through `ext_context`).
Record `ks2-ext-core-result-result-insts-anyhowcontext-context`.
Domain: every keystore2 error and every `T`; call sites: all translated uses (not restricted). -/
abbrev KsCtxAssumption (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ResultContextAssumption (fun x => ErrRoot.ks x) root
    (context (T := T) (Blanket CoreErrorError) StringDisplay)

/-- The type of a loaded attestation key: its guard, key blob, certificate and blob metadata. -/
abbrev Loaded : Type :=
  database.KeyIdGuard × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × database.BlobMetaData

/-- The shape of an assumption about an external function, over the parser `parse` with the
signature of `keystore2_crypto::parse_subject_from_certificate` and the observation `subject` of
the bytes of a certificate: when BoringSSL accepts the bytes as a DER X.509 certificate,
`subject cert = some s` with `s` the DER encoding of its subject name; otherwise `none`. The call
never panics; it returns `Ok` of a vector with the bytes `s` for an accepted certificate, and the
error `ExtractSubjectFailed` otherwise. Idealisation: allocation never fails.
Domain: every byte slice; call sites: attestation_key_utils.rs:91 (through `ParseSubjectSpec`). -/
def ParseSubjectAssumption (subject : List Std.U8 → Option (List Std.U8))
    (parse : Slice Std.U8 →
      Result (core.result.Result (alloc.vec.Vec Std.U8) keystore2_crypto.error.Error)) : Prop :=
  ∀ cert,
    (∀ s, subject cert.val = some s → ∃ v, parse cert = ok (.Ok v) ∧ v.val = s) ∧
    (subject cert.val = none →
      parse cert = ok (.Err keystore2_crypto.error.Error.ExtractSubjectFailed))

/-- Assumption about an external function: `keystore2_crypto::parse_subject_from_certificate`
(record `ks2-ext-keystore2-crypto-parse-subject-from-certificate`). It is `ParseSubjectAssumption`
at the extracted symbol. Source: keystore2/src/crypto/lib.rs:458-504 (a 200-byte buffer, then one of
the exact size when the C helper reports a longer subject; `ExtractSubjectFailed` when it reports 0
or a negative size twice) and keystore2/src/crypto/crypto.cpp:290-320
(`extractSubjectFromCertificate`: `d2i_X509` of the bytes, `X509_get_subject_name`, then
`i2d_X509_NAME`, which writes the DER subject;
0 when a step fails). The observation `subject` names the outcome of these BoringSSL calls, which
the model does not represent (one call per statement, idealisation I3).
Domain: every byte slice; call sites: attestation_key_utils.rs:91. -/
def ParseSubjectSpec (subject : List Std.U8 → Option (List Std.U8)) : Prop :=
  ParseSubjectAssumption subject keystore2_crypto.parse_subject_from_certificate

/-- The wrapper has entered the Binder callback, read the UID and evaluated the SID check,
including its context message for these arguments (utils.rs:155-160). -/
abbrev PermissionInputsReady :=
  permission.KeyPerm → Permission.KeyDesc → Option permission.KeyPermSet → Prop

/-- Unproved assumption about keystore2 code: `utils::check_key_permission` (utils.rs:150-166),
the parameterised shape of the contract. The SID and UID observations refer to one invocation
(idealisation I3). Once Binder supplies the calling SID and `AppUid::calling()` supplies the
UID, the callback evaluates the SID context and invokes the inner check for a present SID.
The missing SID constructs a SYSTEM_ERROR with context. The observation includes completion of
message formatting at utils.rs:159-160. A present SID discards the message. A missing SID
attaches it to the error. This phase starts after the Binder reads and context call complete.
Intent: utils.rs:147-165 and permission.rs:321-339.
Domain: completed Binder reads and context construction;
call sites: attestation_key_utils.rs:112. -/
def CheckKeyPermissionAssumption (root : anyhow.Error → ErrRoot) (uid : utils.AppUid)
    (sid : Option core.ffi.c_str.CStr) (ready : PermissionInputsReady)
    (check : permission.KeyPerm → Permission.KeyDesc → Option permission.KeyPermSet →
      Result (core.result.Result Unit anyhow.Error)) : Prop :=
  ∀ perm key av, ready perm key av →
    match sid with
    | none => ∃ e, check perm key av = ok (.Err e) ∧ root e = .ks Permission.sysError
    | some ctx => check perm key av = permission.check_key_permission uid ctx perm key av

/-- Unproved assumption about keystore2 code: `utils::check_key_permission` (record
`ks2-ext-utils-check-key-permission`), at the translated wrapper. The call is opaque because
it uses an item excluded from the extraction. The SID and UID belong to this invocation
(idealisation I3).
Intent: utils.rs:147-165 and permission.rs:321-339.
Domain: completed Binder reads and context construction;
call sites: attestation_key_utils.rs:112. -/
def CheckKeyPermissionContract (root : anyhow.Error → ErrRoot) (uid : utils.AppUid)
    (sid : Option core.ffi.c_str.CStr) (ready : PermissionInputsReady) : Prop :=
  CheckKeyPermissionAssumption root uid sid ready utils.check_key_permission

open attestation_key_utils.load_attest_key_blob_and_cert.closure.Insts renaming
  CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError → loadCheck in
/-- The `load_key_entry` call of `load_attest_key_blob_and_cert` (attestation_key_utils.rs:108). -/
noncomputable def loadAttestationEntry (db : database.KeystoreDB)
    (key : android_system_keystore2.aidl.android.system.keystore2.KeyDescriptor.KeyDescriptor)
    (caller_uid : utils.AppUid) :
    Result (core.result.Result (database.KeyIdGuard × database.KeyEntry) anyhow.Error ×
      database.KeystoreDB) :=
  database.KeystoreDB.load_key_entry loadCheck db key database.KeyType.Client
    database.KeyEntryLoadBits.BOTH caller_uid ()

/-- After the load gives `key_id_guard` and `key_entry`: the contexts and the guard drop return. -/
def AttestationEntryUseContract (root : anyhow.Error → ErrRoot)
    (dropsGuard : database.KeyIdGuard → Prop) (key_id_guard : database.KeyIdGuard)
    (key_entry : database.KeyEntry) : Prop :=
  KsCtxAssumption root (alloc.vec.Vec Std.U8 × database.BlobMetaData) ∧
  (∀ kb, key_entry.key_blob_info = some kb → KsCtxAssumption root (alloc.vec.Vec Std.U8)) ∧
  (key_entry.key_blob_info = none ∨ key_entry.cert = none → dropsGuard key_id_guard)

end Keystore2Verify.AttestationKeyUtils
