import Keystore2Verify.Specs.Defs.AttestationKeyUtils
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorems for `keystore2::attestation_key_utils::get_user_generated_attestation_key`

`get_user_generated_attestation_key` loads the attestation key that the caller named with
`load_attest_key_blob_and_cert`, then extracts the DER subject of its certificate and returns
`AttestationKeyInfo::UserGenerated` with the key id guard, the key blob, the blob metadata and the
issuer subject. One spec theorem gives the outcome of the function; a panic of the load is a
separate statement.

Source: "keystore2/src/attestation_key_utils.rs"
-/

namespace keystore2.attestation_key_utils
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.SpecStyle
open Keystore2Verify.AttestationKeyUtils (Loaded ParseSubjectSpec)
open android_system_keystore2.aidl.android.system.keystore2

/-- **Spec theorem for `keystore2::attestation_key_utils::get_user_generated_attestation_key`**

dropped effect: key-id lock release: when the certificate cannot be parsed, the guard of the
loaded key drops, and in Rust its destructor releases the lock on the key id
(database.rs:629-636); the translation runs no destructor (idealisation I1). The destructor locks
the mutex of the key id lock and panics when that lock is poisoned: the statement describes the run
in which the drop returns (the observation `dropsGuard key_id_guard`), and the run in which it
panics is not stated.
conditional: `get_user_generated_attestation_key` calls `load_attest_key_blob_and_cert` and adds a
context to its result. If the load returns an error `x`, the result is an error `e` that is `x`
with a context added (`WithStringContext`) and has the root cause of `x`; in the Rust source this
path returns before the certificate is parsed. If the load returns the guard `key_id_guard`, the
key blob `blob`, the certificate `cert` and the blob metadata `blob_metadata`, and BoringSSL does
not accept `cert` as a certificate (`subject` gives `none`), the result is an error whose root
cause is the crypto error `ExtractSubjectFailed`. If BoringSSL accepts `cert` as a certificate
whose DER subject is `s` (`subject` gives `some s`), the result is
`Ok (UserGenerated key_id_guard blob blob_metadata issuer_subject)` with the issuer subject holding
exactly the bytes `s`; the blob and the certificate are moved, not changed. On every path the
database is the one that the load returned. The context messages are not stated (message text not
specified, idealisation I6).
Hypotheses: `format` and `from_str_nonconst` do not fail; the load returns (it does not panic, see
`get_user_generated_attestation_key_load_fail`), and the `context` call after it keeps its result
(`StringCtxKeeps root`: an `Ok` stays the same, an `Err x` gets the root cause of `x`). Only when
the load returns `Ok`: `CryptoCtxSpec` describes context on a crypto error, and the assumption
about `parse_subject_from_certificate` (`ParseSubjectSpec subject`). Only when, in addition,
`subject` gives `none` for the certificate: `dropsGuard key_id_guard`, the drop of the guard that
the load returned returns.
Walked errors: `StringCtxKeeps root` follows from `AnyWalkedCtxSpec` on an `Ok`, and on an error
whose cause chain is stable and terminates.
Intent: attestation_key_utils.rs:87-92 propagates the load error before parsing the certificate.
Intent: the body attestation_key_utils.rs:91-92 and the doc comment of
`parse_subject_from_certificate` (crypto/lib.rs:458): a certificate that cannot be parsed fails
the attestation key load with `ExtractSubjectFailed`.
Intent: the body attestation_key_utils.rs:81-96 and the doc comment of
`parse_subject_from_certificate` (crypto/lib.rs:458, "extract the DER-encoded subject"); the caller
passes these bytes to KeyMint as `issuerSubjectName` (security_level.rs:732-750). -/
@[step]
theorem get_user_generated_attestation_key_spec (root : anyhow.Error → ErrRoot)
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
            root e = ErrRoot.crypto keystore2_crypto.error.Error.ExtractSubjectFailed) ⦄ := by
  let _ := hdrop
  obtain ⟨⟨r, db1⟩, hload_eq, hkeep⟩ := spec_iff_ok.mp hload
  choose fstr hfstr using hstr
  choose ffmt hffmt using hfmt
  cases r with
  | Err x =>
    choose fe hfe hroot using hkeep
    apply spec_of_ok
    · unfold get_user_generated_attestation_key
      simp [hload_eq, hfstr, hffmt, core.hint.must_use, hfe,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      rfl
    · exact Or.inl ⟨x, hload_eq, ⟨_, hfe _⟩, hroot _⟩
  | Ok val =>
    obtain ⟨key_id_guard, blob, cert, blob_metadata⟩ := val
    have hctx_ok : ∀ s, stringCtx (.Ok (key_id_guard, blob, cert, blob_metadata)) s =
        ok (.Ok (key_id_guard, blob, cert, blob_metadata)) := hkeep
    obtain ⟨hcrypto, hsubj⟩ := hparse key_id_guard blob cert blob_metadata db1 hload_eq
    cases hcert : subject cert.val with
    | some subj =>
      obtain ⟨v, hv, hvv⟩ := (hsubj (alloc.vec.Vec.deref cert)).1 subj (by simpa [alloc.vec.Vec.deref] using hcert)
      have hcr_ok := hcrypto.1 v
      apply spec_of_ok
      · unfold get_user_generated_attestation_key
        simp [hload_eq, hfstr, hffmt, core.hint.must_use, hctx_ok,
          core.result.Result.Insts.CoreOpsTry.branch, hv, hcr_ok]
        rfl
      · exact ⟨key_id_guard, blob, cert, blob_metadata, v, hload_eq, by rw [hcert, hvv], rfl⟩
    | none =>
      have hfail := (hsubj (alloc.vec.Vec.deref cert)).2 (by simpa [alloc.vec.Vec.deref] using hcert)
      choose fe hfe hroot using hcrypto.2 keystore2_crypto.error.Error.ExtractSubjectFailed
      apply spec_of_ok
      · unfold get_user_generated_attestation_key
        simp [hload_eq, hfstr, hffmt, core.hint.must_use, hctx_ok,
          core.result.Result.Insts.CoreOpsTry.branch, hfail, hfe,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        rfl
      · exact Or.inr ⟨key_id_guard, blob, cert, blob_metadata, hload_eq, hcert, hroot _⟩

end keystore2.attestation_key_utils

namespace Keystore2Verify.AttestationKeyUtils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open android_system_keystore2.aidl.android.system.keystore2
open attestation_key_utils renaming load_attest_key_blob_and_cert → loadAttest

/-- conditional: if `load_attest_key_blob_and_cert` fails with `er` (a panic of `load_key_entry`,
for example on a poisoned lock of the key ids), `get_user_generated_attestation_key` fails with
`er`: the certificate is not parsed. Hypothesis: the outcome of the load.
Intent: the body attestation_key_utils.rs:87-89: the load is the first step, and a panic in it is
not caught. -/
theorem get_user_generated_attestation_key_load_fail
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db : database.KeystoreDB)
    (er : Error) (hload : loadAttest key caller_uid db = fail er) :
    attestation_key_utils.get_user_generated_attestation_key key caller_uid db = fail er := by
  unfold attestation_key_utils.get_user_generated_attestation_key
  simp [hload]

end Keystore2Verify.AttestationKeyUtils
