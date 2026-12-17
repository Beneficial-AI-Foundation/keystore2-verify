/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.AttestationKeyUtils
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.AttestationKeyUtils.LoadAttestKeyBlobAndCert

/-!
# Spec theorems for `keystore2::attestation_key_utils::get_user_generated_attestation_key`

`get_user_generated_attestation_key` loads the attestation key that the caller named with
`load_attest_key_blob_and_cert`, then extracts the DER subject of its certificate and returns
`AttestationKeyInfo::UserGenerated` with the key id guard, the key blob, the blob metadata and the
issuer subject. One spec theorem gives the outcome of the function.

Source: "keystore2/src/attestation_key_utils.rs"
-/

namespace keystore2.attestation_key_utils
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.SpecStyle
open Keystore2Verify.AttestationKeyUtils (Loaded ParseSubjectSpec)
open android_system_keystore2.aidl.android.system.keystore2

/-- On an error `x` that `ctx` keeps, `ctx (.Err x) c` is a triple that also gives the equation. -/
private theorem ctx_err_spec {T C : Type}
    {ctx : core.result.Result T anyhow.Error → C → Result (core.result.Result T anyhow.Error)}
    {root : anyhow.Error → ErrRoot} {x : anyhow.Error} (h : CtxKeeps ctx root (.Err x)) (c : C) :
    ctx (.Err x) c
      ⦃ r1 => ctx (.Err x) c = ok r1 ∧ ∃ e, r1 = .Err e ∧ root e = root x ⦄ :=
  (h c).elim fun e he => spec_of_ok he.1 ⟨he.1, e, rfl, he.2⟩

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
Hypotheses: `format` and `from_str_nonconst` do not fail; the load returns (it does not panic),
and the `context` call after it keeps its result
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
  unfold get_user_generated_attestation_key
  step with Keystore2Verify.StepAdapters.spec_with_eq hload as ⟨r, db1, hload_eq, hkeep⟩
  cases r with
  | Err x =>
    have := ctx_err_spec hkeep
    step; step
    step as ⟨s1, hs1⟩
    subst hs1
    step as ⟨r1, hce, e, hr1, hroot⟩
    subst hr1
    step as ⟨cf, hcf⟩
    subst hcf
    have hfrom : (core.convert.FromSame anyhow.Error).from e = ok e := rfl
    step*
    subst r4_post
    exact Or.inl ⟨x, hload_eq, ⟨_, hce⟩, hroot⟩
  | Ok val =>
    obtain ⟨key_id_guard, blob, cert, blob_metadata⟩ := val
    have := fun c => spec_eq_iff_ok.mpr (hkeep c)
    step; step
    step as ⟨s1, hs1⟩
    subst hs1
    step as ⟨r1, hr1⟩
    subst hr1
    step as ⟨cf, hcf⟩
    subst hcf
    obtain ⟨hcrypto, hsubj⟩ := hparse key_id_guard blob cert blob_metadata db1 hload_eq
    cases hcert : subject cert.val with
    | some subj =>
      obtain ⟨v, hv, hvv⟩ := (hsubj (alloc.vec.Vec.deref cert)).1 subj
        (by simpa [alloc.vec.Vec.deref] using hcert)
      have := fun c => spec_eq_iff_ok.mpr (hcrypto.1 v c)
      step with spec_eq_iff_ok.mpr hv as ⟨r2, hr2⟩
      subst hr2
      step; step
      step as ⟨s4, hs4⟩
      subst hs4
      step as ⟨r3, hr3⟩
      subst hr3
      step as ⟨cf1, hcf1⟩
      subst hcf1
      exact spec_of_ok rfl ⟨key_id_guard, blob, cert, blob_metadata, v, hload_eq,
        by rw [hcert, hvv], rfl⟩
    | none =>
      have hfail := (hsubj (alloc.vec.Vec.deref cert)).2
        (by simpa [alloc.vec.Vec.deref] using hcert)
      have := fun c => (hcrypto.2 keystore2_crypto.error.Error.ExtractSubjectFailed c).elim
        fun e he => spec_of_ok (p := fun r3 => ∃ e, r3 = .Err e ∧
          root e = ErrRoot.crypto keystore2_crypto.error.Error.ExtractSubjectFailed)
          he.1 ⟨e, rfl, he.2⟩
      step with spec_eq_iff_ok.mpr hfail as ⟨r2, hr2⟩
      subst hr2
      step; step
      step as ⟨s4, hs4⟩
      subst hs4
      step as ⟨r3, e, hr3, hroot⟩
      subst hr3
      step as ⟨cf1, hcf1⟩
      subst hcf1
      have hfrom : (core.convert.FromSame anyhow.Error).from e = ok e := rfl
      step*
end keystore2.attestation_key_utils
