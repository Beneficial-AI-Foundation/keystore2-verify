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
  ResultContextLaw (fun x => ErrRoot.ks x) root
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

end Keystore2Verify.AttestationKeyUtils
