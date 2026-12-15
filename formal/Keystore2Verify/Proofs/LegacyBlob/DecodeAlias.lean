import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::decode_alias`

`decode_alias` reverses `encode_alias`. It returns an error when the alias is not in the encoding
or when the decoded bytes are not valid UTF-8, and the decoded string otherwise.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::decode_alias`**

conditional: the pure decoder `decodeNat` runs on the bytes of the alias `nm`.
If it rejects them (the alias is not in the encoding of `encode_alias`), `decode_alias` returns an
error whose root cause is a `legacy_blob::Error` (class `other`); through the finer observation
`detail` it is `legacy_blob::Error::BadEncoding`.
If it accepts them with the decoded bytes `acc` and these are valid UTF-8, `decode_alias` returns
the decoded string, whose bytes are `acc`.
If it accepts them but the decoded bytes are not valid UTF-8, `decode_alias` returns an error whose
root cause is a `FromUtf8Error` (class `other`); through `detail` it is a `FromUtf8Error`.
`decode_alias` reverses `encode_alias`: on the encoding of the bytes of a text `a` (`encodeAlias`,
the bytes that the contract for `encode_alias` gives), `decodeNat` accepts the bytes with the bytes
of `a`, and `decode_alias` returns `Ok a`; the round trip is stated for an alias whose bytes,
doubled, are at most `isize::MAX` (the bound of the vector of decoded bytes, idealisation I5).
Hypotheses: the assumptions about the byte iterator of a string and the message assumptions.
Only when `decodeNat` rejects the bytes: the assumption `ResultContextAssumption` about `context`
for a `legacy_blob::Error` (`LegacyErrCtxSpec`, `LegacyErrDetailCtxSpec`). Only when it accepts
them: the assumption about `from_utf8` and the assumption `ResultContextAssumption` about `context`
for a `FromUtf8Error` (`Utf8ErrCtxSpec`, and `Utf8ErrDetailCtxSpec` when the bytes are not valid
UTF-8). The decoded bytes are pushed into a vector, which grows to at most double their number;
above `isize::MAX` bytes Rust panics with a capacity overflow, which the model does not represent
(idealisation I5).
Intent: the test `decode_encode_alias_test` of legacy_blob/tests.rs (the root cause of the error
downcasts to `Error::BadEncoding`).
Intent: the doc comment legacy_blob.rs:335-338 (the function fails on an invalid encoding, and on a
valid one whose result is not valid UTF-8) and the test `decode_encode_alias_test`
(legacy_blob/tests.rs:45: the encoded alias decodes to `Ok` of the alias).
Intent: the test `decode_encode_alias_test` of legacy_blob/tests.rs (the root cause of the error
downcasts to `FromUtf8Error`).
Intent: the test `decode_encode_alias_test` (legacy_blob/tests.rs:30-77: "Any valid UTF-8 string
should be en- and decoded without loss") and the doc comment legacy_blob.rs:335-338 ("This
function reverses the encoding described in `encode_alias`"). -/
@[step]
theorem decode_alias_spec (nm : Str) (root : anyhow.Error → ErrRoot)
    (view : StrBytesIter → List Std.U8)
    (hbytes : StrBytesSpec view) (hnext : BytesNextSpec view) (hmsg : MessageSpecs)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hctx : decodeNat none (nm.val.map (·.val)) [] = none → LegacyErrCtxSpec root String)
    (hdet : decodeNat none (nm.val.map (·.val)) [] = none →
      LegacyErrDetailCtxSpec detail String)
    (hutf : ∀ acc, decodeNat none (nm.val.map (·.val)) [] = some acc → StringFromUtf8Spec)
    (hctxu : ∀ acc, decodeNat none (nm.val.map (·.val)) [] = some acc →
      Utf8ErrCtxSpec root String)
    (hdetu : ∀ acc, decodeNat none (nm.val.map (·.val)) [] = some acc →
      (¬ ∃ s, (utf8Bytes s).map (·.val) = acc) → Utf8ErrDetailCtxSpec detail String) :
    decode_alias nm ⦃ (result : core.result.Result String anyhow.Error) =>
      match result with
      | .Ok s => ∃ acc, decodeNat none (nm.val.map (·.val)) [] = some acc ∧
          (utf8Bytes s).map (·.val) = acc ∧
          ∀ a, nm.val = encodeAlias (utf8Bytes a) → 2 * nm.val.length ≤ Std.Isize.max →
            s = a
      | .Err e => root e = ErrRoot.other ∧
          ((decodeNat none (nm.val.map (·.val)) [] = none ∧
              detail e = .legacy legacy_blob.Error.BadEncoding) ∨
            ∃ acc, decodeNat none (nm.val.map (·.val)) [] = some acc ∧
              (¬ ∃ s, (utf8Bytes s).map (·.val) = acc) ∧ ∃ u, detail e = .utf8 u) ⦄ := by
  sorry

end keystore2.legacy_blob.LegacyBlobLoader
