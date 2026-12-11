import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open legacy_blob.LegacyBlobLoader
/-- conditional: if the alias is not in the encoding of `encode_alias`, `decode_alias` returns an
error whose root cause is a `legacy_blob::Error` (class `other`). The input is not in the
encoding when the pure decoder `decodeNat` rejects its bytes. Hypotheses: the assumptions about
the byte iterator of a string, the message assumptions, and the assumption `ResultContextLaw`
about `context` for a `legacy_blob::Error`.
The root cause is also stated through the finer observation `detail`: it is
`legacy_blob::Error::BadEncoding`.
Intent: the test `decode_encode_alias_test` of legacy_blob/tests.rs (the root cause of the error
downcasts to `Error::BadEncoding`). -/
theorem decode_alias_bad_encoding (root : anyhow.Error → ErrRoot)
    (view : StrBytesIter → List Std.U8)
    (hbytes : StrBytesSpec view) (hnext : BytesNextSpec view) (hmsg : MessageSpecs)
    (hctx : LegacyErrCtxSpec root String)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdet : LegacyErrDetailCtxSpec detail String) (nm : Str)
    (hbad : decodeNat none (nm.val.map (·.val)) [] = none) :
    ∃ e, decode_alias nm = ok (.Err e) ∧ root e = ErrRoot.other ∧
      detail e = .legacy legacy_blob.Error.BadEncoding := by
  sorry

/-- conditional: if the alias is in the encoding and the decoded bytes are valid UTF-8,
`decode_alias` returns the decoded string. The string has the bytes that the decoder `decodeNat`
produces. Hypotheses: the assumptions about the byte iterator of a string, about `from_utf8`, the
message assumptions, and the assumption `ResultContextLaw` about `context` for a
`FromUtf8Error`.
Intent: the doc comment legacy_blob.rs:335-338 (the function fails on an invalid encoding, and on a
valid one whose result is not valid UTF-8) and the test `decode_encode_alias_test`
(legacy_blob/tests.rs:45: the encoded alias decodes to `Ok` of the alias). -/
theorem decode_alias_ok (root : anyhow.Error → ErrRoot)
    (view : StrBytesIter → List Std.U8)
    (hbytes : StrBytesSpec view) (hnext : BytesNextSpec view) (hutf : StringFromUtf8Spec)
    (hmsg : MessageSpecs) (hctx : Utf8ErrCtxSpec root String) (nm : Str) (acc : List Nat)
    (hdec : decodeNat none (nm.val.map (·.val)) [] = some acc)
    (hvalid : ∃ s, (utf8Bytes s).map (·.val) = acc) :
    ∃ s, decode_alias nm = ok (.Ok s) ∧ (utf8Bytes s).map (·.val) = acc := by
  sorry

/-- conditional: if the alias is in the encoding but the decoded bytes are not valid UTF-8,
`decode_alias` returns an error whose root cause is a `FromUtf8Error` (class `other`).
Hypotheses: those of `decode_alias_ok`.
The root cause is also stated through the finer observation `detail`: it is a `FromUtf8Error`.
Intent: the test `decode_encode_alias_test` of legacy_blob/tests.rs (the root cause of the error
downcasts to `FromUtf8Error`). -/
theorem decode_alias_invalid_utf8 (root : anyhow.Error → ErrRoot)
    (view : StrBytesIter → List Std.U8)
    (hbytes : StrBytesSpec view) (hnext : BytesNextSpec view) (hutf : StringFromUtf8Spec)
    (hmsg : MessageSpecs) (hctx : Utf8ErrCtxSpec root String)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (hdet : Utf8ErrDetailCtxSpec detail String)
    (nm : Str) (acc : List Nat)
    (hdec : decodeNat none (nm.val.map (·.val)) [] = some acc)
    (hvalid : ¬ ∃ s, (utf8Bytes s).map (·.val) = acc) :
    ∃ e, decode_alias nm = ok (.Err e) ∧ root e = ErrRoot.other ∧
      ∃ u, detail e = .utf8 u := by
  sorry

/-- conditional: `decode_alias` reverses `encode_alias`: on the encoding of the bytes of a text `a`
(`encodeAlias`, the bytes that the contract for `encode_alias` gives), it returns `Ok a`.
Hypotheses: those of `decode_alias_ok`, and that twice the bytes of the encoded alias are at most
`isize::MAX` bytes: the decoded bytes are pushed into a vector, which grows to at most double their
number, and above `isize::MAX` bytes Rust panics with a capacity overflow, which the model does not
represent (idealisation I5).
Intent: the test `decode_encode_alias_test` (legacy_blob/tests.rs:30-77: "Any valid UTF-8 string
should be en- and decoded without loss") and the doc comment legacy_blob.rs:335-338 ("This
function reverses the encoding described in `encode_alias`"). -/
theorem decode_alias_encoded (root : anyhow.Error → ErrRoot)
    (view : StrBytesIter → List Std.U8)
    (hbytes : StrBytesSpec view) (hnext : BytesNextSpec view) (hutf : StringFromUtf8Spec)
    (hmsg : MessageSpecs) (hctx : Utf8ErrCtxSpec root String) (a : String) (nm : Str)
    (hnm : nm.val = encodeAlias (utf8Bytes a)) (hlen : 2 * nm.val.length ≤ Std.Isize.max) :
    decode_alias nm = ok (.Ok a) := by
  sorry

end Keystore2Verify.LegacyBlob
