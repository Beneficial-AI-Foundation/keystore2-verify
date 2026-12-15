import Keystore2Verify.Specs.Defs.KmCompat

/-!
# Spec theorem for `wrap_keyblob`

`wrap_keyblob` returns the prefix `SoftKeyMintForV1Blob`, the blob and its HMAC tag, and turns a
failure of `hmac_sha256` into an error with the root cause `HmacSha256Failed`.

Source: "keystore2/src/km_compat.rs"
-/

namespace keystore2.km_compat
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.KmCompat

/-- **Spec theorem for `keystore2::km_compat::wrap_keyblob`**

conditional: if `hmac_sha256` of the wrapper key and `keyblob` returns the tag `tag`, then
`wrap_keyblob` returns the prefix `SoftKeyMintForV1Blob`, then `keyblob`, then `tag`. If
`hmac_sha256` returns an error `x`, then `wrap_keyblob` returns an error whose root cause is the
crypto error `HmacSha256Failed` (the one error that `hmac_sha256` returns). The message of the error
is not stated (message text not specified, idealisation I6).
Hypotheses: the assumptions `AllocFmtFormatSpec` and `CoreFmtArgumentsFromStrNonconstSpec` (in
the Rust source the error message is built before the result of `hmac_sha256` is examined) and
the assumption `CryptoCtxSpec` about `context`; the assumption that `HMAC_SHA256_LEN`, which
sizes the buffer, is 32; the assumption about `hmac_sha256`, which gives a tag of 32 bytes; that
the buffer of `20 + keyblob.len() + 32` bytes is at most `isize::MAX` bytes (above that,
`Vec::with_capacity` panics with a capacity overflow, which the model does not represent:
idealisation I5). Both paths call every one of these functions.
Intent: the doc comment and body of `wrap_keyblob` (km_compat.rs:88-99) with `HMAC_SHA256_LEN` = 32
(keystore2/src/crypto/lib.rs:43): the buffer holds the prefix, the blob and a 32-byte tag.
Intent: the doc comment and body of `wrap_keyblob` (km_compat.rs:88-99): a failure of the HMAC is
passed to the caller with a context; `hmac_sha256` reports a failed BoringSSL call as
`HmacSha256Failed` (keystore2/src/crypto/lib.rs:93-94). -/
@[step]
theorem wrap_keyblob_spec (root : anyhow.Error → ErrRoot) (keyblob : Slice Std.U8)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : CryptoCtxSpec root (alloc.vec.Vec Std.U8))
    (hn : HmacSha256LenSpec) (hh : HmacSha256Spec)
    (hcap : KEYBLOB_PREFIX.length + keyblob.val.length + 32 ≤ Std.Isize.max) :
    wrap_keyblob keyblob ⦃ (result : core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) =>
      match result with
      | .Ok v => ∃ tag, keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY keyblob = ok (.Ok tag) ∧
          v.val = KEYBLOB_PREFIX.val ++ keyblob.val ++ tag.val
      | .Err e => ∃ x, keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY keyblob = ok (.Err x) ∧
          root e = ErrRoot.crypto keystore2_crypto.error.Error.HmacSha256Failed ⦄ := by
  sorry

end keystore2.km_compat
