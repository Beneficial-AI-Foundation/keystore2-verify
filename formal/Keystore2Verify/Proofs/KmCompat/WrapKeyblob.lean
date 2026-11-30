import Keystore2Verify.Specs.Defs.KmCompat

namespace Keystore2Verify.KmCompat
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open keystore2.core.slice.Slice renaming starts_with → sliceStartsWith
open keystore2.Shared0Slice.Insts.CoreCmpPartialEqVec renaming eq → sliceVecEq
open km_compat renaming wrap_keyblob → wrapKeyblob, unwrap_keyblob → unwrapKeyblob

/-- conditional: if `hmac_sha256` of the wrapper key and `keyblob` returns the tag `tag`, then
`wrap_keyblob` returns the prefix `SoftKeyMintForV1Blob`, then `keyblob`, then `tag`.
Hypotheses: the assumptions `AllocFmtFormatSpec` and `CoreFmtArgumentsFromStrNonconstSpec` (in
the Rust source the error message is built before the result of `hmac_sha256` is examined) and
the assumption `CryptoCtxLaw` about `context`; the assumption that `HMAC_SHA256_LEN`, which
sizes the buffer, is 32; the assumption about `hmac_sha256`, which gives a tag of 32 bytes; that
the buffer of `20 + keyblob.len() + 32` bytes is at most `isize::MAX` bytes (above that,
`Vec::with_capacity` panics with a capacity overflow, which the model does not represent:
idealisation I5); and the outcome of `hmac_sha256`.
Intent: the doc comment and body of `wrap_keyblob` (km_compat.rs:88-99) with `HMAC_SHA256_LEN` = 32
(keystore2/src/crypto/lib.rs:43): the buffer holds the prefix, the blob and a 32-byte tag. -/
theorem wrap_keyblob_ok (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (root : anyhow.Error → ErrRoot) (hctx : CryptoCtxLaw root (alloc.vec.Vec Std.U8))
    (keyblob : Slice Std.U8)
    (hn : HmacSha256LenSpec) (hh : HmacSha256Spec)
    (hcap : km_compat.KEYBLOB_PREFIX.length + keyblob.val.length + 32 ≤ Std.Isize.max)
    (tag : alloc.vec.Vec Std.U8)
    (hmac : keystore2_crypto.hmac_sha256 km_compat.KEYBLOB_HMAC_KEY keyblob = ok (.Ok tag)) :
    ∃ v, wrapKeyblob keyblob = ok (.Ok v) ∧
      v.val = km_compat.KEYBLOB_PREFIX.val ++ keyblob.val ++ tag.val := by
  sorry

/-- conditional: if `hmac_sha256` returns an error `x`, then `wrap_keyblob` returns an error whose
root cause is the crypto error `HmacSha256Failed` (the one error that `hmac_sha256` returns).
Hypotheses: those of `wrap_keyblob_ok`, except that `hmac_sha256` returns `Err x`; the buffer bound
is at most `isize::MAX` bytes, as there. The message of the error is not stated (message text not
specified, idealisation I6).
Intent: the doc comment and body of `wrap_keyblob` (km_compat.rs:88-99): a failure of the HMAC is
passed to the caller with a context; `hmac_sha256` reports a failed BoringSSL call as
`HmacSha256Failed` (keystore2/src/crypto/lib.rs:93-94). -/
theorem wrap_keyblob_err (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (root : anyhow.Error → ErrRoot) (hctx : CryptoCtxLaw root (alloc.vec.Vec Std.U8))
    (keyblob : Slice Std.U8)
    (hn : HmacSha256LenSpec) (hh : HmacSha256Spec)
    (hcap : km_compat.KEYBLOB_PREFIX.length + keyblob.val.length + 32 ≤ Std.Isize.max)
    (x : keystore2_crypto.error.Error)
    (hmac : keystore2_crypto.hmac_sha256 km_compat.KEYBLOB_HMAC_KEY keyblob = ok (.Err x)) :
    ∃ e, wrapKeyblob keyblob = ok (.Err e) ∧
      root e = ErrRoot.crypto keystore2_crypto.error.Error.HmacSha256Failed := by
  sorry

end Keystore2Verify.KmCompat
