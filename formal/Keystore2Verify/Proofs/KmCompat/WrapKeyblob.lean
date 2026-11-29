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
sizes the buffer, is 32, and that the buffer size and the result fit in `usize`; and the
outcome of `hmac_sha256`.
Intent: the doc comment and body of `wrap_keyblob` (km_compat.rs:88-99) with `HMAC_SHA256_LEN` = 32
(keystore2/src/crypto/lib.rs:43): the buffer holds the prefix, the blob and a 32-byte tag. -/
theorem wrap_keyblob_ok (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (root : anyhow.Error → ErrRoot) (hctx : CryptoCtxLaw root (alloc.vec.Vec Std.U8))
    (keyblob : Slice Std.U8)
    (hn : HmacSha256LenSpec)
    (hcap : km_compat.KEYBLOB_PREFIX.length + keyblob.val.length + 32 ≤ Std.Usize.max)
    (tag : alloc.vec.Vec Std.U8)
    (hfit : km_compat.KEYBLOB_PREFIX.length + keyblob.val.length + tag.val.length
      ≤ Std.Usize.max)
    (hmac : keystore2_crypto.hmac_sha256 km_compat.KEYBLOB_HMAC_KEY keyblob = ok (.Ok tag)) :
    ∃ v, wrapKeyblob keyblob = ok (.Ok v) ∧
      v.val = km_compat.KEYBLOB_PREFIX.val ++ keyblob.val ++ tag.val := by
  sorry

/-- conditional: if `hmac_sha256` returns the crypto error `x`, then `wrap_keyblob` returns an
error whose root cause is `x`. Hypotheses: those of `wrap_keyblob_ok`, except that
`hmac_sha256` returns `Err x`. The message of the error is not stated.
Intent: the doc comment and body of `wrap_keyblob` (km_compat.rs:88-99) with `HMAC_SHA256_LEN` = 32
(keystore2/src/crypto/lib.rs:43): the buffer holds the prefix, the blob and a 32-byte tag. -/
theorem wrap_keyblob_err (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (root : anyhow.Error → ErrRoot) (hctx : CryptoCtxLaw root (alloc.vec.Vec Std.U8))
    (keyblob : Slice Std.U8)
    (hn : HmacSha256LenSpec)
    (hcap : km_compat.KEYBLOB_PREFIX.length + keyblob.val.length + 32 ≤ Std.Usize.max)
    (x : keystore2_crypto.error.Error)
    (hmac : keystore2_crypto.hmac_sha256 km_compat.KEYBLOB_HMAC_KEY keyblob = ok (.Err x)) :
    ∃ e, wrapKeyblob keyblob = ok (.Err e) ∧ root e = ErrRoot.crypto x := by
  sorry

/-- conditional: if `hmac_sha256` fails with `x`, then `wrap_keyblob` fails with `x`. Hypotheses:
the assumption that `HMAC_SHA256_LEN` is 32, that the buffer size fits in `usize`, and the
outcome of `hmac_sha256`.
Intent: the doc comment and body of `wrap_keyblob` (km_compat.rs:88-99) with `HMAC_SHA256_LEN` = 32
(keystore2/src/crypto/lib.rs:43): the buffer holds the prefix, the blob and a 32-byte tag. -/
theorem wrap_keyblob_fail_hmac (keyblob : Slice Std.U8) (x : Error)
    (hn : HmacSha256LenSpec)
    (hcap : km_compat.KEYBLOB_PREFIX.length + keyblob.val.length + 32 ≤ Std.Usize.max)
    (hmac : keystore2_crypto.hmac_sha256 km_compat.KEYBLOB_HMAC_KEY keyblob = fail x) :
    wrapKeyblob keyblob = fail x := by
  sorry

/-- conditional: if the prefix and `keyblob` together are longer than `usize` can hold, then
`wrap_keyblob` fails with an integer overflow. Hypothesis: the first length sum is too large. -/
theorem wrap_keyblob_fail_len_add (keyblob : Slice Std.U8)
    (hover : Std.Usize.max < km_compat.KEYBLOB_PREFIX.length + keyblob.val.length) :
    wrapKeyblob keyblob = fail .integerOverflow := by
  sorry

/-- conditional: if the prefix and `keyblob` fit, and adding the assumption that `HMAC_SHA256_LEN`
is 32 overflows `usize`, then `wrap_keyblob` fails with an integer overflow. Hypotheses: the
first sum fits, the assumption that `HMAC_SHA256_LEN` is 32, and that the second sum is too
large.
Intent: the doc comment and body of `wrap_keyblob` (km_compat.rs:88-99) with `HMAC_SHA256_LEN` = 32
(keystore2/src/crypto/lib.rs:43): the buffer holds the prefix, the blob and a 32-byte tag. -/
theorem wrap_keyblob_fail_cap_add (keyblob : Slice Std.U8)
    (hfit : km_compat.KEYBLOB_PREFIX.length + keyblob.val.length ≤ Std.Usize.max)
    (hn : HmacSha256LenSpec)
    (hover : Std.Usize.max < km_compat.KEYBLOB_PREFIX.length + keyblob.val.length + 32) :
    wrapKeyblob keyblob = fail .integerOverflow := by
  sorry

/-- conditional: if `hmac_sha256` returns a tag `tag` such that the prefix, `keyblob` and `tag`
together are longer than `usize` can hold, then the last append fails and `wrap_keyblob` fails
with a panic. In Rust this is a capacity overflow; the model bound is `Usize.max`. Hypotheses:
those of `wrap_keyblob_ok`, except that the result does not fit.
Intent: the doc comment and body of `wrap_keyblob` (km_compat.rs:88-99) with `HMAC_SHA256_LEN` = 32
(keystore2/src/crypto/lib.rs:43): the buffer holds the prefix, the blob and a 32-byte tag. -/
theorem wrap_keyblob_fail_append (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (root : anyhow.Error → ErrRoot) (hctx : CryptoCtxLaw root (alloc.vec.Vec Std.U8))
    (keyblob : Slice Std.U8)
    (hn : HmacSha256LenSpec)
    (hcap : km_compat.KEYBLOB_PREFIX.length + keyblob.val.length + 32 ≤ Std.Usize.max)
    (tag : alloc.vec.Vec Std.U8)
    (hover : Std.Usize.max <
      km_compat.KEYBLOB_PREFIX.length + keyblob.val.length + tag.val.length)
    (hmac : keystore2_crypto.hmac_sha256 km_compat.KEYBLOB_HMAC_KEY keyblob = ok (.Ok tag)) :
    wrapKeyblob keyblob = fail .panic := by
  sorry

end Keystore2Verify.KmCompat
