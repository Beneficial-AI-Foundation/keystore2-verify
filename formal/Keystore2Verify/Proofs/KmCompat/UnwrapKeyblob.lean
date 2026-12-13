import Keystore2Verify.Specs.Defs.KmCompat

/-!
# Spec theorem for `unwrap_keyblob`

`unwrap_keyblob` returns `Wrapped inner` when the blob starts with the prefix and its last 32
bytes are the HMAC tag of the rest, and `Raw` (the blob unchanged) in every other case.

Source: "keystore2/src/km_compat.rs"
-/

namespace keystore2.km_compat
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.KmCompat

/-- **Spec theorem for `keystore2::km_compat::unwrap_keyblob`**

conditional: a blob that does not start with the prefix is `Raw`, unchanged. In the Rust source
this path returns before `HMAC_SHA256_LEN` is read. A blob that starts with the prefix but has
fewer than 32 bytes (`HMAC_SHA256_LEN`) after it is `Raw`, unchanged. In the Rust source this path
returns before `hmac_sha256` is called. When the prefix matches and at least 32 bytes follow it, the
inner blob `inner` is the bytes after the prefix without the last 32 (`unwrapInner`), and the wanted
tag is those last 32 bytes (`unwrapTag`). If `hmac_sha256` over `inner` returns a tag equal to the
wanted tag, the blob is wrapped and `unwrap_keyblob` returns the inner blob (a part of the input);
if the tag differs from the wanted tag, the result is `Raw`, unchanged; if `hmac_sha256` returns an
error, the result is `Raw`, unchanged, and the Rust source emits an error log only when the level
`Error` passes both the static maximum level (`STATIC_MAX_LEVEL`) and the runtime maximum level
that `log::max_level` returns.
Hypotheses: the assumption `CoreSliceStartsWithSpec`. Only when the prefix matches: the assumption
that `HMAC_SHA256_LEN` is 32. Only when, in addition, at least 32 bytes follow the prefix:
`hmac_sha256` on `inner` returns (it does not panic). Only when, in addition, it returns a tag: the
assumption `Shared0SliceEqSpec`; only when it returns an error: the assumption
`LogLevelPartialCmpSpec` for the level comparisons. Only when, in addition, `Error` passes
`STATIC_MAX_LEVEL`: the assumption `LogMaxLevelSpec` for the read of the runtime level. Only when,
in addition, `Error` passes the level `lf` that this read returns: the assumptions `LogLocSpec` and
`LogPrivateApiLogSpec` for the logging call.
Intent: the doc comment and body of `unwrap_keyblob` (km_compat.rs:101-125) with
`HMAC_SHA256_LEN` = 32 (keystore2/src/crypto/lib.rs:43): the last 32 bytes after the prefix are
the tag. -/
@[step]
theorem unwrap_keyblob_spec (keyblob : Slice Std.U8)
    (hstart : CoreSliceStartsWithSpec)
    (hn : KEYBLOB_PREFIX.val <+: keyblob.val → HmacSha256LenSpec)
    (hmac : KEYBLOB_PREFIX.val <+: keyblob.val → 32 ≤ (unwrapRest keyblob).length →
      ∀ inner : Slice Std.U8, inner.val = unwrapInner keyblob 32 →
        keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY inner ⦃ fun _ => True ⦄)
    (heq : KEYBLOB_PREFIX.val <+: keyblob.val → 32 ≤ (unwrapRest keyblob).length →
      ∀ (inner : Slice Std.U8) (tag : alloc.vec.Vec Std.U8),
        inner.val = unwrapInner keyblob 32 →
        keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY inner = ok (.Ok tag) →
        Shared0SliceEqSpec)
    (hlog : KEYBLOB_PREFIX.val <+: keyblob.val → 32 ≤ (unwrapRest keyblob).length →
      ∀ (inner : Slice Std.U8) (x : keystore2_crypto.error.Error),
        inner.val = unwrapInner keyblob 32 →
        keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY inner = ok (.Err x) →
        LogLevelPartialCmpSpec ∧
        (core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
            log.Level.Error log.STATIC_MAX_LEVEL = ok true →
          LogMaxLevelSpec ∧
          ∀ lf, log.max_level = ok lf →
            core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
              log.Level.Error lf = ok true →
            LogLocSpec ∧ LogPrivateApiLogSpec)) :
    unwrap_keyblob keyblob ⦃ (result : KeyBlob) =>
      (¬ KEYBLOB_PREFIX.val <+: keyblob.val → result = .Raw keyblob) ∧
      (KEYBLOB_PREFIX.val <+: keyblob.val → (unwrapRest keyblob).length < 32 →
        result = .Raw keyblob) ∧
      (KEYBLOB_PREFIX.val <+: keyblob.val → 32 ≤ (unwrapRest keyblob).length →
        ∀ inner : Slice Std.U8, inner.val = unwrapInner keyblob 32 →
          (∀ tag, keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY inner = ok (.Ok tag) →
            (unwrapTag keyblob 32 = tag.val → result = .Wrapped inner) ∧
            (unwrapTag keyblob 32 ≠ tag.val → result = .Raw keyblob)) ∧
          (∀ x, keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY inner = ok (.Err x) →
            result = .Raw keyblob)) ⦄ := by
  sorry

end keystore2.km_compat
