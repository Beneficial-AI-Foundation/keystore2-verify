import Keystore2Verify.Specs.Defs.MetricsStore

/-!
# Spec theorem for `keystore2::metrics_store::compute_digest_bitmap`

`compute_digest_bitmap` adds the bit of one digest (NONE to SHA_2_512) to a bitmap of
digests. The translation returns the new bitmap. A digest that the function does not know
leaves the bitmap as it is.

Source: "keystore2/src/metrics_store.rs"
-/

namespace keystore2.metrics_store
open Aeneas Aeneas.Std Result
open Keystore2Verify.MetricsStore

/-- **Spec theorem for `keystore2::metrics_store::compute_digest_bitmap`**

exact: `compute_digest_bitmap` never fails. For the digest numbers 0 (NONE) to 6 (SHA_2_512),
which set the bit of the same number, the result has the bits of `digest_bitmap` and the bit `k`
set (`digestBitPos` gives `k`). For every other digest number, including every number outside the
AIDL enum, the bitmap is returned unchanged. The argument `digest` is the `i32` newtype of the
digest; the Rust source updates `digest_bitmap` in place (`&mut i32`), and the translation returns
the new value. -/
@[step]
theorem compute_digest_bitmap_spec (digest_bitmap digest : Std.I32) :
    compute_digest_bitmap digest_bitmap digest ⦃ (result : Std.I32) =>
      (∀ k, digestBitPos digest.val = some k →
        result.bv = digest_bitmap.bv ||| (1#32 <<< k)) ∧
      (digestBitPos digest.val = none → result = digest_bitmap) ⦄ := by
  sorry

end keystore2.metrics_store
