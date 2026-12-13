import Keystore2Verify.Specs.Defs.MetricsStore

/-!
# Spec theorem for `keystore2::metrics_store::compute_padding_mode_bitmap`

`compute_padding_mode_bitmap` adds the bit of one padding mode to a bitmap of padding
modes. The translation returns the new bitmap. A padding mode that the function does not
know leaves the bitmap as it is.

Source: "keystore2/src/metrics_store.rs"
-/

namespace keystore2.metrics_store
open Aeneas Aeneas.Std Result
open Keystore2Verify.MetricsStore

/-- **Spec theorem for `keystore2::metrics_store::compute_padding_mode_bitmap`**

exact: `compute_padding_mode_bitmap` never fails. For the padding mode numbers 1 (NONE), 2
(RSA_OAEP), 3 (RSA_PSS), 4 (RSA_PKCS1_1_5_ENCRYPT), 5 (RSA_PKCS1_1_5_SIGN) and 64 (PKCS7), which
set the bits 0 to 5 in this order, the result has the bits of `padding_mode_bitmap` and the bit `k`
set (`paddingBitPos` gives `k`). For every other padding mode number, including every number
outside the AIDL enum, the bitmap is returned unchanged. The argument `padding_mode` is the `i32`
newtype of the padding mode; the Rust source updates `padding_mode_bitmap` in place (`&mut i32`),
and the translation returns the new value. -/
@[step]
theorem compute_padding_mode_bitmap_spec (padding_mode_bitmap padding_mode : Std.I32) :
    compute_padding_mode_bitmap padding_mode_bitmap padding_mode ⦃ (result : Std.I32) =>
      (∀ k, paddingBitPos padding_mode.val = some k →
        result.bv = padding_mode_bitmap.bv ||| (1#32 <<< k)) ∧
      (paddingBitPos padding_mode.val = none → result = padding_mode_bitmap) ⦄ := by
  sorry

end keystore2.metrics_store
