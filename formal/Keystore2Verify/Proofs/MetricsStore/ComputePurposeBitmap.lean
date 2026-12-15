import Keystore2Verify.Specs.Defs.MetricsStore

/-!
# Spec theorem for `keystore2::metrics_store::compute_purpose_bitmap`

`compute_purpose_bitmap` adds the bit of one key purpose to a bitmap of key purposes. The
translation returns the new bitmap. A key purpose that the function does not know leaves
the bitmap as it is.

Source: "keystore2/src/metrics_store.rs"
-/

namespace keystore2.metrics_store
open Aeneas Aeneas.Std Result
open Keystore2Verify.MetricsStore

/-- **Spec theorem for `keystore2::metrics_store::compute_purpose_bitmap`**

exact: `compute_purpose_bitmap` never fails. For the key purpose numbers 0 (ENCRYPT), 1
(DECRYPT), 2 (SIGN), 3 (VERIFY), 5 (WRAP_KEY), 6 (AGREE_KEY) and 7 (ATTEST_KEY), which set the
bits 1, 2, 3, 4, 5, 6 and 7, the result has the bits of `purpose_bitmap` and the bit `k` set
(`purposeBitPos` gives `k`). For every other key purpose number, including every number outside
the AIDL enum, the bitmap is returned unchanged. The argument `purpose` is the `i32` newtype of the
key purpose; the Rust source updates `purpose_bitmap` in place (`&mut i32`), and the translation
returns the new value. -/
@[step]
theorem compute_purpose_bitmap_spec (purpose_bitmap purpose : Std.I32) :
    compute_purpose_bitmap purpose_bitmap purpose ⦃ (result : Std.I32) =>
      (∀ k, purposeBitPos purpose.val = some k →
        result.bv = purpose_bitmap.bv ||| (1#32 <<< k)) ∧
      (purposeBitPos purpose.val = none → result = purpose_bitmap) ⦄ := by
  sorry

end keystore2.metrics_store
