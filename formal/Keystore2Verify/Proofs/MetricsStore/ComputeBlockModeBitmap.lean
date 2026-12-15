import Keystore2Verify.Specs.Defs.MetricsStore

/-!
# Spec theorem for `keystore2::metrics_store::compute_block_mode_bitmap`

`compute_block_mode_bitmap` adds the bit of one block mode (ECB, CBC, CTR or GCM) to a
bitmap of block modes. The translation returns the new bitmap. A block mode that the
function does not know leaves the bitmap as it is.

Source: "keystore2/src/metrics_store.rs"
-/

namespace keystore2.metrics_store
open Aeneas Aeneas.Std Result
open Keystore2Verify.MetricsStore

/-- **Spec theorem for `keystore2::metrics_store::compute_block_mode_bitmap`**

exact: `compute_block_mode_bitmap` never fails. For the block mode numbers 1 (ECB), 2 (CBC), 3
(CTR) and 32 (GCM), which set the bits 1, 2, 3 and 4, the result has the bits of
`block_mode_bitmap` and the bit `k` set (`blockModeBitPos` gives `k`). For every other block mode
number, including every number outside the AIDL enum, the bitmap is returned unchanged. The
argument `block_mode` is the `i32` newtype of the block mode; the Rust source updates
`block_mode_bitmap` in place (`&mut i32`), and the translation returns the new value. -/
@[step]
theorem compute_block_mode_bitmap_spec (block_mode_bitmap block_mode : Std.I32) :
    compute_block_mode_bitmap block_mode_bitmap block_mode ⦃ (result : Std.I32) =>
      (∀ k, blockModeBitPos block_mode.val = some k →
        result.bv = block_mode_bitmap.bv ||| (1#32 <<< k)) ∧
      (blockModeBitPos block_mode.val = none → result = block_mode_bitmap) ⦄ := by
  sorry

end keystore2.metrics_store
