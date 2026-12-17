/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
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
  unfold compute_block_mode_bitmap
  split
  · step*; have h : i1.val = 1 := by simp [i1_post, IScalar.cast, i_post]
    simp [blockModeBitPos, i2_post1, h, show (1#32#iscalar : I32).val = 1 from rfl]
  · step*; have h : i1.val = 2 := by simp [i1_post, IScalar.cast, i_post]
    simp [blockModeBitPos, i2_post1, h, show (2#32#iscalar : I32).val = 2 from rfl]
  · step*; have h : i1.val = 3 := by simp [i1_post, IScalar.cast, i_post]
    simp [blockModeBitPos, i2_post1, h, show (3#32#iscalar : I32).val = 3 from rfl]
  · step*; have h : i1.val = 4 := by simp [i1_post, IScalar.cast, i_post]
    simp [blockModeBitPos, i2_post1, h, show (32#32#iscalar : I32).val = 32 from rfl]
  · rename_i h1 h2 h3 h32
    simp only [WP.spec_ok]
    refine ⟨fun k hk => ?_, fun _ => trivial⟩
    unfold blockModeBitPos at hk
    split at hk <;> try contradiction
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h1
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h2
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h3
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h32

end keystore2.metrics_store
