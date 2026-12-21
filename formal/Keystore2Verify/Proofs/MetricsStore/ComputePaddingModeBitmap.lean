/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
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
  unfold compute_padding_mode_bitmap
  split
  · step*; have h : i1.val = 0 := by simp [i1_post, IScalar.cast, i_post]
    simp [paddingBitPos, i2_post1, h, show (1#32#iscalar : I32).val = 1 from rfl]
  · step*; have h : i1.val = 1 := by simp [i1_post, IScalar.cast, i_post]
    simp [paddingBitPos, i2_post1, h, show (2#32#iscalar : I32).val = 2 from rfl]
  · step*; have h : i1.val = 2 := by simp [i1_post, IScalar.cast, i_post]
    simp [paddingBitPos, i2_post1, h, show (3#32#iscalar : I32).val = 3 from rfl]
  · step*; have h : i1.val = 3 := by simp [i1_post, IScalar.cast, i_post]
    simp [paddingBitPos, i2_post1, h, show (4#32#iscalar : I32).val = 4 from rfl]
  · step*; have h : i1.val = 4 := by simp [i1_post, IScalar.cast, i_post]
    simp [paddingBitPos, i2_post1, h, show (5#32#iscalar : I32).val = 5 from rfl]
  · step*; have h : i1.val = 5 := by simp [i1_post, IScalar.cast, i_post]
    simp [paddingBitPos, i2_post1, h, show (64#32#iscalar : I32).val = 64 from rfl]
  · rename_i h1 h2 h3 h4 h5 h64
    simp only [WP.spec_ok]
    refine ⟨fun k hk => ?_, fun _ => trivial⟩
    unfold paddingBitPos at hk
    split at hk <;> try contradiction
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h1
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h2
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h3
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h4
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h5
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h64

end keystore2.metrics_store
