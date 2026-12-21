/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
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
  unfold compute_purpose_bitmap
  split
  · step*; have h : i1.val = 1 := by simp [i1_post, IScalar.cast, i_post]
    simp [purposeBitPos, i2_post1, h, show (0#32#iscalar : I32).val = 0 from rfl]
  · step*; have h : i1.val = 2 := by simp [i1_post, IScalar.cast, i_post]
    simp [purposeBitPos, i2_post1, h, show (1#32#iscalar : I32).val = 1 from rfl]
  · step*; have h : i1.val = 3 := by simp [i1_post, IScalar.cast, i_post]
    simp [purposeBitPos, i2_post1, h, show (2#32#iscalar : I32).val = 2 from rfl]
  · step*; have h : i1.val = 4 := by simp [i1_post, IScalar.cast, i_post]
    simp [purposeBitPos, i2_post1, h, show (3#32#iscalar : I32).val = 3 from rfl]
  · step*; have h : i1.val = 5 := by simp [i1_post, IScalar.cast, i_post]
    simp [purposeBitPos, i2_post1, h, show (5#32#iscalar : I32).val = 5 from rfl]
  · step*; have h : i1.val = 6 := by simp [i1_post, IScalar.cast, i_post]
    simp [purposeBitPos, i2_post1, h, show (6#32#iscalar : I32).val = 6 from rfl]
  · step*; have h : i1.val = 7 := by simp [i1_post, IScalar.cast, i_post]
    simp [purposeBitPos, i2_post1, h, show (7#32#iscalar : I32).val = 7 from rfl]
  · rename_i h0 h1 h2 h3 h5 h6 h7
    simp only [WP.spec_ok]
    refine ⟨fun k hk => ?_, fun _ => trivial⟩
    unfold purposeBitPos at hk
    split at hk <;> try contradiction
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h0
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h1
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h2
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h3
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h5
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h6
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h7

end keystore2.metrics_store
