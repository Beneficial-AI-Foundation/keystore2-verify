/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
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
  unfold compute_digest_bitmap
  split
  · step*; have h : i1.val = 0 := by simp [i1_post, IScalar.cast, i_post]
    simp [digestBitPos, i2_post1, h, show (0#32#iscalar : I32).val = 0 from rfl]
  · step*; have h : i1.val = 1 := by simp [i1_post, IScalar.cast, i_post]
    simp [digestBitPos, i2_post1, h, show (1#32#iscalar : I32).val = 1 from rfl]
  · step*; have h : i1.val = 2 := by simp [i1_post, IScalar.cast, i_post]
    simp [digestBitPos, i2_post1, h, show (2#32#iscalar : I32).val = 2 from rfl]
  · step*; have h : i1.val = 3 := by simp [i1_post, IScalar.cast, i_post]
    simp [digestBitPos, i2_post1, h, show (3#32#iscalar : I32).val = 3 from rfl]
  · step*; have h : i1.val = 4 := by simp [i1_post, IScalar.cast, i_post]
    simp [digestBitPos, i2_post1, h, show (4#32#iscalar : I32).val = 4 from rfl]
  · step*; have h : i1.val = 5 := by simp [i1_post, IScalar.cast, i_post]
    simp [digestBitPos, i2_post1, h, show (5#32#iscalar : I32).val = 5 from rfl]
  · step*; have h : i1.val = 6 := by simp [i1_post, IScalar.cast, i_post]
    simp [digestBitPos, i2_post1, h, show (6#32#iscalar : I32).val = 6 from rfl]
  · rename_i h0 h1 h2 h3 h4 h5 h6
    simp only [WP.spec_ok]
    refine ⟨fun k hk => ?_, fun _ => trivial⟩
    unfold digestBitPos at hk
    split at hk <;> try contradiction
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h0
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h1
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h2
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h3
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h4
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h5
    · exact absurd (IScalar.val_eq_imp _ _ ‹_›) h6

end keystore2.metrics_store
