/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::tag_type`

`tag_type` never fails. It keeps the top byte of the tag, which is its type, and clears the other
24 bits.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::tag_type`**

exact: `tag_type` never fails. It keeps the top byte of the tag and clears the other 24 bits:
the result has the bits of `tag` and `0xFF000000`. -/
@[step]
theorem tag_type_spec (tag : Tag.Tag) :
    tag_type tag ⦃ (result : TagType.TagType) =>
      result.bv = tag.bv &&& 4278190080#32 ⦄ := by
  unfold tag_type
  step*
  simp only [UScalar.hcast_bv_eq, IScalar.hcast_bv_eq, i2_post, i1_post1, i_post]
  change (tag.bv.signExtend 32 &&& 4278190080#32).setWidth 32 = _
  simp only [BitVec.signExtend_eq_setWidth_of_le _ (Nat.le_refl 32), BitVec.setWidth_eq]

end keystore2.legacy_blob.LegacyBlobLoader
