import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::tag_type`

`tag_type` never fails. It keeps the top byte of the tag, which is its type, and clears the other
24 bits.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::tag_type`**

exact: `tag_type` never fails. It keeps the top byte of the tag and clears the other 24 bits:
the result has the bits of `tag` and `0xFF000000`. -/
@[step]
theorem tag_type_spec (tag : Tag.Tag) :
    tag_type tag ⦃ (result : TagType.TagType) =>
      result.bv = tag.bv &&& 4278190080#32 ⦄ := by
  unfold tag_type
  simp only [Std.lift, bind_ok]
  rw [Aeneas.Std.WP.spec_ok]
  simp [UScalar.hcast_bv_eq, IScalar.hcast_bv_eq, UScalar.bv_and]

end keystore2.legacy_blob.LegacyBlobLoader
