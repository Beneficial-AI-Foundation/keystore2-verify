import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Spec theorems for `keystore2::legacy_blob::Blob::take_value`

`take_value` never fails. It returns the payload of the blob and drops the flags.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::Blob}::take_value`**

exact: `take_value` never fails. It returns the payload of the blob and drops the flags. -/
@[step]
theorem take_value_spec (self : legacy_blob.Blob) :
    take_value self ⦃ (result : legacy_blob.BlobValue) =>
      result = self.value ⦄ := by
  unfold take_value
  rw [Aeneas.Std.WP.spec_ok]

end keystore2.legacy_blob.Blob
