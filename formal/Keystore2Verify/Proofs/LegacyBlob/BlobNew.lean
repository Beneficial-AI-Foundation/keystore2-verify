import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Spec theorems for `keystore2::legacy_blob::Blob::new`

`new` never fails. It stores the flags and the value as they are, with no check.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::Blob}::new`**

exact: `new` never fails. It stores the flags and the value as they are, with no check. -/
@[step]
theorem new_spec (flags : Std.U8) (value : legacy_blob.BlobValue) :
    new flags value ⦃ (result : legacy_blob.Blob) =>
      result = { flags := flags, value := value } ⦄ := by
  unfold new
  rw [Aeneas.Std.WP.spec_ok]

end keystore2.legacy_blob.Blob
