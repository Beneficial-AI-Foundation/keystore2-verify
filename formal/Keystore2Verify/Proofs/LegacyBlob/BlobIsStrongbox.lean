import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Spec theorems for `keystore2::legacy_blob::Blob::is_strongbox`

`is_strongbox` never fails. It returns whether the flag `STRONGBOX` (bit 4) of the blob is set.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::Blob}::is_strongbox`**

exact: `is_strongbox` never fails. It returns whether bit 4 (`STRONGBOX`, value 16) of the flags
is set. -/
@[step]
theorem is_strongbox_spec (self : legacy_blob.Blob) :
    is_strongbox self ⦃ (result : Bool) =>
      result = flagSet self 4 ⦄ := by
  sorry

end keystore2.legacy_blob.Blob
