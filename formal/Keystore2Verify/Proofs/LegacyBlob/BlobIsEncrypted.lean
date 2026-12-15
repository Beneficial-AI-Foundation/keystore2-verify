import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Spec theorems for `keystore2::legacy_blob::Blob::is_encrypted`

`is_encrypted` never fails. It returns whether the flag `SUPER_ENCRYPTED` (bit 2) or the flag
`ENCRYPTED` (bit 0) of the blob is set.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::Blob}::is_encrypted`**

exact: `is_encrypted` never fails. It returns whether bit 2 (`SUPER_ENCRYPTED`, value 4) or bit
0 (`ENCRYPTED`, value 1) of the flags is set. -/
@[step]
theorem is_encrypted_spec (self : legacy_blob.Blob) :
    is_encrypted self ⦃ (result : Bool) =>
      result = (flagSet self 2 || flagSet self 0) ⦄ := by
  sorry

end keystore2.legacy_blob.Blob
