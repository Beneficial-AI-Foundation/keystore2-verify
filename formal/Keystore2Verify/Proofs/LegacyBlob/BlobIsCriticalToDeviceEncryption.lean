import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Spec theorems for `keystore2::legacy_blob::Blob::is_critical_to_device_encryption`

`is_critical_to_device_encryption` never fails. It returns whether the flag
`CRITICAL_TO_DEVICE_ENCRYPTION` (bit 3) of the blob is set.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::Blob}::is_critical_to_device_encryption`**

exact: `is_critical_to_device_encryption` never fails. It returns whether bit 3
(`CRITICAL_TO_DEVICE_ENCRYPTION`, value 8) of the flags is set. -/
@[step]
theorem is_critical_to_device_encryption_spec (self : legacy_blob.Blob) :
    is_critical_to_device_encryption self ⦃ (result : Bool) =>
      result = flagSet self 3 ⦄ := by
  sorry

end keystore2.legacy_blob.Blob
