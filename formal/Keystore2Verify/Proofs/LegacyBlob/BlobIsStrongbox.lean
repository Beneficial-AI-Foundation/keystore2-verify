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
  have hSTRONGBOX : legacy_blob.flags.STRONGBOX = ok 16#u8 := by
    unfold legacy_blob.flags.STRONGBOX; rfl
  unfold is_strongbox
  simp only [hSTRONGBOX, Std.lift]
  simp only [bind_ok]
  rw [Aeneas.Std.WP.spec_ok]
  simp only [flagSet]
  generalize self.flags = x
  obtain ⟨⟨v⟩⟩ := x
  revert v
  decide +kernel

end keystore2.legacy_blob.Blob
