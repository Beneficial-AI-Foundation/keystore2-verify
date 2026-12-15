import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Spec theorems for `keystore2::legacy_blob::Blob::is_fallback`

`is_fallback` never fails. It returns whether the flag `FALLBACK` (bit 1) of the blob is set.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::Blob}::is_fallback`**

exact: `is_fallback` never fails. It returns whether bit 1 of the flags (`FALLBACK`, value 2)
is set. -/
@[step]
theorem is_fallback_spec (self : legacy_blob.Blob) :
    is_fallback self ⦃ (result : Bool) =>
      result = flagSet self 1 ⦄ := by
  have hF : legacy_blob.flags.FALLBACK = ok 2#u8 := by
    unfold legacy_blob.flags.FALLBACK; rfl
  unfold is_fallback
  simp only [hF, Std.lift]
  simp only [bind_ok]
  rw [Aeneas.Std.WP.spec_ok]
  simp only [flagSet]
  generalize self.flags = x
  obtain ⟨⟨v⟩⟩ := x
  revert v
  decide +kernel

end keystore2.legacy_blob.Blob
