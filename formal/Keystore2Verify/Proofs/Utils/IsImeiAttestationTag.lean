/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Utils

/-!
# Spec theorem for `keystore2::utils::is_imei_attestation_tag`

`is_imei_attestation_tag` tells whether a KeyMint tag is one of the two IMEI attestation tags.

Source: "keystore2/src/utils.rs"
-/

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for `keystore2::utils::is_imei_attestation_tag`**

exact: `is_imei_attestation_tag` never fails. It returns `true` exactly for the two IMEI
attestation tags, `ATTESTATION_ID_IMEI` (`-1879047478`) and `ATTESTATION_ID_SECOND_IMEI`
(`-1879047469`), and `false` for every other `i32`. The translation has folded the two tag
constants into these numbers. -/
@[step]
theorem is_imei_attestation_tag_spec (tag : Tag.Tag) :
    is_imei_attestation_tag tag ⦃ (result : Bool) =>
      result = decide (tag.val = -1879047478 ∨ tag.val = -1879047469) ⦄ := by
  have h₁ : (2415919818#32#iscalar : Std.I32).val = -1879047478 := by decide
  have h₂ : (2415919827#32#iscalar : Std.I32).val = -1879047469 := by decide
  unfold is_imei_attestation_tag
  split
  · step*
  · step*
  · step*

end keystore2.utils
