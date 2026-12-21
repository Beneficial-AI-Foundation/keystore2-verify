/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::legacy_blob::Blob::is_critical_to_device_encryption`

`is_critical_to_device_encryption` never fails. It returns whether the flag
`CRITICAL_TO_DEVICE_ENCRYPTION` (bit 3) of the blob is set.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::Blob}::is_critical_to_device_encryption`**

exact: `is_critical_to_device_encryption` never fails. It returns whether bit 3
(`CRITICAL_TO_DEVICE_ENCRYPTION`, value 8) of the flags is set. -/
@[step]
theorem is_critical_to_device_encryption_spec (self : legacy_blob.Blob) :
    is_critical_to_device_encryption self ⦃ (result : Bool) =>
      result = flagSet self 3 ⦄ := by
  unfold is_critical_to_device_encryption legacy_blob.flags.CRITICAL_TO_DEVICE_ENCRYPTION
  step*
  exact (congrArg (· != 0#8) (i1_post1.trans (congrArg (self.flags.bv &&& ·) i_post1))).trans
    ((by decide +kernel :
      ∀ v : BitVec 8, (v &&& (1#8 <<< 3) != 0#8) = v.toNat.testBit 3) self.flags.bv)

end keystore2.legacy_blob.Blob
