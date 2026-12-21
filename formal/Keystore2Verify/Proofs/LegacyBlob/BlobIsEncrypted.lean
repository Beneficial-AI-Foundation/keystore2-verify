/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters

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
  unfold is_encrypted legacy_blob.flags.SUPER_ENCRYPTED legacy_blob.flags.ENCRYPTED
  step*
  have h2 := i2_post1.trans (congrArg₂ (· ||| ·) i_post1 i1_post1)
  exact (congrArg (· != 0#8) (i3_post1.trans (congrArg (self.flags.bv &&& ·) h2))).trans
    ((by decide +kernel :
      ∀ v : BitVec 8,
        (v &&& ((1#8 <<< 2) ||| (1#8 <<< 0)) != 0#8) = (v.toNat.testBit 2 || v.toNat.testBit 0))
      self.flags.bv)

end keystore2.legacy_blob.Blob
