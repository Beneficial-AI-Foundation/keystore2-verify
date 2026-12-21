/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters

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
  unfold is_strongbox legacy_blob.flags.STRONGBOX
  step*
  exact (congrArg (· != 0#8) (i1_post1.trans (congrArg (self.flags.bv &&& ·) i_post1))).trans
    ((by decide +kernel :
      ∀ v : BitVec 8, (v &&& (1#8 <<< 4) != 0#8) = v.toNat.testBit 4) self.flags.bv)

end keystore2.legacy_blob.Blob
