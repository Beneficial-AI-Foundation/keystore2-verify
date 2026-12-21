/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters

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
  unfold is_fallback legacy_blob.flags.FALLBACK
  step*
  exact (congrArg (· != 0#8) (i1_post1.trans (congrArg (self.flags.bv &&& ·) i_post1))).trans
    ((by decide +kernel :
      ∀ v : BitVec 8, (v &&& (1#8 <<< 1) != 0#8) = v.toNat.testBit 1) self.flags.bv)

end keystore2.legacy_blob.Blob
