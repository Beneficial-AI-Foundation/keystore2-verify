/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::legacy_blob::Blob::take_value`

`take_value` never fails. It returns the payload of the blob and drops the flags.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::Blob}::take_value`**

exact: `take_value` never fails. It returns the payload of the blob and drops the flags. -/
@[step]
theorem take_value_spec (self : legacy_blob.Blob) :
    take_value self ⦃ (result : legacy_blob.BlobValue) =>
      result = self.value ⦄ := by
  unfold take_value
  step*

end keystore2.legacy_blob.Blob
