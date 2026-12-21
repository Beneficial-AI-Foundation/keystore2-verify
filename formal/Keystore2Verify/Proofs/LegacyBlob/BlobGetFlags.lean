/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::legacy_blob::Blob::get_flags`

`get_flags` never fails. It returns the flag byte of the blob.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::Blob}::get_flags`**

exact: `get_flags` never fails. It returns the flag byte. -/
@[step]
theorem get_flags_spec (self : legacy_blob.Blob) :
    get_flags self ⦃ (result : Std.U8) =>
      result = self.flags ⦄ := by
  unfold get_flags
  step*

end keystore2.legacy_blob.Blob
