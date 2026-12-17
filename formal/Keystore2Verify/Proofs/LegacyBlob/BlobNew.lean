/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::legacy_blob::Blob::new`

`new` never fails. It stores the flags and the value as they are, with no check.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::Blob}::new`**

exact: `new` never fails. It stores the flags and the value as they are, with no check. -/
@[step]
theorem new_spec (flags : Std.U8) (value : legacy_blob.BlobValue) :
    new flags value ⦃ (result : legacy_blob.Blob) =>
      result = { flags := flags, value := value } ⦄ := by
  unfold new
  step*

end keystore2.legacy_blob.Blob
