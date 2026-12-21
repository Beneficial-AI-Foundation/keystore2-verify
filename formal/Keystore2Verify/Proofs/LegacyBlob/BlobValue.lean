/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::legacy_blob::Blob::value`

`value` never fails. It returns the payload of the blob (a reference in Rust, the value in the
translation).

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.Blob.impl
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::Blob}::value`**

exact: `value` never fails. It returns the payload of the blob. In Rust it is a reference; the
translation returns the value. -/
@[step]
theorem value_spec (self : legacy_blob.Blob) :
    value self ⦃ (result : legacy_blob.BlobValue) =>
      result = self.value ⦄ := by
  unfold value
  step*

end keystore2.legacy_blob.Blob.impl
