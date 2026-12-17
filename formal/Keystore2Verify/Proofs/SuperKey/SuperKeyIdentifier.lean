/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `SuperKeyIdentifier::clone`

The derived `Clone::clone` of `SuperKeyIdentifier` returns the same identifier for both
variants.

Source: "keystore2/src/super_key.rs"
-/

namespace keystore2.super_key.SuperKeyIdentifier.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::super_key::{impl core::clone::Clone for
keystore2::super_key::SuperKeyIdentifier}::clone`**

exact: `clone` on `SuperKeyIdentifier` never fails and returns its argument, for both
variants (`DatabaseId` and `BootLevel`).
Intent: the derived `Clone` of `SuperKeyIdentifier` (super_key.rs:138), a copy of the variant and
of its id or level. -/
@[step]
theorem clone_spec (self : SuperKeyIdentifier) :
    clone self ⦃ (result : SuperKeyIdentifier) =>
      result = self ⦄ := by
  unfold clone
  step*

end keystore2.super_key.SuperKeyIdentifier.Insts.CoreCloneClone
