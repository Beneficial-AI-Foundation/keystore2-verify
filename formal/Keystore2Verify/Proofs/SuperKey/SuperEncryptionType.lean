/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `SuperEncryptionType::clone`

The derived `Clone::clone` of `SuperEncryptionType` returns the same value for every variant.

Source: "keystore2/src/super_key.rs"
-/

namespace keystore2.super_key.SuperEncryptionType.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::super_key::{impl core::clone::Clone for
keystore2::super_key::SuperEncryptionType}::clone`**

exact: `clone` on `SuperEncryptionType` never fails and returns its argument, for every
variant. The level of `BootLevel(l)` is copied.
Intent: the derived `Clone` of `SuperEncryptionType` (super_key.rs:126), a copy of the variant and
of its level. -/
@[step]
theorem clone_spec (self : SuperEncryptionType) :
    clone self ⦃ (result : SuperEncryptionType) =>
      result = self ⦄ := by
  unfold clone
  step*

end keystore2.super_key.SuperEncryptionType.Insts.CoreCloneClone
