/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `SuperEncryptionAlgorithm`

The statements are for the derived `Clone::clone` and `PartialEq::eq` of this enum: `clone`
returns the same algorithm, and `eq` is `true` exactly when both algorithms are the same variant.

Source: "keystore2/src/super_key.rs"
-/

namespace keystore2.super_key.SuperEncryptionAlgorithm.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::super_key::{impl core::clone::Clone for
keystore2::super_key::SuperEncryptionAlgorithm}::clone`**

exact: `clone` on `SuperEncryptionAlgorithm` never fails and returns its argument.
Intent: the derived `Clone` of `SuperEncryptionAlgorithm` (super_key.rs:77), a copy of the
variant. -/
@[step]
theorem clone_spec (self : SuperEncryptionAlgorithm) :
    clone self ⦃ (result : SuperEncryptionAlgorithm) =>
      result = self ⦄ := by
  unfold clone
  step*

end keystore2.super_key.SuperEncryptionAlgorithm.Insts.CoreCloneClone

namespace keystore2.super_key.SuperEncryptionAlgorithm.Insts
namespace CoreCmpPartialEqSuperEncryptionAlgorithm
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::super_key::{impl core::cmp::PartialEq<keystore2::super_key::SuperEncryptionAlgorithm>
for keystore2::super_key::SuperEncryptionAlgorithm}::eq`**

exact: `==` on `SuperEncryptionAlgorithm` never fails and returns `true` exactly when both
arguments are the same variant (`Aes256Gcm` or `EcdhP521`).
Intent: the derived `PartialEq` of `SuperEncryptionAlgorithm` (super_key.rs:77), which compares
the variants. -/
@[step]
theorem eq_spec (self other : SuperEncryptionAlgorithm) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  unfold eq
  cases self <;> cases other <;> (simp only [read_discriminant]; step*)

end CoreCmpPartialEqSuperEncryptionAlgorithm
end keystore2.super_key.SuperEncryptionAlgorithm.Insts
