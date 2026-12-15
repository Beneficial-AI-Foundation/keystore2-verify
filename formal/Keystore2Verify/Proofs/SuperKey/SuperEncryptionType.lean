import Keystore2Verify.Specs.Defs.SuperKey

/-!
# Spec theorems for `SuperEncryptionType::clone`

The derived `Clone::clone` of `SuperEncryptionType` returns the same value for every variant.

Source: "keystore2/src/super_key.rs"
-/

namespace keystore2.super_key.SuperEncryptionType.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::super_key::{impl core::clone::Clone for keystore2::super_key::SuperEncryptionType}::clone`**

exact: `clone` on `SuperEncryptionType` never fails and returns its argument, for every
variant. The level of `BootLevel(l)` is copied.
Intent: the derived `Clone` of `SuperEncryptionType` (super_key.rs:126), a copy of the variant and
of its level. -/
@[step]
theorem clone_spec (self : SuperEncryptionType) :
    clone self ⦃ (result : SuperEncryptionType) =>
      result = self ⦄ := by
  simp [clone]

end keystore2.super_key.SuperEncryptionType.Insts.CoreCloneClone
