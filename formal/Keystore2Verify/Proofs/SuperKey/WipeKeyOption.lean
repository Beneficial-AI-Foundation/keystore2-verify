import Keystore2Verify.Specs.Defs.SuperKey

/-!
# Spec theorems for `WipeKeyOption::eq`

The derived `PartialEq::eq` of `WipeKeyOption` is `true` exactly when both options are the same
variant.

Source: "keystore2/src/super_key.rs"
-/

namespace keystore2.super_key.WipeKeyOption.Insts.CoreCmpPartialEqWipeKeyOption
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::super_key::{impl core::cmp::PartialEq<keystore2::super_key::WipeKeyOption> for keystore2::super_key::WipeKeyOption}::eq`**

exact: `==` on `WipeKeyOption` never fails and returns `true` exactly when both arguments are
the same variant (`PlaintextAndBiometric` or `PlaintextOnly`).
Intent: the derived `PartialEq` of `WipeKeyOption` (super_key.rs:68), which compares the
variants. -/
@[step]
theorem eq_spec (self other : WipeKeyOption) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  cases self <;> cases other <;> simp [eq, read_discriminant]

end keystore2.super_key.WipeKeyOption.Insts.CoreCmpPartialEqWipeKeyOption
