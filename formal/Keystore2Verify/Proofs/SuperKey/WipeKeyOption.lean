/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `WipeKeyOption::eq`

The derived `PartialEq::eq` of `WipeKeyOption` is `true` exactly when both options are the same
variant.

Source: "keystore2/src/super_key.rs"
-/

namespace keystore2.super_key.WipeKeyOption.Insts.CoreCmpPartialEqWipeKeyOption
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::super_key::{impl core::cmp::PartialEq<keystore2::super_key::WipeKeyOption> for
keystore2::super_key::WipeKeyOption}::eq`**

exact: `==` on `WipeKeyOption` never fails and returns `true` exactly when both arguments are
the same variant (`PlaintextAndBiometric` or `PlaintextOnly`).
Intent: the derived `PartialEq` of `WipeKeyOption` (super_key.rs:68), which compares the
variants. -/
@[step]
theorem eq_spec (self other : WipeKeyOption) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  unfold eq
  cases self <;> cases other <;> (simp only [read_discriminant]; step*)

end keystore2.super_key.WipeKeyOption.Insts.CoreCmpPartialEqWipeKeyOption
