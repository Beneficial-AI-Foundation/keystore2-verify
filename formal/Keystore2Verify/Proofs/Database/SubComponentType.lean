/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `SubComponentType`

`SubComponentType` names the kind of a blob that the database stores for a key. The
statements cover the derived `clone`, `eq`, `cmp` and `partial_cmp`.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.SubComponentType.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::clone::Clone for keystore2::database::SubComponentType}::clone`**

exact: `clone` never fails and returns its argument. -/
@[step]
theorem clone_spec (self : database.SubComponentType) :
    clone self ⦃ (result : database.SubComponentType) =>
      result = self ⦄ := by
  unfold clone
  step*

end keystore2.database.SubComponentType.Insts.CoreCloneClone

namespace keystore2.database.SubComponentType.Insts.CoreCmpPartialEqSubComponentType
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialEq<keystore2::database::SubComponentType> for
keystore2::database::SubComponentType}::eq`**

exact: `eq` never fails. It returns `true` exactly when the two numbers are equal. -/
@[step]
theorem eq_spec (self other : database.SubComponentType) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  unfold eq
  step*

end keystore2.database.SubComponentType.Insts.CoreCmpPartialEqSubComponentType

namespace keystore2.database.SubComponentType.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::Ord for keystore2::database::SubComponentType}::cmp`**

exact: `cmp` never fails. It compares the two `u32` numbers. -/
@[step]
theorem cmp_spec (self other : database.SubComponentType) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄ := by
  unfold cmp core.cmp.impls.OrdU32.cmp
  step*

end keystore2.database.SubComponentType.Insts.CoreCmpOrd

namespace keystore2.database.SubComponentType.Insts.CoreCmpPartialOrdSubComponentType
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialOrd<keystore2::database::SubComponentType> for
keystore2::database::SubComponentType}::partial_cmp`**

exact: `partial_cmp` never fails and returns `Some` of the result of `cmp`. -/
@[step]
theorem partial_cmp_spec (self other : database.SubComponentType) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄ := by
  unfold partial_cmp
  step*

end keystore2.database.SubComponentType.Insts.CoreCmpPartialOrdSubComponentType
