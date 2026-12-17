/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `KeyLifeCycle`

`KeyLifeCycle` is the state of a key in the database: existing, live or unreferenced. The
statements cover the derived `clone`, `eq`, `cmp` and `partial_cmp`.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeyLifeCycle.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::clone::Clone for keystore2::database::KeyLifeCycle}::clone`**

exact: `clone` never fails and returns its argument. -/
@[step]
theorem clone_spec (self : database.KeyLifeCycle) :
    clone self ⦃ (result : database.KeyLifeCycle) =>
      result = self ⦄ := by
  unfold clone
  step*

end keystore2.database.KeyLifeCycle.Insts.CoreCloneClone

namespace keystore2.database.KeyLifeCycle.Insts.CoreCmpPartialEqKeyLifeCycle
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialEq<keystore2::database::KeyLifeCycle> for
keystore2::database::KeyLifeCycle}::eq`**

exact: `eq` never fails. It returns `true` exactly when the two values are the same
variant. -/
@[step]
theorem eq_spec (self other : database.KeyLifeCycle) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  unfold eq database.KeyLifeCycle.read_discriminant
  cases self <;> cases other <;> step*

end keystore2.database.KeyLifeCycle.Insts.CoreCmpPartialEqKeyLifeCycle

namespace keystore2.database.KeyLifeCycle.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::Ord for keystore2::database::KeyLifeCycle}::cmp`**

exact: `cmp` never fails. It compares the position of the variants: `Existing` is smaller
than `Live`, which is smaller than `Unreferenced`. -/
@[step]
theorem cmp_spec (self other : database.KeyLifeCycle) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare (keyLifeCycleRank self) (keyLifeCycleRank other) ⦄ := by
  have h0 : (0#isize).val = 0 := by scalar_tac
  have h1 : (1#isize).val = 1 := by scalar_tac
  have h2 : (2#isize).val = 2 := by scalar_tac
  unfold cmp database.KeyLifeCycle.read_discriminant core.cmp.impls.OrdIsize.cmp
  cases self <;> cases other <;>
    (simp only [h0, h1, h2, keyLifeCycleRank, compare, compareOfLessAndEq]; step*)

end keystore2.database.KeyLifeCycle.Insts.CoreCmpOrd

namespace keystore2.database.KeyLifeCycle.Insts.CoreCmpPartialOrdKeyLifeCycle
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialOrd<keystore2::database::KeyLifeCycle> for
keystore2::database::KeyLifeCycle}::partial_cmp`**

exact: `partial_cmp` never fails and returns `Some` of the result of `cmp`. -/
@[step]
theorem partial_cmp_spec (self other : database.KeyLifeCycle) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare (keyLifeCycleRank self) (keyLifeCycleRank other)) ⦄ := by
  unfold partial_cmp
  step*

end keystore2.database.KeyLifeCycle.Insts.CoreCmpPartialOrdKeyLifeCycle
