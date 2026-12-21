/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `KeyType`

`KeyType` says whether a key belongs to a client or is a super key. The statements cover
the derived `clone`, `eq`, `cmp` and `partial_cmp`.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeyType.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::clone::Clone for keystore2::database::KeyType}::clone`**

exact: `clone` never fails and returns its argument. -/
@[step]
theorem clone_spec (self : database.KeyType) :
    clone self ⦃ (result : database.KeyType) =>
      result = self ⦄ := by
  unfold clone
  step*

end keystore2.database.KeyType.Insts.CoreCloneClone

namespace keystore2.database.KeyType.Insts.CoreCmpPartialEqKeyType
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialEq<keystore2::database::KeyType> for
keystore2::database::KeyType}::eq`**

exact: `eq` never fails. It returns `true` exactly when the two values are the same
variant. -/
@[step]
theorem eq_spec (self other : database.KeyType) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  unfold eq database.KeyType.read_discriminant
  cases self <;> cases other <;> step*

end keystore2.database.KeyType.Insts.CoreCmpPartialEqKeyType

namespace keystore2.database.KeyType.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::Ord for keystore2::database::KeyType}::cmp`**

exact: `cmp` never fails. It compares the position of the variants: `Client` is smaller
than `Super`. -/
@[step]
theorem cmp_spec (self other : database.KeyType) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare (keyTypeRank self) (keyTypeRank other) ⦄ := by
  have h0 : (0#isize).val = 0 := by scalar_tac
  have h1 : (1#isize).val = 1 := by scalar_tac
  unfold cmp database.KeyType.read_discriminant core.cmp.impls.OrdIsize.cmp
  cases self <;> cases other <;>
    (simp only [h0, h1, keyTypeRank, compare, compareOfLessAndEq]; step*)

end keystore2.database.KeyType.Insts.CoreCmpOrd

namespace keystore2.database.KeyType.Insts.CoreCmpPartialOrdKeyType
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialOrd<keystore2::database::KeyType> for
keystore2::database::KeyType}::partial_cmp`**

exact: `partial_cmp` never fails and returns `Some` of the result of `cmp`. -/
@[step]
theorem partial_cmp_spec (self other : database.KeyType) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare (keyTypeRank self) (keyTypeRank other)) ⦄ := by
  unfold partial_cmp
  step*

end keystore2.database.KeyType.Insts.CoreCmpPartialOrdKeyType
