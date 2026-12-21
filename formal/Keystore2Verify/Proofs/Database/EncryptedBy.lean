/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `EncryptedBy`

`EncryptedBy` says whether a blob is encrypted by a password or by the key with a given id.
The statements cover the derived `eq`, `cmp` and `partial_cmp`.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.EncryptedBy.Insts.CoreCmpPartialEqEncryptedBy
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialEq<keystore2::database::EncryptedBy> for
keystore2::database::EncryptedBy}::eq`**

exact: `eq` never fails. It returns `true` exactly when both are `Password`, or both are
`KeyId` with the same id. -/
@[step]
theorem eq_spec (self other : database.EncryptedBy) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  unfold eq read_discriminant core.cmp.impls.PartialEqI64.eq lift
  cases self <;> cases other
  · step*
  · step*
  · step*
  · step*
    simp only [decide_eq_true_eq, database.EncryptedBy.KeyId.injEq]

end keystore2.database.EncryptedBy.Insts.CoreCmpPartialEqEncryptedBy

namespace keystore2.database.EncryptedBy.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::Ord for keystore2::database::EncryptedBy}::cmp`**

exact: `cmp` never fails. `Password` is smaller than every `KeyId`, and two `KeyId` are
ordered by their ids. -/
@[step]
theorem cmp_spec (self other : database.EncryptedBy) :
    cmp self other ⦃ (result : Ordering) =>
      result = encryptedByCmp self other ⦄ := by
  have h0 : (0#isize).val = 0 := by scalar_tac
  have h1 : (1#isize).val = 1 := by scalar_tac
  unfold cmp read_discriminant core.cmp.impls.OrdIsize.cmp core.cmp.impls.OrdI64.cmp lift
  cases self <;> cases other
  · simp only [h0]; step*; rfl
  · simp only [h0, h1, show compare (0 : Int) 1 = .lt from rfl]; step*; rfl
  · simp only [h0, h1, show compare (1 : Int) 0 = .gt from rfl]; step*; rfl
  · simp only [h1, show compare (1 : Int) 1 = .eq from rfl]; step*; rfl

end keystore2.database.EncryptedBy.Insts.CoreCmpOrd

namespace keystore2.database.EncryptedBy.Insts.CoreCmpPartialOrdEncryptedBy
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialOrd<keystore2::database::EncryptedBy> for
keystore2::database::EncryptedBy}::partial_cmp`**

exact: `partial_cmp` never fails and returns `Some` of the result of `cmp`. -/
@[step]
theorem partial_cmp_spec (self other : database.EncryptedBy) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (encryptedByCmp self other) ⦄ := by
  unfold partial_cmp
  step*

end keystore2.database.EncryptedBy.Insts.CoreCmpPartialOrdEncryptedBy
