/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `BlobState`

`BlobState` says whether a blob is the current one, a superseded one or an orphaned one.
The statements cover the derived `clone`, `default`, `eq`, `cmp` and `partial_cmp`.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.BlobState.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::clone::Clone for keystore2::database::BlobState}::clone`**

exact: `clone` never fails and returns its argument. -/
@[step]
theorem clone_spec (self : database.BlobState) :
    clone self ⦃ (result : database.BlobState) =>
      result = self ⦄ := by
  unfold clone
  step*

end keystore2.database.BlobState.Insts.CoreCloneClone

namespace keystore2.database.BlobState.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::default::Default for keystore2::database::BlobState}::default`**

exact: `default` never fails and returns `Current` (the variant marked `#[default]`). -/
@[step]
theorem default_spec :
    default ⦃ (result : database.BlobState) =>
      result = database.BlobState.Current ⦄ := by
  unfold default
  step*

end keystore2.database.BlobState.Insts.CoreDefaultDefault

namespace keystore2.database.BlobState.Insts.CoreCmpPartialEqBlobState
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialEq<keystore2::database::BlobState> for
keystore2::database::BlobState}::eq`**

exact: `eq` never fails. It returns `true` exactly when the two values are the same
variant. -/
@[step]
theorem eq_spec (self other : database.BlobState) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  unfold eq read_discriminant
  cases self <;> cases other <;> step*

end keystore2.database.BlobState.Insts.CoreCmpPartialEqBlobState

namespace keystore2.database.BlobState.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::Ord for keystore2::database::BlobState}::cmp`**

exact: `cmp` never fails. It compares the position of the variants: `Current` is smaller
than `Superseded`, which is smaller than `Orphaned`. -/
@[step]
theorem cmp_spec (self other : database.BlobState) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare (blobStateRank self) (blobStateRank other) ⦄ := by
  have h0 : (0#isize).val = 0 := by scalar_tac
  have h1 : (1#isize).val = 1 := by scalar_tac
  have h2 : (2#isize).val = 2 := by scalar_tac
  unfold cmp read_discriminant core.cmp.impls.OrdIsize.cmp
  cases self <;> cases other <;>
    (simp only [h0, h1, h2, blobStateRank, compare, compareOfLessAndEq]; step*)

end keystore2.database.BlobState.Insts.CoreCmpOrd

namespace keystore2.database.BlobState.Insts.CoreCmpPartialOrdBlobState
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialOrd<keystore2::database::BlobState> for
keystore2::database::BlobState}::partial_cmp`**

exact: `partial_cmp` never fails and returns `Some` of the result of `cmp`. -/
@[step]
theorem partial_cmp_spec (self other : database.BlobState) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare (blobStateRank self) (blobStateRank other)) ⦄ := by
  unfold partial_cmp
  step*

end keystore2.database.BlobState.Insts.CoreCmpPartialOrdBlobState
