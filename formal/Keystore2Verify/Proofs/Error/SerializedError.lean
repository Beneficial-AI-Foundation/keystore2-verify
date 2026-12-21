/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Error
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::error::SerializedError`

`SerializedError` is the code of an error on the wire, a signed 32-bit number. Its derived `Clone`,
`PartialEq`, `Ord` and `PartialOrd` copy the code and compare codes as signed numbers.

Source: "keystore2/src/error.rs"
-/

namespace keystore2.error.SerializedError.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::error::{impl core::clone::Clone for
keystore2::error::SerializedError}::clone`**

exact: `SerializedError::clone` returns a copy of the code. -/
@[step]
theorem clone_spec (self : error.SerializedError) :
    clone self ⦃ (result : error.SerializedError) =>
      result = self ⦄ := by
  unfold clone
  step*

end keystore2.error.SerializedError.Insts.CoreCloneClone

namespace keystore2.error.SerializedError.Insts.CoreCmpPartialEqSerializedError
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::error::{impl
core::cmp::PartialEq<keystore2::error::SerializedError> for
keystore2::error::SerializedError}::eq`**

exact: `SerializedError::eq` returns `true` exactly when the two codes are equal. -/
@[step]
theorem eq_spec (self other : error.SerializedError) :
    eq self other ⦃ (result : Bool) =>
      result = decide (self = other) ⦄ := by
  unfold eq
  step*

end keystore2.error.SerializedError.Insts.CoreCmpPartialEqSerializedError

namespace keystore2.error.SerializedError.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::error::{impl core::cmp::Ord for
keystore2::error::SerializedError}::cmp`**

exact: `SerializedError::cmp` compares the codes as signed 32-bit numbers. -/
@[step]
theorem cmp_spec (self other : error.SerializedError) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄ := by
  unfold cmp
  step*

end keystore2.error.SerializedError.Insts.CoreCmpOrd

namespace keystore2.error.SerializedError.Insts.CoreCmpPartialOrdSerializedError
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::error::{impl
core::cmp::PartialOrd<keystore2::error::SerializedError> for
keystore2::error::SerializedError}::partial_cmp`**

exact: `SerializedError::partial_cmp` always returns `Some` of the comparison of the codes as
signed 32-bit numbers. -/
@[step]
theorem partial_cmp_spec (self other : error.SerializedError) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄ := by
  unfold partial_cmp
  step*

end keystore2.error.SerializedError.Insts.CoreCmpPartialOrdSerializedError
