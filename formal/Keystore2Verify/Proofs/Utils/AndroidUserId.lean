/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Utils

/-!
# Spec theorems for the derived trait implementations of `keystore2::utils::AndroidUserId`

`AndroidUserId` is a newtype for a signed integer. Its derived `PartialEq`, `Clone`, `Ord` and
`PartialOrd` implementations never fail: they compare the two numbers as signed integers, or copy
the value.

Source: "keystore2/src/utils.rs"
-/

namespace keystore2.utils.AndroidUserId.Insts.CoreCmpPartialEqAndroidUserId
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::utils::{impl core::cmp::PartialEq<keystore2::utils::AndroidUserId> for
keystore2::utils::AndroidUserId}::eq`**

exact: `AndroidUserId::eq` never fails and returns `true` exactly when the two numbers
are equal. -/
@[step]
theorem eq_spec (self other : utils.AndroidUserId) :
    eq self other ⦃ (result : Bool) =>
      result = decide (self = other) ⦄ := by
  unfold eq
  step*

end keystore2.utils.AndroidUserId.Insts.CoreCmpPartialEqAndroidUserId

namespace keystore2.utils.AndroidUserId.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::utils::{impl core::clone::Clone for keystore2::utils::AndroidUserId}::clone`**

exact: `AndroidUserId::clone` never fails and returns its argument. -/
@[step]
theorem clone_spec (self : utils.AndroidUserId) :
    clone self ⦃ (result : utils.AndroidUserId) =>
      result = self ⦄ := by
  unfold clone
  step*

end keystore2.utils.AndroidUserId.Insts.CoreCloneClone

namespace keystore2.utils.AndroidUserId.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::utils::{impl core::cmp::Ord for keystore2::utils::AndroidUserId}::cmp`**

exact: `AndroidUserId::cmp` never fails. It compares the two numbers as signed integers. -/
@[step]
theorem cmp_spec (self other : utils.AndroidUserId) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄ := by
  unfold cmp
  step*

end keystore2.utils.AndroidUserId.Insts.CoreCmpOrd

namespace keystore2.utils.AndroidUserId.Insts.CoreCmpPartialOrdAndroidUserId
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::utils::{impl core::cmp::PartialOrd<keystore2::utils::AndroidUserId> for
keystore2::utils::AndroidUserId}::partial_cmp`**

exact: `AndroidUserId::partial_cmp` never fails and returns `Some` of the signed comparison of
the two numbers. -/
@[step]
theorem partial_cmp_spec (self other : utils.AndroidUserId) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄ := by
  unfold partial_cmp
  step*

end keystore2.utils.AndroidUserId.Insts.CoreCmpPartialOrdAndroidUserId
