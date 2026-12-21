/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Utils

/-!
# Spec theorems for the derived trait implementations of `keystore2::utils::SecureUserId`

`SecureUserId` is a newtype for a signed integer. Its derived `PartialEq`, `Clone`, `Ord` and
`PartialOrd` implementations never fail: they compare the two numbers as signed integers, or copy
the value.

Source: "keystore2/src/utils.rs"
-/

namespace keystore2.utils.SecureUserId.Insts.CoreCmpPartialEqSecureUserId
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::utils::{impl core::cmp::PartialEq<keystore2::utils::SecureUserId> for
keystore2::utils::SecureUserId}::eq`**

exact: `SecureUserId::eq` never fails and returns `true` exactly when the two numbers
are equal. -/
@[step]
theorem eq_spec (self other : utils.SecureUserId) :
    eq self other ⦃ (result : Bool) =>
      result = decide (self = other) ⦄ := by
  unfold eq
  step*

end keystore2.utils.SecureUserId.Insts.CoreCmpPartialEqSecureUserId

namespace keystore2.utils.SecureUserId.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::utils::{impl core::clone::Clone for keystore2::utils::SecureUserId}::clone`**

exact: `SecureUserId::clone` never fails and returns its argument. -/
@[step]
theorem clone_spec (self : utils.SecureUserId) :
    clone self ⦃ (result : utils.SecureUserId) =>
      result = self ⦄ := by
  unfold clone
  step*

end keystore2.utils.SecureUserId.Insts.CoreCloneClone

namespace keystore2.utils.SecureUserId.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::utils::{impl core::cmp::Ord for keystore2::utils::SecureUserId}::cmp`**

exact: `SecureUserId::cmp` never fails. It compares the two numbers as signed integers. -/
@[step]
theorem cmp_spec (self other : utils.SecureUserId) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄ := by
  unfold cmp
  step*

end keystore2.utils.SecureUserId.Insts.CoreCmpOrd

namespace keystore2.utils.SecureUserId.Insts.CoreCmpPartialOrdSecureUserId
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::utils::{impl core::cmp::PartialOrd<keystore2::utils::SecureUserId> for
keystore2::utils::SecureUserId}::partial_cmp`**

exact: `SecureUserId::partial_cmp` never fails and returns `Some` of the signed comparison of
the two numbers. -/
@[step]
theorem partial_cmp_spec (self other : utils.SecureUserId) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄ := by
  unfold partial_cmp
  step*

end keystore2.utils.SecureUserId.Insts.CoreCmpPartialOrdSecureUserId
