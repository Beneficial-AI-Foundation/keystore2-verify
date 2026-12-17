/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.BootLevelKeysMore

/-!
# Spec theorems for `DenyLaterStrategy`

`DenyLaterStrategy` is the way that the level 0 boot key is kept from later boot stages. The
statements are for the derived `PartialEq::eq` and `Clone::clone` of this enum: `eq` is `true`
exactly when the two strategies are the same variant, and `clone` returns the same strategy.

Source: "keystore2/src/boot_level_keys.rs"
-/

namespace keystore2.boot_level_keys.DenyLaterStrategy.Insts.CoreCmpPartialEqDenyLaterStrategy
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::boot_level_keys::{impl
core::cmp::PartialEq<keystore2::boot_level_keys::DenyLaterStrategy> for
keystore2::boot_level_keys::DenyLaterStrategy}::eq`**

exact: `eq` never fails and is `true` exactly when the two strategies are the same variant.
Intent: the derived `PartialEq` of `DenyLaterStrategy` (boot_level_keys.rs:38): two strategies are
equal exactly when they are the same variant. -/
@[step]
theorem eq_spec (self other : DenyLaterStrategy) :
    eq self other ⦃ (result : Bool) => result = true ↔ self = other ⦄ := by
  unfold eq
  step*
  cases self <;> cases other <;> simp [read_discriminant]

end keystore2.boot_level_keys.DenyLaterStrategy.Insts.CoreCmpPartialEqDenyLaterStrategy

namespace keystore2.boot_level_keys.DenyLaterStrategy.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::boot_level_keys::{impl core::clone::Clone for
keystore2::boot_level_keys::DenyLaterStrategy}::clone`**

exact: `clone` never fails and returns the same strategy.
Intent: the derived `Clone` of `DenyLaterStrategy` (boot_level_keys.rs:38): the clone is the same
strategy. -/
@[step]
theorem clone_spec (self : DenyLaterStrategy) :
    clone self ⦃ (result : DenyLaterStrategy) => result = self ⦄ := by
  unfold clone
  step*

end keystore2.boot_level_keys.DenyLaterStrategy.Insts.CoreCloneClone
