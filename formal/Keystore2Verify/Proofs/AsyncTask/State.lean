/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `State::eq`

The derived `PartialEq` of `State` never fails: two states are equal exactly when they are the same
variant.

Source: "keystore2/src/async_task.rs"
-/

namespace keystore2.async_task.State.Insts.CoreCmpPartialEqState
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::async_task::{impl core::cmp::PartialEq<keystore2::async_task::State> for
keystore2::async_task::State}::eq`**

exact: the derived `PartialEq` of `State` never fails. Two states are equal exactly when they
are the same variant: `eq` returns `true` for `(Exiting, Exiting)` and `(Running, Running)`, and
`false` for the two mixed pairs. -/
@[step]
theorem eq_spec (self other : async_task.State) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  unfold eq
  step*
  cases self <;> cases other <;> simp [async_task.State.read_discriminant]

end keystore2.async_task.State.Insts.CoreCmpPartialEqState
