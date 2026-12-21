/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Utils
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorems for the trait implementations of `keystore2::utils::AppInfo`

`AppInfo` holds the optional target SDK of an app and whether it is a system app. Its `Default`
and `Clone` implementations never fail, and its derived `PartialEq` implementation compares
`is_system_app` first and the target SDK only when the two flags agree.

Source: "keystore2/src/utils.rs"
-/

namespace keystore2.utils.AppInfo.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify.Utils

/-- **Spec theorem for
`keystore2::utils::{impl core::default::Default for keystore2::utils::AppInfo}::default`**

conditional: `AppInfo::default` returns the struct with no target SDK and `is_system_app`
set to `false`. Hypothesis: the assumption about an external function `OptionDefaultI32Spec`
(`Option::<i32>::default()` is `None`). -/
@[step]
theorem default_spec (hdef : OptionDefaultI32Spec) :
    utils.AppInfo.Insts.CoreDefaultDefault.default ⦃ (result : utils.AppInfo) =>
      result = { target_sdk := none, is_system_app := false } ⦄ := by
  unfold utils.AppInfo.Insts.CoreDefaultDefault.default core.default.DefaultBool.default
  have : core.option.Option.Insts.CoreDefaultDefault.default Std.I32 ⦃ r => r = none ⦄ :=
    Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hdef
  step*

end keystore2.utils.AppInfo.Insts.CoreDefaultDefault

namespace keystore2.utils.AppInfo.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::utils::{impl core::clone::Clone for keystore2::utils::AppInfo}::clone`**

exact: `AppInfo::clone` never fails and returns its argument. -/
@[step]
theorem clone_spec (self : utils.AppInfo) :
    clone self ⦃ (result : utils.AppInfo) =>
      result = self ⦄ := by
  unfold clone
  step*

end keystore2.utils.AppInfo.Insts.CoreCloneClone

namespace keystore2.utils.AppInfo.Insts.CoreCmpPartialEqAppInfo
open Aeneas Aeneas.Std Result
open Keystore2Verify.Utils

/-- **Spec theorem for
`keystore2::utils::{impl core::cmp::PartialEq<keystore2::utils::AppInfo> for
keystore2::utils::AppInfo}::eq`**

conditional: `AppInfo::eq` returns `true` exactly when the two values are equal: the same
`is_system_app` and the same `target_sdk`. If the two values differ in `is_system_app`, it returns
`false`; in the Rust source, the derived comparison of `target_sdk` is not made on this path. If
they have the same `is_system_app`, it returns the comparison of the two `target_sdk`.
Hypothesis: only when the two values have the same `is_system_app`: the assumption about an
external function `OptionEqI32Spec` (`Option::<i32>::eq` is the equality of the two options). -/
@[step]
theorem eq_spec (self other : utils.AppInfo)
    (heq : self.is_system_app = other.is_system_app → OptionEqI32Spec) :
    eq self other ⦃ (result : Bool) =>
      (result = true ↔ self = other) ⦄ := by
  unfold eq
  split
  · rename_i h
    have := fun a b => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (heq h a b)
    step*
    cases self
    cases other
    simp_all only [decide_eq_true_eq, utils.AppInfo.mk.injEq, and_true]
  · step*

end keystore2.utils.AppInfo.Insts.CoreCmpPartialEqAppInfo
