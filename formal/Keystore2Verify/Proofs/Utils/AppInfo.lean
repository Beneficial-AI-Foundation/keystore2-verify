import Keystore2Verify.Specs.Defs.Utils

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

/-- **Spec theorem for `keystore2::utils::{impl core::default::Default for keystore2::utils::AppInfo}::default`**

conditional: `AppInfo::default` returns the struct with no target SDK and `is_system_app`
set to `false`. Hypothesis: the assumption about an external function `OptionDefaultI32Spec`
(`Option::<i32>::default()` is `None`). -/
@[step]
theorem default_spec (hdef : OptionDefaultI32Spec) :
    utils.AppInfo.Insts.CoreDefaultDefault.default ⦃ (result : utils.AppInfo) =>
      result = { target_sdk := none, is_system_app := false } ⦄ := by
  change core.option.Option.Insts.CoreDefaultDefault.default Std.I32 = ok none at hdef
  simp [utils.AppInfo.Insts.CoreDefaultDefault.default, hdef, core.default.DefaultBool.default]

end keystore2.utils.AppInfo.Insts.CoreDefaultDefault

namespace keystore2.utils.AppInfo.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::utils::{impl core::clone::Clone for keystore2::utils::AppInfo}::clone`**

exact: `AppInfo::clone` never fails and returns its argument. -/
@[step]
theorem clone_spec (self : utils.AppInfo) :
    clone self ⦃ (result : utils.AppInfo) =>
      result = self ⦄ := by
  simp [clone]

end keystore2.utils.AppInfo.Insts.CoreCloneClone

namespace keystore2.utils.AppInfo.Insts.CoreCmpPartialEqAppInfo
open Aeneas Aeneas.Std Result
open Keystore2Verify.Utils

/-- **Spec theorem for `keystore2::utils::{impl core::cmp::PartialEq<keystore2::utils::AppInfo> for keystore2::utils::AppInfo}::eq`**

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
    rw [heq h self.target_sdk other.target_sdk]
    cases self
    cases other
    simp_all
  · rename_i h
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun he => h (congrArg utils.AppInfo.is_system_app he)

end keystore2.utils.AppInfo.Insts.CoreCmpPartialEqAppInfo
