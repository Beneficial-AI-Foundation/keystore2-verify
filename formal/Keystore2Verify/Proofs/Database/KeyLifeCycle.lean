import Keystore2Verify.Specs.Defs.Database

/-!
# Spec theorems for `KeyLifeCycle`

`KeyLifeCycle` is the state of a key in the database: existing, live or unreferenced. The
statements cover the derived `clone`, `eq`, `cmp` and `partial_cmp`.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeyLifeCycle.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::clone::Clone for keystore2::database::KeyLifeCycle}::clone`**

exact: `clone` never fails and returns its argument. -/
@[step]
theorem clone_spec (self : database.KeyLifeCycle) :
    clone self ⦃ (result : database.KeyLifeCycle) =>
      result = self ⦄ := by
  simp [clone]

end keystore2.database.KeyLifeCycle.Insts.CoreCloneClone

namespace keystore2.database.KeyLifeCycle.Insts.CoreCmpPartialEqKeyLifeCycle
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialEq<keystore2::database::KeyLifeCycle> for keystore2::database::KeyLifeCycle}::eq`**

exact: `eq` never fails. It returns `true` exactly when the two values are the same
variant. -/
@[step]
theorem eq_spec (self other : database.KeyLifeCycle) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  cases self <;> cases other <;> simp [eq, database.KeyLifeCycle.read_discriminant]

end keystore2.database.KeyLifeCycle.Insts.CoreCmpPartialEqKeyLifeCycle

namespace keystore2.database.KeyLifeCycle.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for `keystore2::database::{impl core::cmp::Ord for keystore2::database::KeyLifeCycle}::cmp`**

exact: `cmp` never fails. It compares the position of the variants: `Existing` is smaller
than `Live`, which is smaller than `Unreferenced`. -/
@[step]
theorem cmp_spec (self other : database.KeyLifeCycle) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare (keyLifeCycleRank self) (keyLifeCycleRank other) ⦄ := by
  cases self <;> cases other <;>
    simp [cmp, database.KeyLifeCycle.read_discriminant, keyLifeCycleRank,
      core.cmp.impls.OrdIsize.cmp, compare, compareOfLessAndEq]

end keystore2.database.KeyLifeCycle.Insts.CoreCmpOrd

namespace keystore2.database.KeyLifeCycle.Insts.CoreCmpPartialOrdKeyLifeCycle
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialOrd<keystore2::database::KeyLifeCycle> for keystore2::database::KeyLifeCycle}::partial_cmp`**

exact: `partial_cmp` never fails and returns `Some` of the result of `cmp`. -/
@[step]
theorem partial_cmp_spec (self other : database.KeyLifeCycle) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare (keyLifeCycleRank self) (keyLifeCycleRank other)) ⦄ := by
  cases self <;> cases other <;>
    simp [partial_cmp, CoreCmpOrd.cmp, database.KeyLifeCycle.read_discriminant, keyLifeCycleRank,
      core.cmp.impls.OrdIsize.cmp, compare, compareOfLessAndEq]

end keystore2.database.KeyLifeCycle.Insts.CoreCmpPartialOrdKeyLifeCycle
