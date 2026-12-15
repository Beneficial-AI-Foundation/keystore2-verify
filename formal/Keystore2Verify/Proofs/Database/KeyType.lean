import Keystore2Verify.Specs.Defs.Database

/-!
# Spec theorems for `KeyType`

`KeyType` says whether a key belongs to a client or is a super key. The statements cover
the derived `clone`, `eq`, `cmp` and `partial_cmp`.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeyType.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::clone::Clone for keystore2::database::KeyType}::clone`**

exact: `clone` never fails and returns its argument. -/
@[step]
theorem clone_spec (self : database.KeyType) :
    clone self ⦃ (result : database.KeyType) =>
      result = self ⦄ := by
  simp [clone]

end keystore2.database.KeyType.Insts.CoreCloneClone

namespace keystore2.database.KeyType.Insts.CoreCmpPartialEqKeyType
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialEq<keystore2::database::KeyType> for keystore2::database::KeyType}::eq`**

exact: `eq` never fails. It returns `true` exactly when the two values are the same
variant. -/
@[step]
theorem eq_spec (self other : database.KeyType) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  cases self <;> cases other <;> simp [eq, database.KeyType.read_discriminant]

end keystore2.database.KeyType.Insts.CoreCmpPartialEqKeyType

namespace keystore2.database.KeyType.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for `keystore2::database::{impl core::cmp::Ord for keystore2::database::KeyType}::cmp`**

exact: `cmp` never fails. It compares the position of the variants: `Client` is smaller
than `Super`. -/
@[step]
theorem cmp_spec (self other : database.KeyType) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare (keyTypeRank self) (keyTypeRank other) ⦄ := by
  cases self <;> cases other <;>
    simp [cmp, database.KeyType.read_discriminant, keyTypeRank,
      core.cmp.impls.OrdIsize.cmp, compare, compareOfLessAndEq]

end keystore2.database.KeyType.Insts.CoreCmpOrd

namespace keystore2.database.KeyType.Insts.CoreCmpPartialOrdKeyType
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialOrd<keystore2::database::KeyType> for keystore2::database::KeyType}::partial_cmp`**

exact: `partial_cmp` never fails and returns `Some` of the result of `cmp`. -/
@[step]
theorem partial_cmp_spec (self other : database.KeyType) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare (keyTypeRank self) (keyTypeRank other)) ⦄ := by
  cases self <;> cases other <;>
    simp [partial_cmp, CoreCmpOrd.cmp, database.KeyType.read_discriminant, keyTypeRank,
      core.cmp.impls.OrdIsize.cmp, compare, compareOfLessAndEq]

end keystore2.database.KeyType.Insts.CoreCmpPartialOrdKeyType
