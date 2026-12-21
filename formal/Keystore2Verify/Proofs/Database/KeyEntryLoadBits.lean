/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `KeyEntryLoadBits`

`KeyEntryLoadBits` is a set of flags that says which components of a key to load. The
statements cover the derived `clone`, `eq`, `cmp` and `partial_cmp`, the tests
`load_public` and `load_km`, and the four constants `NONE`, `KM`, `PUBLIC` and `BOTH`.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeyEntryLoadBits.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::clone::Clone for keystore2::database::KeyEntryLoadBits}::clone`**

exact: `clone` never fails and returns its argument. -/
@[step]
theorem clone_spec (self : database.KeyEntryLoadBits) :
    clone self ⦃ (result : database.KeyEntryLoadBits) =>
      result = self ⦄ := by
  unfold clone
  step*

end keystore2.database.KeyEntryLoadBits.Insts.CoreCloneClone

namespace keystore2.database.KeyEntryLoadBits.Insts.CoreCmpPartialEqKeyEntryLoadBits
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialEq<keystore2::database::KeyEntryLoadBits> for
keystore2::database::KeyEntryLoadBits}::eq`**

exact: `eq` never fails. It returns `true` exactly when the two numbers are equal. -/
@[step]
theorem eq_spec (self other : database.KeyEntryLoadBits) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  unfold eq
  step*

end keystore2.database.KeyEntryLoadBits.Insts.CoreCmpPartialEqKeyEntryLoadBits

namespace keystore2.database.KeyEntryLoadBits.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::Ord for keystore2::database::KeyEntryLoadBits}::cmp`**

exact: `cmp` never fails. It compares the two `u32` numbers. -/
@[step]
theorem cmp_spec (self other : database.KeyEntryLoadBits) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄ := by
  unfold cmp core.cmp.impls.OrdU32.cmp
  step*

end keystore2.database.KeyEntryLoadBits.Insts.CoreCmpOrd

namespace keystore2.database.KeyEntryLoadBits.Insts.CoreCmpPartialOrdKeyEntryLoadBits
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialOrd<keystore2::database::KeyEntryLoadBits> for
keystore2::database::KeyEntryLoadBits}::partial_cmp`**

exact: `partial_cmp` never fails and returns `Some` of the result of `cmp`. -/
@[step]
theorem partial_cmp_spec (self other : database.KeyEntryLoadBits) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄ := by
  unfold partial_cmp
  step*

end keystore2.database.KeyEntryLoadBits.Insts.CoreCmpPartialOrdKeyEntryLoadBits

namespace keystore2.database.KeyEntryLoadBits
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntryLoadBits}::load_public`**

exact: `load_public` never fails. It returns `true` exactly when bit 1 (value 2) is set. -/
@[step]
theorem load_public_spec (self : database.KeyEntryLoadBits) :
    load_public self ⦃ (result : Bool) =>
      result = true ↔ (self &&& 2#u32) ≠ 0#u32 ⦄ := by
  unfold load_public PUBLIC
  step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntryLoadBits}::load_km`**

exact: `load_km` never fails. It returns `true` exactly when bit 0 (value 1) is set. -/
@[step]
theorem load_km_spec (self : database.KeyEntryLoadBits) :
    load_km self ⦃ (result : Bool) =>
      result = true ↔ (self &&& 1#u32) ≠ 0#u32 ⦄ := by
  unfold load_km KM
  step*

end keystore2.database.KeyEntryLoadBits

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.KeyEntryLoadBits renaming load_public → loadBitsPublic
open database.KeyEntryLoadBits renaming load_km → loadBitsKm

/-- exact: the four constants `NONE`, `KM`, `PUBLIC` and `BOTH` ask for no component, the
KeyMint component, the public components and both, respectively. -/
theorem key_entry_load_bits_constants :
    loadBitsPublic database.KeyEntryLoadBits.NONE = ok false ∧
    loadBitsKm database.KeyEntryLoadBits.NONE = ok false ∧
    loadBitsPublic database.KeyEntryLoadBits.KM = ok false ∧
    loadBitsKm database.KeyEntryLoadBits.KM = ok true ∧
    loadBitsPublic database.KeyEntryLoadBits.PUBLIC = ok true ∧
    loadBitsKm database.KeyEntryLoadBits.PUBLIC = ok false ∧
    loadBitsPublic database.KeyEntryLoadBits.BOTH = ok true ∧
    loadBitsKm database.KeyEntryLoadBits.BOTH = ok true := by
  simp only [loadBitsPublic, loadBitsKm, database.KeyEntryLoadBits.NONE,
    database.KeyEntryLoadBits.KM, database.KeyEntryLoadBits.PUBLIC,
    database.KeyEntryLoadBits.BOTH, lift, bind_ok, ok.injEq]
  decide

end Keystore2Verify.Database
