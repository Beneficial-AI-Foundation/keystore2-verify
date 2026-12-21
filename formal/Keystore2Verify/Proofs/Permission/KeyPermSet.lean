/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Permission
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `KeyPermSet`

Specifications for `KeyPermSet` conversions and trait implementations.

Source: "keystore2/src/permission.rs"
-/

namespace Keystore2Verify.Permission
open Aeneas Aeneas.Std Result keystore2
open I32.Insts.CoreConvertFromKeyPermSet renaming «from» → i32FromKeyPermSet
open permission.KeyPermSet.Insts
open CoreConvertFromKeyPerm renaming «from» → setFromKeyPerm
open CoreConvertFromI32 renaming «from» → setFromI32
open CoreCloneClone renaming clone → setClone
open CoreCmpPartialEqKeyPermSet renaming eq → setEq
open CoreCmpOrd renaming cmp → setCmp
open CoreCmpPartialOrdKeyPermSet renaming partial_cmp → setPartialCmp
open core.cmp.impls

/-- exact: `KeyPermSet::from(KeyPerm)` never fails. The set is the number of the permission
(`keyPermValue`), so `None` gives the empty set and every other variant gives one bit. -/
theorem key_perm_set_from_key_perm (p : permission.KeyPerm) :
    ∃ s, setFromKeyPerm p = ok s ∧ s.val = keyPermValue p := by
  refine ⟨IScalar.cast .I32 (read_discriminant p), by simp [setFromKeyPerm, lift], ?_⟩
  cases p <;> rfl

/-- exact: `KeyPermSet::from(i32)` never fails and keeps every bit, the bits that are no `KeyPerm`
included. -/
theorem key_perm_set_from_i32 (x : Std.I32) : setFromI32 x = ok x := by
  rfl

/-- exact: `i32::from(KeyPermSet)` never fails and returns the number of the set unchanged. -/
theorem i32_from_key_perm_set (s : permission.KeyPermSet) :
    i32FromKeyPermSet s = ok s := by
  rfl

/-- exact: `clone` returns the same set. -/
theorem key_perm_set_clone (s : permission.KeyPermSet) : setClone s = ok s := by
  rfl

/-- exact: `eq` never fails and is `true` exactly when the two numbers are equal. -/
theorem key_perm_set_eq (a b : permission.KeyPermSet) :
    ∃ r, setEq a b = ok r ∧ (r = true ↔ a = b) := by
  exact ⟨_, rfl, by simp⟩

/-- exact: `cmp` never fails and compares the numbers as signed `i32` values. It is not the
inclusion of sets: for example the set with every bit (the number -1) is less than the empty
set. -/
theorem key_perm_set_cmp (a b : permission.KeyPermSet) :
    setCmp a b = ok (compare a.val b.val) := by
  simp [setCmp, CoreCmpOrd.cmp, OrdI32.cmp]

/-- exact: `partial_cmp` never fails and returns `Some` of the result of `cmp`. -/
theorem key_perm_set_partial_cmp (a b : permission.KeyPermSet) :
    setPartialCmp a b = ok (some (compare a.val b.val)) := by
  simp [setPartialCmp, setCmp, CoreCmpOrd.cmp, OrdI32.cmp]

end Keystore2Verify.Permission

namespace keystore2.permission.KeyPermSet.Insts.CoreConvertFromKeyPerm
open Aeneas Aeneas.Std Result Keystore2Verify.Permission

/-- **Spec theorem for `keystore2::permission::KeyPermSet::from(KeyPerm)`**

exact: `KeyPermSet::from(KeyPerm)` never fails and returns the bit set whose integer value is
`keyPermValue p` (0 for `KeyPerm::None`, and the single AIDL permission bit for every other
variant).
Intent: permission.rs:216-218. -/
@[step]
theorem from_spec (p : permission.KeyPerm) :
    «from» p ⦃ (result : permission.KeyPermSet) =>
      result.val = keyPermValue p ⦄ := by
  unfold «from»
  step*
  subst i_post
  cases p <;> rfl

end keystore2.permission.KeyPermSet.Insts.CoreConvertFromKeyPerm

namespace keystore2.permission.KeyPermSet.Insts.CoreConvertFromI32
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::permission::KeyPermSet::from(i32)`**

exact: `KeyPermSet::from(i32)` never fails and wraps the raw `i32` bitmask `p` unchanged,
preserving all 32 bits.
Intent: permission.rs:223-225. -/
@[step]
theorem from_spec (p : Std.I32) :
    «from» p ⦃ (result : permission.KeyPermSet) =>
      result = p ⦄ := by
  unfold «from»
  step*

end keystore2.permission.KeyPermSet.Insts.CoreConvertFromI32

namespace keystore2.I32.Insts.CoreConvertFromKeyPermSet
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `i32::from(keystore2::permission::KeyPermSet)`**

exact: `i32::from(KeyPermSet)` never fails and returns the underlying `i32` bitmask of `p`
unchanged.
Intent: permission.rs:229-231. -/
@[step]
theorem from_spec (p : permission.KeyPermSet) :
    «from» p ⦃ (result : Std.I32) =>
      result = p ⦄ := by
  unfold «from»
  step*

end keystore2.I32.Insts.CoreConvertFromKeyPermSet
