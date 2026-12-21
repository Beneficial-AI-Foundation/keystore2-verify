/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Permission
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `KeyPermSet::includes`

Specifications for permission-set inclusion checks.

Source: "keystore2/src/permission.rs"
-/

namespace Keystore2Verify.Permission
open Aeneas Aeneas.Std Result keystore2
open permission.KeyPermSet.Insts

/-- conditional: for any type `T` with a conversion into `KeyPermSet`, if the conversion of
`other` returns `o`, then `includes` returns `true` exactly when `self` contains every bit of `o`.
Hypothesis: the outcome of the conversion `inst.into other`. -/
theorem includes_ok {T : Type} (inst : core.convert.Into T permission.KeyPermSet)
    (self : permission.KeyPermSet) (other : T) (o : permission.KeyPermSet)
    (h : inst.into other = ok o) :
    ∃ b, permission.KeyPermSet.includes inst self other = ok b ∧
      (b = true ↔ Includes self o) := by
  refine ⟨decide (self &&& o = o), ?_, ?_⟩
  · simp [permission.KeyPermSet.includes, h, lift]
  · simp [Includes]

/-- conditional: for any type `T` with a conversion into `KeyPermSet`, if the conversion of
`other` fails with `x`, `includes` fails with `x`. Hypothesis: the outcome of the
conversion `inst.into other`. No shared assumption is needed. -/
theorem includes_fail {T : Type} (inst : core.convert.Into T permission.KeyPermSet)
    (self : permission.KeyPermSet) (other : T) (x : Error)
    (h : inst.into other = fail x) :
    permission.KeyPermSet.includes inst self other = fail x := by
  simp [permission.KeyPermSet.includes, h]

/-- If a generic conversion diverges, the wrapper does not return a permission decision. -/
theorem includes_div {T : Type} (inst : core.convert.Into T permission.KeyPermSet)
    (self : permission.KeyPermSet) (other : T) (h : inst.into other = .div) :
    permission.KeyPermSet.includes inst self other = .div := by
  simp [permission.KeyPermSet.includes, h]

/-- exact: `includes` with a `KeyPerm` never fails. It is `true` exactly when the set contains
every bit of the bit set of the permission. For `KeyPerm::None` that set is empty, so the result
is `true`. -/
theorem includes_key_perm (self : permission.KeyPermSet) (p : permission.KeyPerm) :
    ∃ o b, CoreConvertFromKeyPerm.from p = ok o ∧
      permission.KeyPermSet.includes
        (core.convert.IntoFrom CoreConvertFromKeyPerm) self p = ok b ∧
      (b = true ↔ Includes self o) := by
  obtain ⟨o, ho⟩ : ∃ o, CoreConvertFromKeyPerm.from p = ok o :=
    ⟨IScalar.cast .I32 (read_discriminant p), by simp [CoreConvertFromKeyPerm.from, lift]⟩
  refine ⟨o, decide (self &&& o = o), ho, ?_, ?_⟩
  · simp [permission.KeyPermSet.includes, ho, lift]
  · simp [Includes]

/-- exact: `includes` with an `i32` never fails. It is `true` exactly when `self` contains every
bit of the number. Bits that are no `KeyPerm`, and the sign bit, count like any other bit. -/
theorem includes_i32 (self : permission.KeyPermSet) (x : Std.I32) :
    ∃ b, permission.KeyPermSet.includes
        (core.convert.IntoFrom CoreConvertFromI32) self x = ok b ∧
      (b = true ↔ Includes self x) := by
  refine ⟨decide (self &&& x = x), ?_, ?_⟩
  · simp [permission.KeyPermSet.includes, CoreConvertFromI32.from, lift]
  · simp [Includes]

/-- exact: `includes` with a `KeyPermSet` never fails. It is `true` exactly when `self` contains
every bit of `other`. -/
theorem includes_key_perm_set (self other : permission.KeyPermSet) :
    ∃ b, permission.KeyPermSet.includes
        (core.convert.IntoFrom (core.convert.FromSame permission.KeyPermSet)) self other = ok b ∧
      (b = true ↔ Includes self other) := by
  refine ⟨decide (self &&& other = other), ?_, ?_⟩
  · simp [permission.KeyPermSet.includes, lift]
  · simp [Includes]

end Keystore2Verify.Permission

namespace keystore2.permission.KeyPermSet
open Aeneas Aeneas.Std Result Keystore2Verify.Permission

private theorem includes_iff_forall_hasBit (a b : permission.KeyPermSet) :
    Includes a b ↔ ∀ i, i < 32 → HasBit b i → HasBit a i := by
  unfold Includes HasBit
  have hand : I32.bv (a &&& b) = I32.bv a &&& I32.bv b := rfl
  constructor
  · intro h i hi hb
    have hbit := congrArg (fun x : Std.I32 => x.bv.getLsbD i) h
    rw [hand, BitVec.getLsbD_and, hb, Bool.and_true] at hbit
    exact hbit
  · intro h
    apply I32.bv_eq_imp_eq
    change I32.bv (a &&& b) = I32.bv b
    rw [hand]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    cases hb : b.bv.getLsbD i with
    | false => simp only [Bool.and_false]
    | true =>
      have ha := h i hi hb
      simp only [ha, Bool.and_true]

/-- **Spec theorem for `keystore2::permission::KeyPermSet::includes`**

conditional: for any type `T` with an `Into<KeyPermSet>` conversion, if converting `other` returns
`o`, then `KeyPermSet::includes` never fails and returns `true` iff `self` contains every bit set
in `o` (both as bitwise inclusion `Includes self o` and bit-by-bit via `HasBit`).
Intent: permission.rs:236-239. -/
@[step]
theorem includes_spec {T : Type}
    (coreconvertIntoTKeyPermSetInst : core.convert.Into T permission.KeyPermSet)
    (self : permission.KeyPermSet) (other : T) (o : permission.KeyPermSet)
    (h_into : coreconvertIntoTKeyPermSetInst.into other = ok o) :
    includes coreconvertIntoTKeyPermSetInst self other ⦃ (result : Bool) =>
      (result = true ↔ Includes self o) ∧
      (result = true ↔ ∀ i, i < 32 → HasBit o i → HasBit self i) ⦄ := by
  unfold includes
  step with Keystore2Verify.SpecStyle.of_eq_ok h_into as ⟨o', ho'⟩
  subst o'
  step*
  have hi : i = self &&& o := IScalar.val_eq_imp _ _ i_post
  subst hi
  have hinc : decide (self &&& o = o) = true ↔ Includes self o := by
    simp only [Includes, decide_eq_true_eq]
  exact ⟨hinc, hinc.trans (includes_iff_forall_hasBit self o)⟩

end keystore2.permission.KeyPermSet
