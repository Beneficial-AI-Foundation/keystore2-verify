/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.KeyParameter
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `KeyParameterValue::cmp`

The derived `Ord` of `KeyParameterValue` orders two values by the order of their variants in the
Rust enum, and two values of the same variant by their payloads. Each assumption about the order
of a payload type is taken only when both values hold that type, because only that path compares
them.

Source: "keystore2/src/key_parameter.rs"
-/

namespace keystore2.key_parameter.KeyParameterValue.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open Keystore2Verify Keystore2Verify.KeyParameter

@[local step] private theorem cmpIsize (x y : Std.Isize) :
    lift (core.cmp.impls.OrdIsize.cmp x y) ⦃ (o : Ordering) => o = compare x.val y.val ⦄ :=
  SpecStyle.spec_of_ok rfl rfl

@[local step] private theorem cmpI32 (x y : Std.I32) :
    lift (core.cmp.impls.OrdI32.cmp x y) ⦃ (o : Ordering) => o = compare x.val y.val ⦄ :=
  SpecStyle.spec_of_ok rfl rfl

@[local step] private theorem cmpI64 (x y : Std.I64) :
    lift (core.cmp.impls.OrdI64.cmp x y) ⦃ (o : Ordering) => o = compare x.val y.val ⦄ :=
  SpecStyle.spec_of_ok rfl rfl

private lemma discriminantValue (v : KeyParameterValue) :
    (read_discriminant v : Std.Isize).val = (v.ctorIdx : Int) := by
  cases v <;> simp only [read_discriminant, KeyParameterValue.read_discriminant,
    KeyParameterValue.ctorIdx] <;> apply Isize.ofInt_val_eq

private lemma differentRank (self other : KeyParameterValue)
    (hRank : self.ctorIdx ≠ other.ctorIdx) (result : Ordering) :
    (IsUnitValue self → self.ctorIdx = other.ctorIdx → result = Ordering.eq) ∧
    (∀ c x y, IsI32Ctor c → self = c x → other = c y → result = compare x.val y.val) ∧
    (∀ c x y, IsI64Ctor c → self = c x → other = c y → result = compare x.val y.val) ∧
    (∀ c x y, IsVecCtor c → self = c x → other = c y →
      result = Database.lexCmp x.val y.val) ∧
    KeyParameterEnumCmp self other result := by
  unfold KeyParameterEnumCmp
  refine ⟨fun _ h => (hRank h).elim, ?_, ?_, ?_, ?_⟩
  · intro c x y hc hx hy
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      subst self <;> subst other <;> exact (hRank rfl).elim
  · intro c x y hc hx hy
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      subst self <;> subst other <;> exact (hRank rfl).elim
  · intro c x y hc hx hy
    rcases hc with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      subst self <;> subst other <;> exact (hRank rfl).elim
  · repeat' apply And.intro
    all_goals
      intro a b ha hb
      subst self
      subst other
      exact (hRank rfl).elim

set_option maxHeartbeats 6000000 in
-- Exhaustive case split over all 55+ constructors of `KeyParameterValue` in the same-variant branch
set_option maxRecDepth 2000 in
/-- **Spec theorem for
`keystore2::key_parameter::{impl core::cmp::Ord for
keystore2::key_parameter::KeyParameterValue}::cmp`**

`cmp` never fails. A value of an earlier variant is less than a value of a later one, and a value
of a later variant is greater than a value of an earlier one; the order of the variants is the
order of the Rust enum. Two values of the same variant without payload are equal in the order. Two
values of the same variant with a `i32` or a `i64` payload (`IsI32Ctor`, `IsI64Ctor`) are ordered
as the numbers are. Two values of the same variant with a `Vec<u8>` payload (`IsVecCtor`) are
ordered by the lexicographic order of the bytes, a proper prefix first. Two values of the same
variant that hold an AIDL enum are ordered by the signed order of their payloads. Hypotheses: the
assumption about the `Ord` of `Vec<u8>`, taken only when both values are of the same variant with
a `Vec<u8>` payload; the assumption about the traits of each AIDL enum (`KeyPurpose`, `Algorithm`,
`BlockMode`, `Digest` for the `Digest` and `RsaOaepMgfDigest` variants, `PaddingMode`, `EcCurve`,
`MlDsaVariant`, `HardwareAuthenticatorType`, `KeyOrigin`), each taken only when both values are of
the variant that holds it.
Intent: the derived `Ord` of `KeyParameterValue` (key_parameter.rs:825), of the AIDL enum
(fvs-harness/binder/src/lib.rs:471), which orders by the backing `i32`, and the `Ord` of `Vec`
(`alloc/src/vec/mod.rs`, lexicographic). -/
@[step]
theorem cmp_spec (self other : KeyParameterValue)
    (hVec : ∀ c x y, IsVecCtor c → self = c x → other = c y → Database.VecU8CmpSpec)
    (hEnum : KeyParameterEnumCmpContract self other) :
    cmp self other ⦃ (result : Ordering) =>
      (self.ctorIdx < other.ctorIdx → result = Ordering.lt) ∧
      (other.ctorIdx < self.ctorIdx → result = Ordering.gt) ∧
      (IsUnitValue self → self.ctorIdx = other.ctorIdx → result = Ordering.eq) ∧
      (∀ c x y, IsI32Ctor c → self = c x → other = c y → result = compare x.val y.val) ∧
      (∀ c x y, IsI64Ctor c → self = c x → other = c y → result = compare x.val y.val) ∧
      (∀ c x y, IsVecCtor c → self = c x → other = c y →
        result = Database.lexCmp x.val y.val) ∧
      KeyParameterEnumCmp self other result ⦄ := by
  rcases Nat.lt_trichotomy self.ctorIdx other.ctorIdx with hlt | hRank | hgt
  · have hc : compare (self.ctorIdx : Int) (other.ctorIdx : Int) = Ordering.lt :=
      Int.compare_eq_lt.mpr (by exact_mod_cast hlt)
    unfold cmp
    step as ⟨o, ho⟩
    rw [discriminantValue, discriminantValue, hc] at ho
    subst ho
    step*
    exact ⟨fun _ => trivial, fun h => (Nat.lt_asymm hlt h).elim,
      differentRank self other (Nat.ne_of_lt hlt) Ordering.lt⟩
  · have hc : compare (self.ctorIdx : Int) (other.ctorIdx : Int) = Ordering.eq :=
      Int.compare_eq_eq.mpr (congrArg Int.ofNat hRank)
    obtain ⟨hp, ha, hb, hd, hm, hpad, he, hml, hh, hk⟩ := hEnum
    cases self <;>
      (cases other <;> simp only [KeyParameterValue.ctorIdx, Nat.reduceEqDiff] at hRank)
    all_goals
      unfold cmp
      step as ⟨o, ho⟩
      simp only [discriminantValue, hc] at ho
      subst ho
      dsimp only
    all_goals first
      | (rename_i a b
         have := fun x y => SpecStyle.spec_iff_ok.mpr
           (hVec _ a b (by simp [IsVecCtor]) rfl rfl x y)
         step*)
      | (rename_i a b
         have := fun x y => SpecStyle.spec_eq_iff_ok.mpr ((hp a b rfl rfl).2.2 x y)
         step*)
      | (rename_i a b
         have := fun x y => SpecStyle.spec_eq_iff_ok.mpr ((ha a b rfl rfl).2.2 x y)
         step*)
      | (rename_i a b
         have := fun x y => SpecStyle.spec_eq_iff_ok.mpr ((hb a b rfl rfl).2.2 x y)
         step*)
      | (rename_i a b
         have := fun x y => SpecStyle.spec_eq_iff_ok.mpr ((hd a b rfl rfl).2.2 x y)
         step*)
      | (rename_i a b
         have := fun x y => SpecStyle.spec_eq_iff_ok.mpr ((hm a b rfl rfl).2.2 x y)
         step*)
      | (rename_i a b
         have := fun x y => SpecStyle.spec_eq_iff_ok.mpr ((hpad a b rfl rfl).2.2 x y)
         step*)
      | (rename_i a b
         have := fun x y => SpecStyle.spec_eq_iff_ok.mpr ((he a b rfl rfl).2.2 x y)
         step*)
      | (rename_i a b
         have := fun x y => SpecStyle.spec_eq_iff_ok.mpr ((hml a b rfl rfl).2.2 x y)
         step*)
      | (rename_i a b
         have := fun x y => SpecStyle.spec_eq_iff_ok.mpr ((hk a b rfl rfl).2.2 x y)
         step*)
      | (rename_i a b
         have := fun x y => SpecStyle.spec_eq_iff_ok.mpr ((hh a b rfl rfl).2 x y)
         step*)
      | step*
    all_goals
      subst_vars
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        exact (Nat.lt_irrefl _ h).elim
      · intro h
        exact (Nat.lt_irrefl _ h).elim
      · intro hu
        first | trivial | (intro _; simp [IsUnitValue] at hu)
      · intro c x y hx hs ho
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl
        all_goals cases hs
        all_goals cases ho
        all_goals rfl
      · intro c x y hx hs ho
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals cases hs
        all_goals cases ho
        all_goals rfl
      · intro c x y hx hs ho
        rcases hx with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals cases hs
        all_goals cases ho
        all_goals rfl
      · unfold KeyParameterEnumCmp
        repeat' apply And.intro
        all_goals intro a b ha hb
        all_goals cases ha
        all_goals cases hb
        all_goals rfl
  · have hc : compare (self.ctorIdx : Int) (other.ctorIdx : Int) = Ordering.gt :=
      Int.compare_eq_gt.mpr (by exact_mod_cast hgt)
    unfold cmp
    step as ⟨o, ho⟩
    rw [discriminantValue, discriminantValue, hc] at ho
    subst ho
    step*
    exact ⟨fun h => (Nat.lt_asymm hgt h).elim, fun _ => trivial,
      differentRank self other (Nat.ne_of_gt hgt) Ordering.gt⟩

end keystore2.key_parameter.KeyParameterValue.Insts.CoreCmpOrd
