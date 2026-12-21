/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.KeyParameter
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `KeyParameterValue::eq`

The derived `PartialEq` of `KeyParameterValue` is `false` for values of different variants, and
for values of the same variant it compares the payloads. Each assumption about the equality of an
AIDL enum is taken only when both values hold that enum, because only that path compares them.

Source: "keystore2/src/key_parameter.rs"
-/

namespace keystore2.key_parameter.KeyParameterValue.Insts.CoreCmpPartialEqKeyParameterValue
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open Keystore2Verify Keystore2Verify.KeyParameter

private lemma byteListEq (xs ys : List Std.U8) (hlen : xs.length = ys.length) :
    (List.zip xs ys).allM
      (fun (x, y) => core.cmp.PartialEqU8.eq x y) = ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [pure_tc_eq]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have ht : xs.length = ys.length := by simpa using hlen
      by_cases h : x = y
      · subst y
        simp [pure_tc_eq, ih ys ht]
      · simp [pure_tc_eq, h]

private lemma byteVecEq (xs ys : alloc.vec.Vec Std.U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 xs ys =
      ok (decide (xs = ys)) := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  by_cases h : xs.val.length = ys.val.length
  · rw [ite_eq_left h, byteListEq xs.val ys.val h]
    simp only [alloc.vec.Vec.eq_iff]
  · have hne : xs ≠ ys := fun he => h (congrArg (fun v => v.val.length) he)
    simp only [ite_eq_right h, decide_eq_false hne]

@[local step] private theorem eqI32 (x y : Std.I32) :
    lift (core.cmp.impls.PartialEqI32.eq x y) ⦃ (r : Bool) => r = decide (x = y) ⦄ :=
  SpecStyle.spec_of_ok rfl rfl

@[local step] private theorem eqI64 (x y : Std.I64) :
    lift (core.cmp.impls.PartialEqI64.eq x y) ⦃ (r : Bool) => r = decide (x = y) ⦄ :=
  SpecStyle.spec_of_ok rfl rfl

private lemma discriminantValue (v : KeyParameterValue) :
    (read_discriminant v : Std.Isize).val = (v.ctorIdx : Int) := by
  cases v <;> simp only [read_discriminant, KeyParameterValue.read_discriminant,
    KeyParameterValue.ctorIdx] <;> apply Isize.ofInt_val_eq

set_option maxHeartbeats 3000000 in
-- Exhaustive case split over all 55+ constructors of `KeyParameterValue` in the same-variant branch
set_option maxRecDepth 2000 in
/-- **Spec theorem for
`keystore2::key_parameter::{impl core::cmp::PartialEq<keystore2::key_parameter::KeyParameterValue>
for keystore2::key_parameter::KeyParameterValue}::eq`**

`eq` never fails and is `true` exactly when the two values are equal. Two values with different
variants are not equal, and two values of the same variant without payload are equal. For the
variants with an `i32`, an `i64` or a `Vec<u8>` payload (`IsI32Ctor`, `IsI64Ctor`, `IsVecCtor` list
them) the values are equal exactly when the payloads are. For the variants that hold an AIDL enum
the values are equal exactly when the enum payloads are. Hypotheses: the assumption about the
traits of each AIDL enum (`KeyPurpose`, `Algorithm`, `BlockMode`, `Digest` for the `Digest` and
`RsaOaepMgfDigest` variants, `PaddingMode`, `EcCurve`, `MlDsaVariant`, `KeyOrigin`) and the
assumption about the equality of `HardwareAuthenticatorType`, each taken only when both values are
of the variant that holds it.
Intent: the derived `PartialEq` of `KeyParameterValue` (key_parameter.rs:825) and of the AIDL
enum (fvs-harness/binder/src/lib.rs:471), and the round-trip test
`key_parameter_serialization_test` (key_parameter/generated_key_parameter_tests.rs:91-100),
which compares parameters with `==`. -/
@[step]
theorem eq_spec (self other : KeyParameterValue)
    (hKeyPurpose : ∀ a b, self = .KeyPurpose a → other = .KeyPurpose b → KeyPurposeTraitsSpec)
    (hAlgorithm : ∀ a b, self = .Algorithm a → other = .Algorithm b → AlgorithmTraitsSpec)
    (hBlockMode : ∀ a b, self = .BlockMode a → other = .BlockMode b → BlockModeTraitsSpec)
    (hDigest : ∀ a b, self = .Digest a → other = .Digest b → DigestTraitsSpec)
    (hRsaOaepMgfDigest : ∀ a b, self = .RsaOaepMgfDigest a → other = .RsaOaepMgfDigest b →
      DigestTraitsSpec)
    (hPaddingMode : ∀ a b, self = .PaddingMode a → other = .PaddingMode b →
      PaddingModeTraitsSpec)
    (hEcCurve : ∀ a b, self = .EcCurve a → other = .EcCurve b → EcCurveTraitsSpec)
    (hMlDsaVariant : ∀ a b, self = .MlDsaVariant a → other = .MlDsaVariant b →
      MlDsaVariantTraitsSpec)
    (hHardwareAuthenticatorType : ∀ a b, self = .HardwareAuthenticatorType a →
      other = .HardwareAuthenticatorType b → DatabasePerboot.HardwareAuthenticatorTypeEqSpec)
    (hKeyOrigin : ∀ a b, self = .KeyOrigin a → other = .KeyOrigin b → KeyOriginTraitsSpec) :
    eq self other ⦃ (result : Bool) =>
      (result = true ↔ self = other) ⦄ := by
  by_cases hRank : self.ctorIdx = other.ctorIdx
  · have hDiscr : (read_discriminant self : Std.Isize) = read_discriminant other := by
      apply IScalar.val_eq_imp
      rw [discriminantValue, discriminantValue, hRank]
    cases self <;>
      (cases other <;> simp only [KeyParameterValue.ctorIdx, Nat.reduceEqDiff] at hRank)
    all_goals
      unfold eq
      rw [ite_eq_left hDiscr]
    all_goals
      first
      | (step*; all_goals simp [result_post])
      | (rename_i a b
         have := fun x y => SpecStyle.spec_iff_ok.mpr ((hKeyPurpose a b rfl rfl).1 x y)
         step*; simpa using result_post)
      | (rename_i a b
         have := fun x y => SpecStyle.spec_iff_ok.mpr ((hAlgorithm a b rfl rfl).1 x y)
         step*; simpa using result_post)
      | (rename_i a b
         have := fun x y => SpecStyle.spec_iff_ok.mpr ((hBlockMode a b rfl rfl).1 x y)
         step*; simpa using result_post)
      | (rename_i a b
         have := fun x y => SpecStyle.spec_iff_ok.mpr ((hDigest a b rfl rfl).1 x y)
         step*; simpa using result_post)
      | (rename_i a b
         have := fun x y => SpecStyle.spec_iff_ok.mpr ((hRsaOaepMgfDigest a b rfl rfl).1 x y)
         step*; simpa using result_post)
      | (rename_i a b
         have := fun x y => SpecStyle.spec_iff_ok.mpr ((hPaddingMode a b rfl rfl).1 x y)
         step*; simpa using result_post)
      | (rename_i a b
         have := fun x y => SpecStyle.spec_iff_ok.mpr ((hEcCurve a b rfl rfl).1 x y)
         step*; simpa using result_post)
      | (rename_i a b
         have := fun x y => SpecStyle.spec_iff_ok.mpr ((hMlDsaVariant a b rfl rfl).1 x y)
         step*; simpa using result_post)
      | (rename_i a b
         have := fun x y => SpecStyle.spec_iff_ok.mpr ((hKeyOrigin a b rfl rfl).1 x y)
         step*; simpa using result_post)
      | (rename_i a b
         have := fun x y => SpecStyle.spec_iff_ok.mpr (hHardwareAuthenticatorType a b rfl rfl x y)
         step*; simpa using result_post)
      | (have := fun x y => SpecStyle.spec_eq_iff_ok.mpr (byteVecEq x y)
         step*; simp [result_post])
  · have hDiscr : (read_discriminant self : Std.Isize) ≠ read_discriminant other := by
      intro he
      have hv := congrArg (fun i : Std.Isize => i.val) he
      rw [discriminantValue, discriminantValue] at hv
      exact hRank (by exact_mod_cast hv)
    have hne : self ≠ other := fun he => hRank (congrArg KeyParameterValue.ctorIdx he)
    unfold eq
    rw [ite_eq_right hDiscr]
    step*

end keystore2.key_parameter.KeyParameterValue.Insts.CoreCmpPartialEqKeyParameterValue
