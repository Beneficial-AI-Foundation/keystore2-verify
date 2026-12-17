/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.SwKeyblobMore
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `keystore2::sw_keyblob::{impl PartialEq for KeyBlob}::eq`

The equality of two software key blobs compares the key material, then the hardware enforced
parameters, then the software enforced parameters.

Source: "keystore2/src/sw_keyblob.rs"
-/

namespace keystore2.sw_keyblob.KeyBlob.Insts.CoreCmpPartialEqKeyBlob
open Aeneas Aeneas.Std Result
open Keystore2Verify.SwKeyblob

private lemma list_allM_zip_eq {α : Type} (eqf : α → α → Result Bool)
    (heq : ∀ x y, ∃ r, eqf x y = ok r ∧ (r = true ↔ x = y)) :
    ∀ (l1 l2 : List α), l1.length = l2.length →
      ∃ b, List.allM (fun (x0, x1) => eqf x0 x1) (List.zip l1 l2) = ok b ∧ (b = true ↔ l1 = l2)
  | [], [], _ => ⟨true, rfl, by simp⟩
  | x :: xs, y :: ys, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    obtain ⟨r, hr, hreq⟩ := heq x y
    cases r with
    | false =>
      have hne : x ≠ y := fun h => by simp [h] at hreq
      refine ⟨false, ?_, by simp [hne]⟩
      simp only [List.zip_cons_cons, List.allM_cons, hr]
      erw [pure_bind]
      rfl
    | true =>
      have hxy : x = y := hreq.mp rfl
      subst hxy
      obtain ⟨b, hb, hbeq⟩ := list_allM_zip_eq eqf heq xs ys hlen
      refine ⟨b, ?_, by simp [hbeq]⟩
      simp only [List.zip_cons_cons, List.allM_cons, hr]
      erw [pure_bind]
      simpa using hb

private lemma vec_eq_spec {α : Type} (inst : core.cmp.PartialEq α α)
    (v0 v1 : alloc.vec.Vec α)
    (heq : v0.val.length = v1.val.length → 0 < v0.val.length →
      ∀ x y, ∃ r, inst.eq x y = ok r ∧ (r = true ↔ x = y)) :
    ∃ b, alloc.vec.partial_eq.PartialEqVec.eq inst v0 v1 = ok b ∧
      (b = true ↔ v0.val = v1.val) := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  by_cases hlen : v0.length = v1.length
  · simp only [hlen, ↓reduceIte]
    have hlen' : v0.val.length = v1.val.length := hlen
    by_cases hpos : 0 < v0.val.length
    · exact list_allM_zip_eq inst.eq (heq hlen' hpos) v0.val v1.val hlen'
    · have h0 : v0.val = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h1 : v1.val = [] := List.eq_nil_of_length_eq_zero (by omega)
      refine ⟨true, ?_, by simp [h0, h1]⟩
      simp only [h0, h1, List.zip_nil_left, List.allM_nil]
      rfl
  · refine ⟨false, ?_, ?_⟩
    · simp [hlen]
    · constructor
      · intro h; contradiction
      · intro hv; exact absurd (congrArg List.length hv) hlen

/-- **Spec theorem for
`keystore2::sw_keyblob::{impl core::cmp::PartialEq<keystore2::sw_keyblob::KeyBlob> for
keystore2::sw_keyblob::KeyBlob}::eq`**

`eq` never fails and is `true` exactly when the key material, the hardware enforced parameters
and the software enforced parameters are all equal. If the key material differs, the result is
`false` and, in the Rust source, the two parameter lists are not compared. The assumption
`KeyParameterEqSpec` (the equality of two `KeyParameter` values never fails and decides equality)
is taken only on the paths that compare two `KeyParameter` values: the key material is equal and
either the hardware enforced lists have the same positive length, or they are equal and the
software enforced lists have the same positive length. A vector comparison of lists of different
lengths, or of two empty lists, compares no element.
Intent: sw_keyblob.rs:207-215 (`#[derive(PartialEq, Eq)]` on `KeyBlob`): two blobs are equal
exactly when their three fields are equal. -/
@[step]
theorem eq_spec (self other : sw_keyblob.KeyBlob)
    (hEq : self.key_material.val = other.key_material.val →
      (self.hw_enforced.val.length = other.hw_enforced.val.length ∧
          0 < self.hw_enforced.val.length ∨
        self.hw_enforced.val = other.hw_enforced.val ∧
          self.sw_enforced.val.length = other.sw_enforced.val.length ∧
          0 < self.sw_enforced.val.length) →
      KeyParameterEqSpec) :
    eq self other ⦃ (result : Bool) =>
      (result = true ↔ self.key_material.val = other.key_material.val ∧
        self.hw_enforced.val = other.hw_enforced.val ∧
        self.sw_enforced.val = other.sw_enforced.val) ⦄ := by
  obtain ⟨b0, hb0, hb0_iff⟩ := vec_eq_spec core.cmp.PartialEqU8 self.key_material other.key_material
    (fun _ _ x y => ⟨decide (x = y), by simp, by simp⟩)
  unfold eq
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hb0 as ⟨x0, hx0⟩
  subst hx0
  cases x0 with
  | false =>
    have hne : self.key_material.val ≠ other.key_material.val := fun h => by simp [h] at hb0_iff
    simp [hne]
  | true =>
    have hkm : self.key_material.val = other.key_material.val := hb0_iff.mp rfl
    open android_hardware_security_keymint.aidl.android.hardware.security.keymint in
    obtain ⟨b1, hb1, hb1_iff⟩ := vec_eq_spec
      KeyParameter.KeyParameter.Insts.CoreCmpPartialEqKeyParameter
      self.hw_enforced other.hw_enforced
      (fun hlen hpos => hEq hkm (Or.inl ⟨hlen, hpos⟩))
    simp only [↓reduceIte]
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hb1 as ⟨x1, hx1⟩
    subst hx1
    cases x1 with
    | false =>
      have hne : self.hw_enforced.val ≠ other.hw_enforced.val := fun h => by simp [h] at hb1_iff
      simp [hne]
    | true =>
      have hhw : self.hw_enforced.val = other.hw_enforced.val := hb1_iff.mp rfl
      open android_hardware_security_keymint.aidl.android.hardware.security.keymint in
      obtain ⟨b2, hb2, hb2_iff⟩ := vec_eq_spec
        KeyParameter.KeyParameter.Insts.CoreCmpPartialEqKeyParameter
        self.sw_enforced other.sw_enforced
        (fun hlen hpos => hEq hkm (Or.inr ⟨hhw, hlen, hpos⟩))
      simp only [↓reduceIte]
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hb2 as ⟨x2, hx2⟩
      subst hx2
      simp [hkm, hhw, hb2_iff]

end keystore2.sw_keyblob.KeyBlob.Insts.CoreCmpPartialEqKeyBlob
