/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `PartialEq` of `keystore2::legacy_blob::BlobValue`

The derived `eq` of `BlobValue`. Two values of different variants are not equal. Two values of
the same variant are equal exactly when their fields are, in the order of the declaration;
the comparison of two `Decrypted` values is that of `ZVec`, an external function.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.BlobValue.Insts.CoreCmpPartialEqBlobValue
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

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

@[local step]
private theorem byteVecEq_spec (xs ys : alloc.vec.Vec Std.U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 xs ys
      ⦃ (r : Bool) => r = decide (xs.val = ys.val) ⦄ := by
  rw [byteVecEq, Aeneas.Std.WP.spec_ok]
  simp only [alloc.vec.Vec.eq_iff]

/-- **Spec theorem for
`keystore2::legacy_blob::{impl core::cmp::PartialEq<keystore2::legacy_blob::BlobValue>
for keystore2::legacy_blob::BlobValue}::eq`**

exact: two values of different variants are not equal. The comparison returns `false` and
looks at no field. Two values of the same variant other than `Decrypted` are equal exactly when
their fields are: the bytes of `Generic`, `Characteristics` and `CharacteristicsCache`; the `iv`,
`tag` and `data` of `EncryptedCharacteristics`, `Encrypted` and `EncryptedGeneric` (the Rust code
compares them in this order and stops at the first difference); the `iv`, `tag`, `data`, `salt`
and `key_size` of `PwEncrypted`.
conditional: two `Decrypted` values are equal exactly when the buffers and lengths of their
secret vectors are equal (`view`); equal secret bytes are not enough. Hypothesis: the assumption
about the comparison of `ZVec`, an external function (`ZVecEqSpec`), taken only when both values
are `Decrypted`, because only that path compares two `ZVec`. -/
@[step]
theorem eq_spec {α : Type} (self other : legacy_blob.BlobValue)
    (view : keystore2_crypto.zvec.ZVec → α)
    (h : ∀ a b, self = .Decrypted a → other = .Decrypted b → ZVecEqSpec view) :
    eq self other ⦃ (result : Bool) =>
      (blobValueIndex self ≠ blobValueIndex other → result = false) ∧
      (∀ a b, self = .Generic a → other = .Generic b →
        result = decide (a.val = b.val)) ∧
      (∀ a b, self = .Characteristics a → other = .Characteristics b →
        result = decide (a.val = b.val)) ∧
      (∀ iv tag data iv' tag' data', self = .EncryptedCharacteristics iv tag data →
        other = .EncryptedCharacteristics iv' tag' data' →
        result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val)) ∧
      (∀ a b, self = .CharacteristicsCache a → other = .CharacteristicsCache b →
        result = decide (a.val = b.val)) ∧
      (∀ iv tag data salt n iv' tag' data' salt' n', self = .PwEncrypted iv tag data salt n →
        other = .PwEncrypted iv' tag' data' salt' n' →
        result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val ∧
          salt.val = salt'.val ∧ n.val = n'.val)) ∧
      (∀ iv tag data iv' tag' data', self = .Encrypted iv tag data →
        other = .Encrypted iv' tag' data' →
        result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val)) ∧
      (∀ iv tag data iv' tag' data', self = .EncryptedGeneric iv tag data →
        other = .EncryptedGeneric iv' tag' data' →
        result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val)) ∧
      (∀ a b, self = .Decrypted a → other = .Decrypted b →
        (result = true ↔ view a = view b)) ⦄ := by
  unfold eq
  by_cases hdisc : read_discriminant self = read_discriminant other
  · simp only [hdisc, ↓reduceIte]
    cases self <;> cases other <;>
      try (simp only [read_discriminant] at hdisc; scalar_tac)
    · step*
      simp_all [blobValueIndex]
    · step*
      simp_all [blobValueIndex]
    · step* <;>
        (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (intros; simp_all [blobValueIndex]))
    · step*
      simp_all [blobValueIndex]
    · unfold core.cmp.impls.PartialEqUsize.eq Std.lift
      step* <;>
        (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (intros; simp_all [blobValueIndex, UScalar.eq_equiv]))
    · step* <;>
        (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (intros; simp_all [blobValueIndex]))
    · step* <;>
        (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (intros; simp_all [blobValueIndex]))
    · rename_i a b
      have := Keystore2Verify.SpecStyle.spec_iff_ok.mpr (h a b rfl rfl a b)
      step*
      simp_all [blobValueIndex]
  · simp only [hdisc, ↓reduceIte]
    step*
    refine ⟨fun _ => trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intros; subst_vars; exact absurd rfl hdisc)

end keystore2.legacy_blob.BlobValue.Insts.CoreCmpPartialEqBlobValue
