import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.SpecStyle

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

set_option maxHeartbeats 4000000 in
/-- **Spec theorem for `keystore2::legacy_blob::{impl core::cmp::PartialEq<keystore2::legacy_blob::BlobValue> for keystore2::legacy_blob::BlobValue}::eq`**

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
  cases self <;> cases other <;> simp [read_discriminant, byteVecEq, blobValueIndex,
    alloc.vec.Vec.eq_iff]
  case Decrypted.Decrypted a b =>
    obtain ⟨r, hr, hiff⟩ := h a b rfl rfl a b
    rw [hr, Aeneas.Std.WP.spec_ok]
    exact hiff
  all_goals first
    | (intro a b ha hb; rw [← ha, ← hb])
    | (split_ifs <;> (try simp only [Std.lift]) <;>
        (rw [Aeneas.Std.WP.spec_ok]; intros; subst_vars;
          simp_all [UScalar.eq_equiv]))

end keystore2.legacy_blob.BlobValue.Insts.CoreCmpPartialEqBlobValue

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open legacy_blob.BlobValue.Insts renaming CoreCmpPartialEqBlobValue.eq → blobValueEq
open keystore2_crypto.zvec.ZVec.Insts renaming CoreCmpPartialEqZVec.eq → zvecEq

/-- exact: the comparison of two `Decrypted` values is the comparison of their secret vectors,
whatever it returns. The comparison of `ZVec` is an external function, so this statement says
nothing about its result. -/
theorem blob_value_eq_decrypted (a b : keystore2_crypto.zvec.ZVec) :
    blobValueEq (.Decrypted a) (.Decrypted b) = zvecEq a b := by
  unfold blobValueEq
  simp [legacy_blob.BlobValue.read_discriminant]

end Keystore2Verify.LegacyBlob
