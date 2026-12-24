/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.LegacyBlob.BlobValueEq
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `PartialEq` of `keystore2::legacy_blob::Blob`

The derived `eq` of `Blob` never fails. It compares the flag bytes first: two blobs with
different flags are not equal, and two blobs with the same flags are equal exactly when their
values are.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.Blob.Insts.CoreCmpPartialEqBlob
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

/-- **Spec theorem for
`keystore2::legacy_blob::{impl core::cmp::PartialEq<keystore2::legacy_blob::Blob>
for keystore2::legacy_blob::Blob}::eq`**

exact: two blobs with different flags are not equal (`false`, looking at no value). Two blobs with
the same flags compare as their `BlobValue` payloads: different variants return `false`, and equal
non-`Decrypted` variants compare their fields for equality.
conditional: when both blobs have equal flags and `Decrypted` payloads, the comparison agrees with
`ZVecEqSpec view`. Hypothesis: `ZVecEqSpec view`, taken only when flags match and both payloads
are `Decrypted`. -/
@[step]
theorem eq_spec {α : Type} (self other : legacy_blob.Blob)
    (view : keystore2_crypto.zvec.ZVec → α)
    (h : self.flags = other.flags →
      ∀ a b, self.value = .Decrypted a → other.value = .Decrypted b → ZVecEqSpec view) :
    eq self other ⦃ (result : Bool) =>
      (self.flags ≠ other.flags → result = false) ∧
      (self.flags = other.flags →
        (blobValueIndex self.value ≠ blobValueIndex other.value → result = false) ∧
        (∀ a b, self.value = .Generic a → other.value = .Generic b →
          result = decide (a.val = b.val)) ∧
        (∀ a b, self.value = .Characteristics a → other.value = .Characteristics b →
          result = decide (a.val = b.val)) ∧
        (∀ iv tag data iv' tag' data', self.value = .EncryptedCharacteristics iv tag data →
          other.value = .EncryptedCharacteristics iv' tag' data' →
          result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val)) ∧
        (∀ a b, self.value = .CharacteristicsCache a → other.value = .CharacteristicsCache b →
          result = decide (a.val = b.val)) ∧
        (∀ iv tag data salt n iv' tag' data' salt' n',
          self.value = .PwEncrypted iv tag data salt n →
          other.value = .PwEncrypted iv' tag' data' salt' n' →
          result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val ∧
            salt.val = salt'.val ∧ n.val = n'.val)) ∧
        (∀ iv tag data iv' tag' data', self.value = .Encrypted iv tag data →
          other.value = .Encrypted iv' tag' data' →
          result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val)) ∧
        (∀ iv tag data iv' tag' data', self.value = .EncryptedGeneric iv tag data →
          other.value = .EncryptedGeneric iv' tag' data' →
          result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val)) ∧
        (∀ a b, self.value = .Decrypted a → other.value = .Decrypted b →
          (result = true ↔ view a = view b))) ⦄ := by
  unfold eq
  by_cases hf : self.flags = other.flags
  · have hite : (if self.flags = other.flags then
        legacy_blob.BlobValue.Insts.CoreCmpPartialEqBlobValue.eq self.value other.value
      else ok false) =
      legacy_blob.BlobValue.Insts.CoreCmpPartialEqBlobValue.eq self.value other.value :=
      by simp only [hf, ↓reduceIte]
    rw [hite]
    exact WP.spec_mono
      (legacy_blob.BlobValue.Insts.CoreCmpPartialEqBlobValue.eq_spec
        self.value other.value view (h hf))
      fun _ hr => ⟨fun hne => absurd hf hne, fun _ => hr⟩
  · have hite : (if self.flags = other.flags then
        legacy_blob.BlobValue.Insts.CoreCmpPartialEqBlobValue.eq self.value other.value
      else ok false) = ok false := by simp only [hf, ↓reduceIte]
    rw [hite, WP.spec_ok]
    exact ⟨fun _ => rfl, fun heq => absurd heq hf⟩

end keystore2.legacy_blob.Blob.Insts.CoreCmpPartialEqBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open legacy_blob.Blob.Insts renaming CoreCmpPartialEqBlob.eq → blobEq
open legacy_blob.BlobValue.Insts renaming CoreCmpPartialEqBlobValue.eq → blobValueEq

/-- exact: two blobs with the same flags are equal exactly when their values are: the result is
that of the comparison of the two values. -/
theorem blob_eq_flags_eq (a b : legacy_blob.Blob) (h : a.flags = b.flags) :
    blobEq a b = blobValueEq a.value b.value := by
  unfold blobEq
  simp only [h, ite_true]

end Keystore2Verify.LegacyBlob
