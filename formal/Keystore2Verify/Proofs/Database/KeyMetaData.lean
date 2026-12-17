import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Database.KeyMetaEntry

/-!
# Spec theorems for `KeyMetaData`

`KeyMetaData` is a map from the number of a `KeyMetaEntry` variant to the entry. The
statements cover `add`, the derived `default` and `eq`, and one getter per variant
(`creation_date`, `attestation_expiration_date`, `attestation_maced_public_key`,
`attestation_raw_pub_key`, `sec1_public_key`).

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeyMetaData.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Database

/-- **Spec theorem for `keystore2::database::{impl core::default::Default for keystore2::database::KeyMetaData}::default`**

conditional: `default` never fails and returns an empty map. Hypothesis: `HashMapDefaultSpec`
for the view `view`.
Premise `HasherSeeded`: the hasher seed of the thread is available. A missing seed is
`key_meta_data_default_seed_panics`.
Intent: the derived `Default` of the Rust type builds empty maps; Rust panics instead when the OS
gives no random seed, so the statement takes `HasherSeeded`. -/
@[step]
theorem default_spec (view : MetaView database.KeyMetaEntry)
    (hdef : HashMapDefaultSpec database.KeyMetaEntry view)
    (hseed : ExternalsMore.HasherSeeded) :
    default ⦃ (result : database.KeyMetaData) =>
      ∀ k, view result.data k = none ⦄ := by
  obtain ⟨hm, hhm, hempty⟩ := hdef.2 hseed
  unfold default
  simp [hhm]
  exact hempty

end keystore2.database.KeyMetaData.Insts.CoreDefaultDefault

namespace keystore2.database.KeyMetaData.Insts.CoreCmpPartialEqKeyMetaData
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

private lemma list_allM_u8_eq : ∀ (l1 l2 : List Std.U8), l1.length = l2.length →
    List.allM (fun (x : Std.U8 × Std.U8) => core.cmp.PartialEqU8.eq x.1 x.2) (List.zip l1 l2) =
      ok (decide (l1 = l2))
  | [], [], _ => by simp [pure]
  | a :: xs, b :: ys, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.zip_cons_cons, List.allM]
    by_cases hab : a = b
    · subst hab
      simp [list_allM_u8_eq xs ys hlen]
    · simp [hab, pure]
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

private lemma vecU8_eq_decide (a b : alloc.vec.Vec Std.U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  by_cases hlen : a.length = b.length
  · simp only [hlen, ↓reduceIte]
    have hval : a.val.length = b.val.length := by simpa [alloc.vec.Vec.length] using hlen
    rw [list_allM_u8_eq a.val b.val hval]
    congr 1
    simp [alloc.vec.Vec.eq_iff]
  · simp only [hlen, ↓reduceIte]
    have hne : a ≠ b := fun h => hlen (by rw [h])
    simp [hne]

private lemma keyMetaEntry_eq_iff (a b : database.KeyMetaEntry) :
    ∃ r, database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry.eq a b = ok r ∧
      (r = true ↔ a = b) := by
  cases a <;> cases b <;>
    simp [database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry.eq,
      database.KeyMetaEntry.read_discriminant,
      database.DateTime.Insts.CoreCmpPartialEqDateTime.eq, vecU8_eq_decide]

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialEq<keystore2::database::KeyMetaData> for keystore2::database::KeyMetaData}::eq`**

conditional: `eq` never fails. It returns `true` exactly when both maps have the same numbers,
with equal entries under each. Hypothesis: `HashMapEqSpec` for the view `view` and the derived
`eq` of the entries. -/
@[step]
theorem eq_spec (self other : database.KeyMetaData) (view : MetaView database.KeyMetaEntry)
    (heq : HashMapEqSpec view database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ ∀ k, (view self.data k = none ∧ view other.data k = none) ∨
        ∃ x y, view self.data k = some x ∧ view other.data k = some y ∧ x = y ⦄ := by
  have htot : ∀ a b, ∃ r,
      database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry.eq a b = ok r :=
    fun a b => let ⟨r, hr, _⟩ := keyMetaEntry_eq_iff a b; ⟨r, hr⟩
  obtain ⟨r, hr, hiff⟩ := heq htot self.data other.data
  unfold eq
  simp only [hr, WP.spec_ok]
  rw [hiff]
  constructor
  · intro h k
    rcases h k with hnone | ⟨x, y, hx, hy, hxy⟩
    · exact Or.inl hnone
    · obtain ⟨rb, hrb, hrb_iff⟩ := keyMetaEntry_eq_iff x y
      have hxy' : ok rb = ok true := hrb.symm.trans hxy
      exact Or.inr ⟨x, y, hx, hy, hrb_iff.mp (Result.ok_injective hxy')⟩
  · intro h k
    rcases h k with hnone | ⟨x, y, hx, hy, rfl⟩
    · exact Or.inl hnone
    · obtain ⟨rb, hrb, hrb_iff⟩ := keyMetaEntry_eq_iff x x
      have hrbt : rb = true := hrb_iff.mpr rfl
      exact Or.inr ⟨x, x, hx, hy, hrbt ▸ hrb⟩

end keystore2.database.KeyMetaData.Insts.CoreCmpPartialEqKeyMetaData

namespace keystore2.database.KeyMetaData
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

private lemma i64_add_eq (a b c : Std.I64) (h : a.val + b.val = c.val) : a + b = ok c := by
  have hs : (a + b) ⦃ r => r = c ⦄ := by
    step
    apply IScalar.val_eq_imp
    omega
  cases h_eq : a + b with
  | ret r =>
    rw [h_eq, WP.spec_ok] at hs
    rw [hs]
  | vis _ _ => simp [h_eq] at hs
  | div => simp [h_eq] at hs

private lemma tag1_eq : AttestationExpirationDate = ok 1#i64 := by
  unfold AttestationExpirationDate
  exact i64_add_eq 0#i64 1#i64 1#i64 (by decide)

private lemma tag2_eq : AttestationMacedPublicKey = ok 2#i64 := by
  unfold AttestationMacedPublicKey
  rw [i64_add_eq 0#i64 1#i64 1#i64 (by decide), bind_ok]
  exact i64_add_eq 1#i64 1#i64 2#i64 (by decide)

private lemma tag3_eq : AttestationRawPubKey = ok 3#i64 := by
  unfold AttestationRawPubKey
  rw [i64_add_eq 0#i64 1#i64 1#i64 (by decide), bind_ok,
      i64_add_eq 1#i64 1#i64 2#i64 (by decide), bind_ok]
  exact i64_add_eq 2#i64 1#i64 3#i64 (by decide)

private lemma tag4_eq : Sec1PublicKey = ok 4#i64 := by
  unfold Sec1PublicKey
  rw [i64_add_eq 0#i64 1#i64 1#i64 (by decide), bind_ok,
      i64_add_eq 1#i64 1#i64 2#i64 (by decide), bind_ok,
      i64_add_eq 2#i64 1#i64 3#i64 (by decide), bind_ok]
  exact i64_add_eq 3#i64 1#i64 4#i64 (by decide)

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyMetaData}::add`**

conditional: `add` never fails. The new map holds the entry under its number (the result of
`db_tag`), and every other number keeps its entry. An earlier entry of the same variant is
replaced. Hypothesis: `HashMapInsertSpec` (assumption about `HashMap::insert`) for the view
`view`. -/
@[step]
theorem add_spec (self : database.KeyMetaData) (entry : database.KeyMetaEntry)
    (view : MetaView database.KeyMetaEntry) (hins : HashMapInsertSpec view) :
    add self entry ⦃ (result : database.KeyMetaData) =>
      ∃ t, database.KeyMetaEntry.db_tag entry = ok t ∧ view result.data t = some entry ∧
        ∀ j, j ≠ t → view result.data j = view self.data j ⦄ := by
  have htag : ∃ t, database.KeyMetaEntry.db_tag entry = ok t := by
    cases entry
    · exact ⟨0#i64, by simp [database.KeyMetaEntry.db_tag, CreationDate]⟩
    · exact ⟨1#i64, by simp [database.KeyMetaEntry.db_tag, tag1_eq]⟩
    · exact ⟨2#i64, by simp [database.KeyMetaEntry.db_tag, tag2_eq]⟩
    · exact ⟨3#i64, by simp [database.KeyMetaEntry.db_tag, tag3_eq]⟩
    · exact ⟨4#i64, by simp [database.KeyMetaEntry.db_tag, tag4_eq]⟩
  obtain ⟨t, ht⟩ := htag
  obtain ⟨m', hm', hget_t, hget_other⟩ := hins self.data t entry
  unfold add
  simp [ht, hm']
  exact ⟨hget_t, fun j hj => hget_other j (fun h => hj (by rw [h]))⟩

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyMetaData}::creation_date`**

conditional: `creation_date` never fails. It returns `Some v` exactly when the number 0 holds the
entry `CreationDate v`, and `None` otherwise (no entry, or an entry of another variant). Hypothesis:
`HashMapGetSpec` (assumption about `HashMap::get`) for the view `view`. -/
@[step]
theorem creation_date_spec (self : database.KeyMetaData)
    (view : MetaView database.KeyMetaEntry) (hget : HashMapGetSpec view) :
    creation_date self ⦃ (result : Option database.DateTime) =>
      ∀ v, result = some v ↔ view self.data 0#i64 = some (.CreationDate v) ⦄ := by
  unfold creation_date
  simp only [CreationDate, hget self.data 0#i64, bind_ok]
  cases h : view self.data 0#i64 with
  | none => simp
  | some e => cases e <;> simp

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyMetaData}::attestation_expiration_date`**

conditional: `attestation_expiration_date` never fails. It returns `Some v` exactly when the number
1 holds the entry `AttestationExpirationDate v`, and `None` otherwise (no entry, or an entry of
another variant). Hypothesis: `HashMapGetSpec` (assumption about `HashMap::get`) for the view
`view`. -/
@[step]
theorem attestation_expiration_date_spec (self : database.KeyMetaData)
    (view : MetaView database.KeyMetaEntry) (hget : HashMapGetSpec view) :
    attestation_expiration_date self ⦃ (result : Option database.DateTime) =>
      ∀ v, result = some v ↔
        view self.data 1#i64 = some (.AttestationExpirationDate v) ⦄ := by
  unfold attestation_expiration_date
  simp only [tag1_eq, bind_ok, hget self.data 1#i64]
  cases h : view self.data 1#i64 with
  | none => simp
  | some e => cases e <;> simp

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyMetaData}::attestation_maced_public_key`**

conditional: `attestation_maced_public_key` never fails. It returns `Some v` exactly when the number
2 holds the entry `AttestationMacedPublicKey v`, and `None` otherwise (no entry, or an entry of
another variant). Hypothesis: `HashMapGetSpec` (assumption about `HashMap::get`) for the view
`view`. -/
@[step]
theorem attestation_maced_public_key_spec (self : database.KeyMetaData)
    (view : MetaView database.KeyMetaEntry) (hget : HashMapGetSpec view) :
    attestation_maced_public_key self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔
        view self.data 2#i64 = some (.AttestationMacedPublicKey v) ⦄ := by
  unfold attestation_maced_public_key
  simp only [tag2_eq, bind_ok, hget self.data 2#i64]
  cases h : view self.data 2#i64 with
  | none => simp
  | some e => cases e <;> simp

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyMetaData}::attestation_raw_pub_key`**

conditional: `attestation_raw_pub_key` never fails. It returns `Some v` exactly when the number 3
holds the entry `AttestationRawPubKey v`, and `None` otherwise (no entry, or an entry of another
variant). Hypothesis: `HashMapGetSpec` (assumption about `HashMap::get`) for the view `view`. -/
@[step]
theorem attestation_raw_pub_key_spec (self : database.KeyMetaData)
    (view : MetaView database.KeyMetaEntry) (hget : HashMapGetSpec view) :
    attestation_raw_pub_key self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 3#i64 = some (.AttestationRawPubKey v) ⦄ := by
  unfold attestation_raw_pub_key
  simp only [tag3_eq, bind_ok, hget self.data 3#i64]
  cases h : view self.data 3#i64 with
  | none => simp
  | some e => cases e <;> simp

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyMetaData}::sec1_public_key`**

conditional: `sec1_public_key` never fails. It returns `Some v` exactly when the number 4 holds the
entry `Sec1PublicKey v`, and `None` otherwise (no entry, or an entry of another variant).
Hypothesis: `HashMapGetSpec` (assumption about `HashMap::get`) for the view `view`. -/
@[step]
theorem sec1_public_key_spec (self : database.KeyMetaData)
    (view : MetaView database.KeyMetaEntry) (hget : HashMapGetSpec view) :
    sec1_public_key self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 4#i64 = some (.Sec1PublicKey v) ⦄ := by
  unfold sec1_public_key
  simp only [tag4_eq, bind_ok, hget self.data 4#i64]
  cases h : view self.data 4#i64 with
  | none => simp
  | some e => cases e <;> simp

end keystore2.database.KeyMetaData

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.KeyMetaData.Insts
open CoreDefaultDefault renaming default → keyMetaDataDefault

/-- conditional: entropy failure while initializing the metadata map propagates through the derived default.
Intent: database.rs:139-162, 210-238, 708 and std/src/hash/random.rs. -/
theorem key_meta_data_default_seed_panics
    (hmap : MetaMapSeedPanicSpec database.KeyMetaEntry)
    (hseed : std.hash.random.RandomState.Insts.CoreDefaultDefault.default = fail .panic) :
    keyMetaDataDefault = fail .panic := by
  unfold keyMetaDataDefault
  simp [hmap hseed]

end Keystore2Verify.Database
