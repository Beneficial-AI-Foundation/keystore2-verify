import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Database.BlobMetaEntry

/-!
# Spec theorems for `BlobMetaData`

`BlobMetaData` is a map from the number of a `BlobMetaEntry` variant to the entry. The
statements cover `add`, the derived `default` and `eq`, and one getter per variant
(`encrypted_by`, `salt`, `iv`, `aead_tag`, `km_uuid`, `public_key`, `max_boot_level`).

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.BlobMetaData.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Database

/-- **Spec theorem for `keystore2::database::{impl core::default::Default for keystore2::database::BlobMetaData}::default`**

conditional: `default` never fails and returns an empty map. Hypothesis: `HashMapDefaultSpec`
for the view `view`.
Premise `HasherSeeded`: the hasher seed of the thread is available. A missing seed is
`blob_meta_data_default_seed_panics`.
Intent: the derived `Default` of the Rust type builds empty maps; Rust panics instead when the OS
gives no random seed, so the statement takes `HasherSeeded`. -/
@[step]
theorem default_spec (view : MetaView database.BlobMetaEntry)
    (hdef : HashMapDefaultSpec database.BlobMetaEntry view)
    (hseed : ExternalsMore.HasherSeeded) :
    default ⦃ (result : database.BlobMetaData) =>
      ∀ k, view result.data k = none ⦄ := by
  obtain ⟨hm, hhm, hempty⟩ := hdef.2 hseed
  unfold default
  simp [hhm, hempty]

end keystore2.database.BlobMetaData.Insts.CoreDefaultDefault

namespace keystore2.database.BlobMetaData.Insts.CoreCmpPartialEqBlobMetaData
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

private lemma allM_u8_eq (l1 l2 : List Std.U8) (hlen : l1.length = l2.length) :
    List.allM (fun (p : Std.U8 × Std.U8) => core.cmp.PartialEqU8.eq p.1 p.2) (List.zip l1 l2) =
      ok (decide (l1 = l2)) := by
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons _ _ => simp at hlen
  | cons a l1 ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b l2 =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.allM, core.cmp.impls.PartialEqU8.eq, bind_tc_ok]
      by_cases hab : a = b
      · subst hab; simp [ih l2 hlen]
      · simp [hab]; rfl

private lemma allM_u8_ne (l1 l2 : List Std.U8) (hlen : l1.length = l2.length) :
    List.allM (fun (x : Std.U8 × Std.U8) => do
        let b ← liftFun2 core.cmp.impls.PartialEqU8.ne x.1 x.2; ok (decide (¬ b = true)))
        (List.zip l1 l2) =
      ok (decide (l1 = l2)) := by
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons _ _ => simp at hlen
  | cons a l1 ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b l2 =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.allM]
      by_cases hab : a = b
      · subst hab
        have h1 : (do let b ← liftFun2 core.cmp.impls.PartialEqU8.ne a a; ok (decide (¬ b = true))) =
            ok true := by simp [liftFun2, core.cmp.impls.PartialEqU8.ne]
        rw [h1]
        simp only [bind_tc_ok, List.cons.injEq, true_and]
        exact ih l2 hlen
      · have h1 : (do let b ← liftFun2 core.cmp.impls.PartialEqU8.ne a b; ok (decide (¬ b = true))) =
            ok false := by simp [liftFun2, core.cmp.impls.PartialEqU8.ne, hab]
        rw [h1]
        simp only [bind_tc_ok, List.cons.injEq, hab, false_and, decide_false]
        rfl

private lemma listN_ext {α : Type} {n : Nat} {a b : Data.ListN.ListN α n}
    (h : a.toList = b.toList) : a = b := by
  induction a with
  | nil => cases b; rfl
  | cons x xs ih =>
    cases b with
    | cons y ys =>
      simp only [Data.ListN.ListN.toList, List.cons.injEq] at h
      obtain ⟨rfl, htail⟩ := h
      exact congrArg (Data.ListN.ListN.cons x) (ih htail)

private lemma bme_eq_ok (a b : database.BlobMetaEntry) :
    ∃ r, database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry.eq a b = ok r ∧
      (r = true ↔ a = b) := by
  unfold database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry.eq
  cases a <;> cases b <;>
    try (refine ⟨false, ?_⟩; simp [database.BlobMetaEntry.read_discriminant]; done)
  · rename_i x y
    unfold database.EncryptedBy.Insts.CoreCmpPartialEqEncryptedBy.eq
    cases x <;> cases y <;>
      simp [database.BlobMetaEntry.read_discriminant, database.EncryptedBy.read_discriminant,
        core.cmp.impls.PartialEqI64.eq, lift]
  · rename_i x y
    simp only [database.BlobMetaEntry.read_discriminant, ↓reduceIte,
      database.BlobMetaEntry.Salt.injEq, alloc.vec.partial_eq.PartialEqVec.eq]
    by_cases hlen : x.length = y.length
    · refine ⟨decide (x.val = y.val), by simp only [hlen, ↓reduceIte]; exact allM_u8_eq x.val y.val hlen, ?_⟩
      simp [alloc.vec.Vec.eq_iff]
    · refine ⟨false, by simp [hlen], ?_⟩
      simp only [Bool.false_eq_true, false_iff]; intro h; subst h; exact hlen rfl
  · rename_i x y
    simp only [database.BlobMetaEntry.read_discriminant, ↓reduceIte,
      database.BlobMetaEntry.Iv.injEq, alloc.vec.partial_eq.PartialEqVec.eq]
    by_cases hlen : x.length = y.length
    · refine ⟨decide (x.val = y.val), by simp only [hlen, ↓reduceIte]; exact allM_u8_eq x.val y.val hlen, ?_⟩
      simp [alloc.vec.Vec.eq_iff]
    · refine ⟨false, by simp [hlen], ?_⟩
      simp only [Bool.false_eq_true, false_iff]; intro h; subst h; exact hlen rfl
  · rename_i x y
    simp only [database.BlobMetaEntry.read_discriminant, ↓reduceIte,
      database.BlobMetaEntry.AeadTag.injEq, alloc.vec.partial_eq.PartialEqVec.eq]
    by_cases hlen : x.length = y.length
    · refine ⟨decide (x.val = y.val), by simp only [hlen, ↓reduceIte]; exact allM_u8_eq x.val y.val hlen, ?_⟩
      simp [alloc.vec.Vec.eq_iff]
    · refine ⟨false, by simp [hlen], ?_⟩
      simp only [Bool.false_eq_true, false_iff]; intro h; subst h; exact hlen rfl
  · rename_i x y
    simp only [database.BlobMetaEntry.read_discriminant, ↓reduceIte,
      database.BlobMetaEntry.KmUuid.injEq, database.Uuid.Insts.CoreCmpPartialEqUuid.eq,
      core.array.equality.PartialEqArray.eq]
    have hlen : x.length = y.length := by simp [x.property, y.property]
    refine ⟨decide (x.val = y.val), ?_, ?_⟩
    · simp only [hlen, ↓reduceIte]
      exact allM_u8_ne x.val y.val hlen
    · simp only [decide_eq_true_eq]
      exact ⟨fun h => by
          cases x; cases y; congr; exact listN_ext h,
        fun h => by rw [h]⟩
  · rename_i x y
    simp only [database.BlobMetaEntry.read_discriminant, ↓reduceIte,
      database.BlobMetaEntry.PublicKey.injEq, alloc.vec.partial_eq.PartialEqVec.eq]
    by_cases hlen : x.length = y.length
    · refine ⟨decide (x.val = y.val), by simp only [hlen, ↓reduceIte]; exact allM_u8_eq x.val y.val hlen, ?_⟩
      simp [alloc.vec.Vec.eq_iff]
    · refine ⟨false, by simp [hlen], ?_⟩
      simp only [Bool.false_eq_true, false_iff]; intro h; subst h; exact hlen rfl
  · rename_i x y
    simp [database.BlobMetaEntry.read_discriminant, core.cmp.impls.PartialEqI32.eq, lift]

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialEq<keystore2::database::BlobMetaData> for keystore2::database::BlobMetaData}::eq`**

conditional: `eq` never fails. It returns `true` exactly when both maps have the same numbers,
with equal entries under each. Hypothesis: `HashMapEqSpec` for the view `view` and the derived
`eq` of the entries. -/
@[step]
theorem eq_spec (self other : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (heq : HashMapEqSpec view database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ ∀ k, (view self.data k = none ∧ view other.data k = none) ∨
        ∃ x y, view self.data k = some x ∧ view other.data k = some y ∧ x = y ⦄ := by
  have htot : ∀ a b, ∃ r,
      database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry.eq a b = ok r := fun a b => by
    obtain ⟨r, hr, -⟩ := bme_eq_ok a b
    exact ⟨r, hr⟩
  have hiff : ∀ a b,
      database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry.eq a b = ok true ↔ a = b :=
    fun a b => by
      obtain ⟨r, hr, hri⟩ := bme_eq_ok a b
      rw [hr, Result.ok.injEq]
      exact hri
  obtain ⟨r, hr, hmap⟩ := heq htot self.data other.data
  unfold eq
  simp only [hr, WP.spec_ok]
  rw [hmap]
  constructor <;> intro h k
  · rcases h k with h1 | ⟨x, y, hx, hy, hxy⟩
    · exact Or.inl h1
    · exact Or.inr ⟨x, y, hx, hy, (hiff x y).mp hxy⟩
  · rcases h k with h1 | ⟨x, y, hx, hy, hxy⟩
    · exact Or.inl h1
    · exact Or.inr ⟨x, y, hx, hy, (hiff x y).mpr hxy⟩

end keystore2.database.BlobMetaData.Insts.CoreCmpPartialEqBlobMetaData

namespace keystore2.database.BlobMetaData
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

private lemma salt_tag_eq : database.BlobMetaData.Salt = ok 1#i64 :=
  Keystore2Verify.SpecStyle.spec_eq_iff_ok.mp (by unfold database.BlobMetaData.Salt; step*)

private lemma iv_tag_eq : database.BlobMetaData.Iv = ok 2#i64 :=
  Keystore2Verify.SpecStyle.spec_eq_iff_ok.mp (by unfold database.BlobMetaData.Iv; step*)

private lemma aead_tag_eq : database.BlobMetaData.AeadTag = ok 3#i64 :=
  Keystore2Verify.SpecStyle.spec_eq_iff_ok.mp (by unfold database.BlobMetaData.AeadTag; step*)

private lemma km_uuid_tag_eq : database.BlobMetaData.KmUuid = ok 4#i64 :=
  Keystore2Verify.SpecStyle.spec_eq_iff_ok.mp (by unfold database.BlobMetaData.KmUuid; step*)

private lemma public_key_tag_eq : database.BlobMetaData.PublicKey = ok 5#i64 :=
  Keystore2Verify.SpecStyle.spec_eq_iff_ok.mp (by unfold database.BlobMetaData.PublicKey; step*)

private lemma max_boot_level_tag_eq : database.BlobMetaData.MaxBootLevel = ok 6#i64 :=
  Keystore2Verify.SpecStyle.spec_eq_iff_ok.mp (by unfold database.BlobMetaData.MaxBootLevel; step*)

/-- **Spec theorem for `keystore2::database::{keystore2::database::BlobMetaData}::add`**

conditional: `add` never fails. The new map holds the entry under its number (the result of
`db_tag`), and every other number keeps its entry. An earlier entry of the same variant is
replaced. Hypothesis: `HashMapInsertSpec` (assumption about `HashMap::insert`) for the view
`view`. -/
@[step]
theorem add_spec (self : database.BlobMetaData) (entry : database.BlobMetaEntry)
    (view : MetaView database.BlobMetaEntry) (hins : HashMapInsertSpec view) :
    add self entry ⦃ (result : database.BlobMetaData) =>
      ∃ t, database.BlobMetaEntry.db_tag entry = ok t ∧ view result.data t = some entry ∧
        ∀ j, j ≠ t → view result.data j = view self.data j ⦄ := by
  have htag : ∃ t, database.BlobMetaEntry.db_tag entry = ok t := by
    cases entry
    · exact ⟨0#i64, by unfold database.BlobMetaEntry.db_tag database.BlobMetaData.EncryptedBy; rfl⟩
    · exact ⟨1#i64, by unfold database.BlobMetaEntry.db_tag; exact salt_tag_eq⟩
    · exact ⟨2#i64, by unfold database.BlobMetaEntry.db_tag; exact iv_tag_eq⟩
    · exact ⟨3#i64, by unfold database.BlobMetaEntry.db_tag; exact aead_tag_eq⟩
    · exact ⟨4#i64, by unfold database.BlobMetaEntry.db_tag; exact km_uuid_tag_eq⟩
    · exact ⟨5#i64, by unfold database.BlobMetaEntry.db_tag; exact public_key_tag_eq⟩
    · exact ⟨6#i64, by unfold database.BlobMetaEntry.db_tag; exact max_boot_level_tag_eq⟩
  obtain ⟨t, ht⟩ := htag
  obtain ⟨m', hm', hget, hother⟩ := hins self.data t entry
  unfold add
  simp only [ht, bind_ok, hm']
  exact Keystore2Verify.SpecStyle.spec_of_ok rfl ⟨t, rfl, hget, hother⟩

/-- **Spec theorem for `keystore2::database::{keystore2::database::BlobMetaData}::encrypted_by`**

conditional: `encrypted_by` never fails. It returns `Some v` exactly when the number 0 holds the
entry `EncryptedBy v`, and `None` otherwise (no entry, or an entry of another variant). Hypothesis:
`HashMapGetSpec` (assumption about `HashMap::get`) for the view `view`. -/
@[step]
theorem encrypted_by_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    encrypted_by self ⦃ (result : Option database.EncryptedBy) =>
      ∀ v, result = some v ↔ view self.data 0#i64 = some (.EncryptedBy v) ⦄ := by
  unfold encrypted_by
  simp only [database.BlobMetaData.EncryptedBy, hget self.data 0#i64, bind_ok]
  cases view self.data 0#i64 with
  | none => simp
  | some bme => cases bme <;> simp

/-- **Spec theorem for `keystore2::database::{keystore2::database::BlobMetaData}::salt`**

conditional: `salt` never fails. It returns `Some v` exactly when the number 1 holds the entry `Salt
v`, and `None` otherwise (no entry, or an entry of another variant). Hypothesis: `HashMapGetSpec`
(assumption about `HashMap::get`) for the view `view`. -/
@[step]
theorem salt_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    salt self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 1#i64 = some (.Salt v) ⦄ := by
  unfold salt
  simp only [salt_tag_eq, bind_ok, hget self.data 1#i64]
  cases view self.data 1#i64 with
  | none => simp
  | some bme => cases bme <;> simp

/-- **Spec theorem for `keystore2::database::{keystore2::database::BlobMetaData}::iv`**

conditional: `iv` never fails. It returns `Some v` exactly when the number 2 holds the entry `Iv v`,
and `None` otherwise (no entry, or an entry of another variant). Hypothesis: `HashMapGetSpec`
(assumption about `HashMap::get`) for the view `view`. -/
@[step]
theorem iv_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    iv self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 2#i64 = some (.Iv v) ⦄ := by
  unfold iv
  simp only [iv_tag_eq, bind_ok, hget self.data 2#i64]
  cases view self.data 2#i64 with
  | none => simp
  | some bme => cases bme <;> simp

/-- **Spec theorem for `keystore2::database::{keystore2::database::BlobMetaData}::aead_tag`**

conditional: `aead_tag` never fails. It returns `Some v` exactly when the number 3 holds the entry
`AeadTag v`, and `None` otherwise (no entry, or an entry of another variant). Hypothesis:
`HashMapGetSpec` (assumption about `HashMap::get`) for the view `view`. -/
@[step]
theorem aead_tag_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    aead_tag self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 3#i64 = some (.AeadTag v) ⦄ := by
  unfold aead_tag
  simp only [aead_tag_eq, bind_ok, hget self.data 3#i64]
  cases view self.data 3#i64 with
  | none => simp
  | some bme => cases bme <;> simp

/-- **Spec theorem for `keystore2::database::{keystore2::database::BlobMetaData}::km_uuid`**

conditional: `km_uuid` never fails. It returns `Some v` exactly when the number 4 holds the entry
`KmUuid v`, and `None` otherwise (no entry, or an entry of another variant). Hypothesis:
`HashMapGetSpec` (assumption about `HashMap::get`) for the view `view`. -/
@[step]
theorem km_uuid_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    km_uuid self ⦃ (result : Option database.Uuid) =>
      ∀ v, result = some v ↔ view self.data 4#i64 = some (.KmUuid v) ⦄ := by
  unfold km_uuid
  simp only [km_uuid_tag_eq, bind_ok, hget self.data 4#i64]
  cases view self.data 4#i64 with
  | none => simp
  | some bme => cases bme <;> simp

/-- **Spec theorem for `keystore2::database::{keystore2::database::BlobMetaData}::public_key`**

conditional: `public_key` never fails. It returns `Some v` exactly when the number 5 holds the entry
`PublicKey v`, and `None` otherwise (no entry, or an entry of another variant). Hypothesis:
`HashMapGetSpec` (assumption about `HashMap::get`) for the view `view`. -/
@[step]
theorem public_key_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    public_key self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 5#i64 = some (.PublicKey v) ⦄ := by
  unfold public_key
  simp only [public_key_tag_eq, bind_ok, hget self.data 5#i64]
  cases view self.data 5#i64 with
  | none => simp
  | some bme => cases bme <;> simp

/-- **Spec theorem for `keystore2::database::{keystore2::database::BlobMetaData}::max_boot_level`**

conditional: `max_boot_level` never fails. It returns `Some v` exactly when the number 6 holds the
entry `MaxBootLevel v`, and `None` otherwise (no entry, or an entry of another variant). Hypothesis:
`HashMapGetSpec` (assumption about `HashMap::get`) for the view `view`. -/
@[step]
theorem max_boot_level_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    max_boot_level self ⦃ (result : Option Std.I32) =>
      ∀ v, result = some v ↔ view self.data 6#i64 = some (.MaxBootLevel v) ⦄ := by
  unfold max_boot_level
  simp only [max_boot_level_tag_eq, bind_ok, hget self.data 6#i64]
  cases view self.data 6#i64 with
  | none => simp
  | some bme => cases bme <;> simp

end keystore2.database.BlobMetaData

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.BlobMetaData.Insts
open CoreDefaultDefault renaming default → blobMetaDataDefault

/-- conditional: entropy failure while initializing the metadata map propagates through the derived default.
Intent: database.rs:139-162, 210-238, 708 and std/src/hash/random.rs. -/
theorem blob_meta_data_default_seed_panics
    (hmap : MetaMapSeedPanicSpec database.BlobMetaEntry)
    (hseed : std.hash.random.RandomState.Insts.CoreDefaultDefault.default = fail .panic) :
    blobMetaDataDefault = fail .panic := by
  unfold blobMetaDataDefault
  simp [hmap hseed]

end Keystore2Verify.Database
