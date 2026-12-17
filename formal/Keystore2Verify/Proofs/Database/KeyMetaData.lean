/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.StepAdapters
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

/-- **Spec theorem for
`keystore2::database::{impl core::default::Default for
keystore2::database::KeyMetaData}::default`**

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
  have hhm := Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hdef.2 hseed)
  unfold default
  step*

end keystore2.database.KeyMetaData.Insts.CoreDefaultDefault

namespace keystore2.database.KeyMetaData.Insts.CoreCmpPartialEqKeyMetaData
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

private lemma keyMetaEntry_eq_iff (a b : database.KeyMetaEntry) :
    ∃ r, database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry.eq a b = ok r ∧
      (r = true ↔ a = b) :=
  Keystore2Verify.SpecStyle.spec_iff_ok.mp
    (database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry.eq_spec a b)

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialEq<keystore2::database::KeyMetaData> for
keystore2::database::KeyMetaData}::eq`**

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
  have hmap : hmEq database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry self.data other.data
      ⦃ r => r = true ↔ ∀ k, (view self.data k = none ∧ view other.data k = none) ∨
        ∃ a b, view self.data k = some a ∧ view other.data k = some b ∧
          database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry.eq a b = ok true ⦄ :=
    Keystore2Verify.SpecStyle.spec_iff_ok.mpr (heq htot self.data other.data)
  unfold eq
  step with hmap as ⟨r, hiff⟩
  rw [hiff]
  constructor
  · intro h k
    rcases h k with hnone | ⟨x, y, hx, hy, hxy⟩
    · exact Or.inl hnone
    · obtain ⟨rb, hrb, hrb_iff⟩ := keyMetaEntry_eq_iff x y
      exact Or.inr ⟨x, y, hx, hy, hrb_iff.mp (Result.ok_injective (hrb.symm.trans hxy))⟩
  · intro h k
    rcases h k with hnone | ⟨x, y, hx, hy, rfl⟩
    · exact Or.inl hnone
    · obtain ⟨rb, hrb, hrb_iff⟩ := keyMetaEntry_eq_iff x x
      exact Or.inr ⟨x, x, hx, hy, (hrb_iff.mpr rfl) ▸ hrb⟩

end keystore2.database.KeyMetaData.Insts.CoreCmpPartialEqKeyMetaData

namespace keystore2.database.KeyMetaData
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

@[local step]
private theorem hm_get_spec {view : MetaView database.KeyMetaEntry} (hget : HashMapGetSpec view)
    (m : I64Map database.KeyMetaEntry) (k : Std.I64) :
    hmGet m k ⦃ (o : Option database.KeyMetaEntry) => o = view m k ⦄ :=
  Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hget m k)

@[local step]
private theorem hm_insert_spec {view : MetaView database.KeyMetaEntry}
    (hins : HashMapInsertSpec view) (m : I64Map database.KeyMetaEntry) (k : Std.I64)
    (v : database.KeyMetaEntry) :
    hmInsert m k v ⦃ (p : Option database.KeyMetaEntry × I64Map database.KeyMetaEntry) =>
      view p.2 k = some v ∧ ∀ j, j ≠ k → view p.2 j = view m j ⦄ := by
  obtain ⟨m', hm', ht, hother⟩ := hins m k v
  exact Keystore2Verify.SpecStyle.spec_of_ok hm' ⟨ht, hother⟩

@[local step]
private theorem tag1_spec : AttestationExpirationDate ⦃ (t : Std.I64) => t = 1#i64 ⦄ := by
  unfold AttestationExpirationDate
  step*

@[local step]
private theorem tag2_spec : AttestationMacedPublicKey ⦃ (t : Std.I64) => t = 2#i64 ⦄ := by
  unfold AttestationMacedPublicKey
  step*

@[local step]
private theorem tag3_spec : AttestationRawPubKey ⦃ (t : Std.I64) => t = 3#i64 ⦄ := by
  unfold AttestationRawPubKey
  step*

@[local step]
private theorem tag4_spec : Sec1PublicKey ⦃ (t : Std.I64) => t = 4#i64 ⦄ := by
  unfold Sec1PublicKey
  step*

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
  unfold add
  step with Keystore2Verify.StepAdapters.spec_with_eq (database.KeyMetaEntry.db_tag_spec entry)
    as ⟨t, ht, _⟩
  step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyMetaData}::creation_date`**

conditional: `creation_date` never fails. It returns `Some v` exactly when the number 0 holds the
entry `CreationDate v`, and `None` otherwise (no entry, or an entry of another variant). Hypothesis:
`HashMapGetSpec` (assumption about `HashMap::get`) for the view `view`. -/
@[step]
theorem creation_date_spec (self : database.KeyMetaData)
    (view : MetaView database.KeyMetaEntry) (hget : HashMapGetSpec view) :
    creation_date self ⦃ (result : Option database.DateTime) =>
      ∀ v, result = some v ↔ view self.data 0#i64 = some (.CreationDate v) ⦄ := by
  unfold creation_date CreationDate
  step as ⟨o, ho⟩
  cases o with
  | none => step*
  | some e => cases e <;> step*

/-- **Spec theorem for
`keystore2::database::{keystore2::database::KeyMetaData}::attestation_expiration_date`**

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
  step as ⟨t, ht⟩
  subst ht
  step as ⟨o, ho⟩
  cases o with
  | none => step*
  | some e => cases e <;> step*

/-- **Spec theorem for
`keystore2::database::{keystore2::database::KeyMetaData}::attestation_maced_public_key`**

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
  step as ⟨t, ht⟩
  subst ht
  step as ⟨o, ho⟩
  cases o with
  | none => step*
  | some e => cases e <;> step*

/-- **Spec theorem for
`keystore2::database::{keystore2::database::KeyMetaData}::attestation_raw_pub_key`**

conditional: `attestation_raw_pub_key` never fails. It returns `Some v` exactly when the number 3
holds the entry `AttestationRawPubKey v`, and `None` otherwise (no entry, or an entry of another
variant). Hypothesis: `HashMapGetSpec` (assumption about `HashMap::get`) for the view `view`. -/
@[step]
theorem attestation_raw_pub_key_spec (self : database.KeyMetaData)
    (view : MetaView database.KeyMetaEntry) (hget : HashMapGetSpec view) :
    attestation_raw_pub_key self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 3#i64 = some (.AttestationRawPubKey v) ⦄ := by
  unfold attestation_raw_pub_key
  step as ⟨t, ht⟩
  subst ht
  step as ⟨o, ho⟩
  cases o with
  | none => step*
  | some e => cases e <;> step*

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
  step as ⟨t, ht⟩
  subst ht
  step as ⟨o, ho⟩
  cases o with
  | none => step*
  | some e => cases e <;> step*

end keystore2.database.KeyMetaData

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.KeyMetaData.Insts
open CoreDefaultDefault renaming default → keyMetaDataDefault

/-- conditional: entropy failure while initializing the metadata map propagates through the
derived default.
Intent: database.rs:139-162, 210-238, 708 and std/src/hash/random.rs. -/
theorem key_meta_data_default_seed_panics
    (hmap : MetaMapSeedPanicSpec database.KeyMetaEntry)
    (hseed : std.hash.random.RandomState.Insts.CoreDefaultDefault.default = fail .panic) :
    keyMetaDataDefault = fail .panic := by
  unfold keyMetaDataDefault
  simp [hmap hseed]

end Keystore2Verify.Database
