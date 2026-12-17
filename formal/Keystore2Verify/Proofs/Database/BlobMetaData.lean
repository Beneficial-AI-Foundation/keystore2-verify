/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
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

/-- **Spec theorem for
`keystore2::database::{impl core::default::Default for
keystore2::database::BlobMetaData}::default`**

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
  have hhm := Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hdef.2 hseed)
  unfold default
  step*

end keystore2.database.BlobMetaData.Insts.CoreDefaultDefault

namespace keystore2.database.BlobMetaData.Insts.CoreCmpPartialEqBlobMetaData
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialEq<keystore2::database::BlobMetaData> for
keystore2::database::BlobMetaData}::eq`**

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
    obtain ⟨r, hr, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry.eq_spec a b)
    exact ⟨r, hr⟩
  have hiff : ∀ a b,
      database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry.eq a b = ok true ↔ a = b :=
    fun a b => by
      obtain ⟨r, hr, hri⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
        (database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry.eq_spec a b)
      rw [hr, Result.ok.injEq]
      exact hri
  have hhm := Keystore2Verify.SpecStyle.spec_iff_ok.mpr (heq htot self.data other.data)
  unfold eq
  step*
  rw [result_post]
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

@[local step]
private lemma salt_tag_spec : database.BlobMetaData.Salt ⦃ (r : Std.I64) => r = 1#i64 ⦄ := by
  unfold database.BlobMetaData.Salt
  step*

@[local step]
private lemma iv_tag_spec : database.BlobMetaData.Iv ⦃ (r : Std.I64) => r = 2#i64 ⦄ := by
  unfold database.BlobMetaData.Iv
  step*

@[local step]
private lemma aead_tag_spec' : database.BlobMetaData.AeadTag ⦃ (r : Std.I64) => r = 3#i64 ⦄ := by
  unfold database.BlobMetaData.AeadTag
  step*

@[local step]
private lemma km_uuid_tag_spec : database.BlobMetaData.KmUuid ⦃ (r : Std.I64) => r = 4#i64 ⦄ := by
  unfold database.BlobMetaData.KmUuid
  step*

@[local step]
private lemma public_key_tag_spec :
    database.BlobMetaData.PublicKey ⦃ (r : Std.I64) => r = 5#i64 ⦄ := by
  unfold database.BlobMetaData.PublicKey
  step*

@[local step]
private lemma max_boot_level_tag_spec :
    database.BlobMetaData.MaxBootLevel ⦃ (r : Std.I64) => r = 6#i64 ⦄ := by
  unfold database.BlobMetaData.MaxBootLevel
  step*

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
  have hins' : ∀ t,
      std.collections.hash.map.HashMap.insert core.cmp.EqI64
        I64.Insts.CoreHashHash
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
        self.data t entry
        ⦃ p => view p.2 t = some entry ∧ ∀ j, j ≠ t → view p.2 j = view self.data j ⦄ := fun t => by
    obtain ⟨m', hm', hget, hother⟩ := hins self.data t entry
    exact Keystore2Verify.SpecStyle.spec_of_ok hm' ⟨hget, hother⟩
  unfold add
  step with Keystore2Verify.StepAdapters.spec_with_eq
    (database.BlobMetaEntry.db_tag_spec entry) as ⟨t, ht, _⟩
  step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::BlobMetaData}::encrypted_by`**

conditional: `encrypted_by` never fails. It returns `Some v` exactly when the number 0 holds the
entry `EncryptedBy v`, and `None` otherwise (no entry, or an entry of another variant). Hypothesis:
`HashMapGetSpec` (assumption about `HashMap::get`) for the view `view`. -/
@[step]
theorem encrypted_by_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    encrypted_by self ⦃ (result : Option database.EncryptedBy) =>
      ∀ v, result = some v ↔ view self.data 0#i64 = some (.EncryptedBy v) ⦄ := by
  have hget' := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hget self.data 0#i64)
  unfold encrypted_by database.BlobMetaData.EncryptedBy
  step as ⟨o, ho⟩
  cases o with
  | none => step*
  | some bme => cases bme <;> step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::BlobMetaData}::salt`**

conditional: `salt` never fails. It returns `Some v` exactly when the number 1 holds the entry `Salt
v`, and `None` otherwise (no entry, or an entry of another variant). Hypothesis: `HashMapGetSpec`
(assumption about `HashMap::get`) for the view `view`. -/
@[step]
theorem salt_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    salt self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 1#i64 = some (.Salt v) ⦄ := by
  have hget' := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hget self.data 1#i64)
  unfold salt
  step; subst i_post
  step as ⟨o, ho⟩
  cases o with
  | none => step*
  | some bme => cases bme <;> step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::BlobMetaData}::iv`**

conditional: `iv` never fails. It returns `Some v` exactly when the number 2 holds the entry `Iv v`,
and `None` otherwise (no entry, or an entry of another variant). Hypothesis: `HashMapGetSpec`
(assumption about `HashMap::get`) for the view `view`. -/
@[step]
theorem iv_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    iv self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 2#i64 = some (.Iv v) ⦄ := by
  have hget' := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hget self.data 2#i64)
  unfold iv
  step; subst i_post
  step as ⟨o, ho⟩
  cases o with
  | none => step*
  | some bme => cases bme <;> step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::BlobMetaData}::aead_tag`**

conditional: `aead_tag` never fails. It returns `Some v` exactly when the number 3 holds the entry
`AeadTag v`, and `None` otherwise (no entry, or an entry of another variant). Hypothesis:
`HashMapGetSpec` (assumption about `HashMap::get`) for the view `view`. -/
@[step]
theorem aead_tag_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    aead_tag self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 3#i64 = some (.AeadTag v) ⦄ := by
  have hget' := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hget self.data 3#i64)
  unfold aead_tag
  step; subst i_post
  step as ⟨o, ho⟩
  cases o with
  | none => step*
  | some bme => cases bme <;> step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::BlobMetaData}::km_uuid`**

conditional: `km_uuid` never fails. It returns `Some v` exactly when the number 4 holds the entry
`KmUuid v`, and `None` otherwise (no entry, or an entry of another variant). Hypothesis:
`HashMapGetSpec` (assumption about `HashMap::get`) for the view `view`. -/
@[step]
theorem km_uuid_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    km_uuid self ⦃ (result : Option database.Uuid) =>
      ∀ v, result = some v ↔ view self.data 4#i64 = some (.KmUuid v) ⦄ := by
  have hget' := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hget self.data 4#i64)
  unfold km_uuid
  step; subst i_post
  step as ⟨o, ho⟩
  cases o with
  | none => step*
  | some bme => cases bme <;> step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::BlobMetaData}::public_key`**

conditional: `public_key` never fails. It returns `Some v` exactly when the number 5 holds the entry
`PublicKey v`, and `None` otherwise (no entry, or an entry of another variant). Hypothesis:
`HashMapGetSpec` (assumption about `HashMap::get`) for the view `view`. -/
@[step]
theorem public_key_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    public_key self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 5#i64 = some (.PublicKey v) ⦄ := by
  have hget' := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hget self.data 5#i64)
  unfold public_key
  step; subst i_post
  step as ⟨o, ho⟩
  cases o with
  | none => step*
  | some bme => cases bme <;> step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::BlobMetaData}::max_boot_level`**

conditional: `max_boot_level` never fails. It returns `Some v` exactly when the number 6 holds the
entry `MaxBootLevel v`, and `None` otherwise (no entry, or an entry of another variant). Hypothesis:
`HashMapGetSpec` (assumption about `HashMap::get`) for the view `view`. -/
@[step]
theorem max_boot_level_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    max_boot_level self ⦃ (result : Option Std.I32) =>
      ∀ v, result = some v ↔ view self.data 6#i64 = some (.MaxBootLevel v) ⦄ := by
  have hget' := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hget self.data 6#i64)
  unfold max_boot_level
  step; subst i_post
  step as ⟨o, ho⟩
  cases o with
  | none => step*
  | some bme => cases bme <;> step*

end keystore2.database.BlobMetaData

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.BlobMetaData.Insts
open CoreDefaultDefault renaming default → blobMetaDataDefault

/-- conditional: entropy failure while initializing the metadata map propagates through the
derived default.
Intent: database.rs:139-162, 210-238, 708 and std/src/hash/random.rs. -/
theorem blob_meta_data_default_seed_panics
    (hmap : MetaMapSeedPanicSpec database.BlobMetaEntry)
    (hseed : std.hash.random.RandomState.Insts.CoreDefaultDefault.default = fail .panic) :
    blobMetaDataDefault = fail .panic := by
  unfold blobMetaDataDefault
  simp [hmap hseed]

end Keystore2Verify.Database
