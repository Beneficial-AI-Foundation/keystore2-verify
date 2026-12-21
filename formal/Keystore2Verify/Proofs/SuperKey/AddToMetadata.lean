/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Proofs.Database.BlobMetaData
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `SuperKeyIdentifier::add_to_metadata`

`add_to_metadata` records the identifier of a super key in the metadata of its database blob: a
database id is stored as the `EncryptedBy` entry (tag 0), and a boot level as the `MaxBootLevel`
entry (tag 6). The statement says which entry is set and that the other entries stay.

Source: "keystore2/src/super_key.rs"
-/

namespace keystore2.super_key.SuperKeyIdentifier
open Aeneas Aeneas.Std Result
open Keystore2Verify.SuperKey

/-- **Spec theorem for
`keystore2::super_key::{keystore2::super_key::SuperKeyIdentifier}::add_to_metadata`**

conditional: for `DatabaseId(id)`, the function returns the metadata with the entry at the tag 0
(`EncryptedBy`) set to `EncryptedBy(KeyId(id))`; every other entry is unchanged, and an
`EncryptedBy` entry that was there is replaced. For `BootLevel(level)`, the function returns the
metadata with the entry at the tag 6 (`MaxBootLevel`) set to `MaxBootLevel(level as i32)`; every
other entry is unchanged, and an `EncryptedBy` entry that was there is not removed. The cast
`usize as i32` keeps the low 32 bits: a level above `i32::MAX` is stored as its low 32 bits, and
the limit `MAX_MAX_BOOT_LEVEL` is not checked here. Hypothesis: the assumption for
`HashMap::insert` on the map, read through `ents`.
The metadata map has one entry per tag, so `MetaEntriesAre` fixes the entries up to their order.
Intent: the caller `encrypt_with_aes_super_key` (super_key.rs:622) returns this metadata with the
encrypted key, for the database blob; the database reads one value per tag
(database/utils.rs:225-228). -/
@[step]
theorem add_to_metadata_spec (ents : MetaEntries) (hins : MetaInsertSpec ents)
    (self : SuperKeyIdentifier) (metadata : database.BlobMetaData) :
    add_to_metadata self metadata ⦃ (result : database.BlobMetaData) =>
      (∀ id, self = .DatabaseId id → MetaEntriesAre ents metadata result
        [(0#i64, database.BlobMetaEntry.EncryptedBy (database.EncryptedBy.KeyId id))]) ∧
      (∀ level, self = .BootLevel level → MetaEntriesAre ents metadata result
        [(6#i64, database.BlobMetaEntry.MaxBootLevel (UScalar.hcast .I32 level))]) ⦄ := by
  have hins' : ∀ hm k v,
      std.collections.hash.map.HashMap.insert core.cmp.EqI64 I64.Insts.CoreHashHash
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher hm k v
        ⦃ p => Keystore2Verify.Globals.MapUpdate ents hm p.2 k v ⦄ := fun hm k v => by
    obtain ⟨old, hm', heq, hupd, -⟩ := hins.2 hm k v
    exact Keystore2Verify.SpecStyle.spec_of_ok heq hupd
  unfold add_to_metadata database.BlobMetaData.add
  cases self with
  | DatabaseId id =>
    step as ⟨i, hi⟩
    step as ⟨_, hm, hupd⟩
    have ht : i = 0#i64 := IScalar.val_eq_imp i 0#i64
      (by simpa [Keystore2Verify.Database.blobMetaEntryRank] using hi)
    subst ht
    refine ⟨fun _ h => ?_, fun _ h => nomatch h⟩
    cases h
    exact ⟨by simp [Keystore2Verify.Globals.NodupKeys], hins.1 hm,
      fun e => by simpa [List.mem_singleton] using hupd.1 e⟩
  | BootLevel level =>
    step as ⟨j, hj⟩
    subst hj
    step as ⟨i, hi⟩
    step as ⟨_, hm, hupd⟩
    have ht : i = 6#i64 := IScalar.val_eq_imp i 6#i64
      (by simpa [Keystore2Verify.Database.blobMetaEntryRank] using hi)
    subst ht
    refine ⟨fun _ h => (nomatch h), fun _ h => ?_⟩
    cases h
    exact ⟨by simp [Keystore2Verify.Globals.NodupKeys], hins.1 hm,
      fun e => by simpa [List.mem_singleton] using hupd.1 e⟩

end keystore2.super_key.SuperKeyIdentifier
