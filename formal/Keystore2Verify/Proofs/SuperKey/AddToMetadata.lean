import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Proofs.Database.BlobMetaData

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

/-- **Spec theorem for `keystore2::super_key::{keystore2::super_key::SuperKeyIdentifier}::add_to_metadata`**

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
  unfold add_to_metadata
  cases self with
  | DatabaseId id =>
    obtain ⟨old, hm', hins_eq, hupd, -⟩ :=
      hins.2 metadata.data 0#i64 (database.BlobMetaEntry.EncryptedBy (database.EncryptedBy.KeyId id))
    have htag : database.BlobMetaEntry.db_tag
        (database.BlobMetaEntry.EncryptedBy (database.EncryptedBy.KeyId id)) = ok 0#i64 := by
      unfold database.BlobMetaEntry.db_tag database.BlobMetaData.EncryptedBy; rfl
    simp [database.BlobMetaData.add, htag, hins_eq]
    refine ⟨by simp [Keystore2Verify.Globals.NodupKeys], hins.1 hm', fun e => ?_⟩
    unfold Keystore2Verify.Globals.MapUpdate at hupd
    have := hupd.1 e
    simpa [List.mem_singleton] using this
  | BootLevel level =>
    obtain ⟨old, hm', hins_eq, hupd, -⟩ :=
      hins.2 metadata.data 6#i64 (database.BlobMetaEntry.MaxBootLevel (UScalar.hcast .I32 level))
    have hadd : ∀ (a b : Std.I64), a.val + 1 = b.val → a + 1#i64 = ok b := by
      intro a b hab
      have hspec := IScalar.add_spec (x := a) (y := 1#i64) (by scalar_tac) (by scalar_tac)
      cases h : a + 1#i64 with
      | ret z =>
        rw [h, WP.spec_ok] at hspec
        congr 1
        exact IScalar.val_eq_imp z b (by scalar_tac)
      | vis _ _ => simp [h] at hspec
      | div => simp [h] at hspec
    have htag : database.BlobMetaEntry.db_tag
        (database.BlobMetaEntry.MaxBootLevel (UScalar.hcast .I32 level)) = ok 6#i64 := by
      unfold database.BlobMetaEntry.db_tag database.BlobMetaData.MaxBootLevel
      unfold database.BlobMetaData.PublicKey database.BlobMetaData.KmUuid
      unfold database.BlobMetaData.AeadTag database.BlobMetaData.Iv database.BlobMetaData.Salt
      unfold database.BlobMetaData.EncryptedBy
      have h1 : 0#i64 + 1#i64 = ok 1#i64 := hadd 0#i64 1#i64 (by decide)
      have h2 : 1#i64 + 1#i64 = ok 2#i64 := hadd 1#i64 2#i64 (by decide)
      have h3 : 2#i64 + 1#i64 = ok 3#i64 := hadd 2#i64 3#i64 (by decide)
      have h4 : 3#i64 + 1#i64 = ok 4#i64 := hadd 3#i64 4#i64 (by decide)
      have h5 : 4#i64 + 1#i64 = ok 5#i64 := hadd 4#i64 5#i64 (by decide)
      have h6 : 5#i64 + 1#i64 = ok 6#i64 := hadd 5#i64 6#i64 (by decide)
      simp [h1, h2, h3, h4, h5, h6]
    simp [lift, database.BlobMetaData.add, htag, hins_eq]
    refine ⟨by simp [Keystore2Verify.Globals.NodupKeys], hins.1 hm', fun e => ?_⟩
    unfold Keystore2Verify.Globals.MapUpdate at hupd
    have := hupd.1 e
    simpa [List.mem_singleton] using this

end keystore2.super_key.SuperKeyIdentifier
