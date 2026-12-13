import Keystore2Verify.Specs.Defs.SuperKey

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
  sorry

end keystore2.super_key.SuperKeyIdentifier
