import Keystore2Verify.Specs.Defs.Database

/-!
# Spec theorems for `KeyEntry`

`KeyEntry` is a key as loaded from the database: its id, key blob with metadata,
certificates, KeyMint uuid, key parameters and key metadata. The statements cover the
derived `default` and `eq` (one statement per check that `eq` makes), the accessors, and the
`take_*` functions that move a field out.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeyEntry.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Database

/-- **Spec theorem for `keystore2::database::{impl core::default::Default for keystore2::database::KeyEntry}::default`**

conditional: `default` never fails. It returns the entry with id 0, no key blob, no
certificate, no certificate chain, the all-zero KeyMint uuid, no key parameters, empty metadata and
`pure_cert` false. Hypotheses: `OptionDefaultSpec` for the key blob and for the certificate,
`VecDefaultSpec` for the key parameters, and `HashMapDefaultSpec` for the view `view`
of the metadata map.
Premise `HasherSeeded`: the hasher seed of the thread is available. A missing seed is
`key_entry_default_seed_panics`.
Intent: the derived `Default` of the Rust type builds empty maps; Rust panics instead when the OS
gives no random seed, so the statement takes `HasherSeeded`. -/
@[step]
theorem default_spec (view : MetaView database.KeyMetaEntry)
    (hblob : OptionDefaultSpec (alloc.vec.Vec Std.U8 × database.BlobMetaData))
    (hcert : OptionDefaultSpec (alloc.vec.Vec Std.U8))
    (hparams : VecDefaultSpec key_parameter.KeyParameter)
    (hmap : HashMapDefaultSpec database.KeyMetaEntry view)
    (hseed : ExternalsMore.HasherSeeded) :
    default ⦃ (result : database.KeyEntry) =>
      result.id.val = 0 ∧ result.key_blob_info = none ∧ result.cert = none ∧
      result.cert_chain = none ∧ result.km_uuid.val = List.replicate 16 (0#u8) ∧
      result.parameters.val = [] ∧ (∀ k, view result.metadata.data k = none) ∧
      result.pure_cert = false ⦄ := by
  sorry

end keystore2.database.KeyEntry.Insts.CoreDefaultDefault

namespace keystore2.database.KeyEntry.impl
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::id`**

exact: `id` never fails and returns the `id` field. -/
@[step]
theorem id_spec (self : database.KeyEntry) :
    id self ⦃ (result : Std.I64) =>
      result = self.id ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::key_blob_info`**

exact: `key_blob_info` never fails and returns the `key_blob_info` field. -/
@[step]
theorem key_blob_info_spec (self : database.KeyEntry) :
    key_blob_info self ⦃ (result : Option (alloc.vec.Vec Std.U8 × database.BlobMetaData)) =>
      result = self.key_blob_info ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::cert`**

exact: `cert` never fails and returns the `cert` field. -/
@[step]
theorem cert_spec (self : database.KeyEntry) :
    cert self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      result = self.cert ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::km_uuid`**

exact: `km_uuid` never fails and returns the `km_uuid` field. -/
@[step]
theorem km_uuid_spec (self : database.KeyEntry) :
    km_uuid self ⦃ (result : database.Uuid) =>
      result = self.km_uuid ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::metadata`**

exact: `metadata` never fails and returns the `metadata` field. -/
@[step]
theorem metadata_spec (self : database.KeyEntry) :
    metadata self ⦃ (result : database.KeyMetaData) =>
      result = self.metadata ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::pure_cert`**

exact: `pure_cert` never fails and returns the `pure_cert` field. -/
@[step]
theorem pure_cert_spec (self : database.KeyEntry) :
    pure_cert self ⦃ (result : Bool) =>
      result = self.pure_cert ⦄ := by
  sorry

end keystore2.database.KeyEntry.impl

namespace keystore2.database.KeyEntry
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::take_key_blob_info`**

exact: `take_key_blob_info` never fails. It returns the key blob and leaves `None` in its
place. Nothing else changes. -/
@[step]
theorem take_key_blob_info_spec (self : database.KeyEntry) :
    take_key_blob_info self
      ⦃ (result : Option (alloc.vec.Vec Std.U8 × database.BlobMetaData) × database.KeyEntry) =>
      result = (self.key_blob_info, { self with key_blob_info := none }) ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::take_cert`**

exact: `take_cert` never fails. It returns the certificate and leaves `None` in its place.
Nothing else changes. -/
@[step]
theorem take_cert_spec (self : database.KeyEntry) :
    take_cert self ⦃ (result : Option (alloc.vec.Vec Std.U8) × database.KeyEntry) =>
      result = (self.cert, { self with cert := none }) ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::take_cert_chain`**

exact: `take_cert_chain` never fails. It returns the certificate chain and leaves `None` in
its place. Nothing else changes. -/
@[step]
theorem take_cert_chain_spec (self : database.KeyEntry) :
    take_cert_chain self ⦃ (result : Option (alloc.vec.Vec Std.U8) × database.KeyEntry) =>
      result = (self.cert_chain, { self with cert_chain := none }) ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::into_key_parameters`**

exact: `into_key_parameters` never fails and returns the `parameters` field. -/
@[step]
theorem into_key_parameters_spec (self : database.KeyEntry) :
    into_key_parameters self ⦃ (result : alloc.vec.Vec key_parameter.KeyParameter) =>
      result = self.parameters ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::is_attested`**

exact: `is_attested` never fails. It returns `true` exactly when the entry has a certificate
chain. -/
@[step]
theorem is_attested_spec (self : database.KeyEntry) :
    is_attested self ⦃ (result : Bool) =>
      result = self.cert_chain.isSome ⦄ := by
  sorry

end keystore2.database.KeyEntry

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.KeyEntry.Insts
open CoreDefaultDefault renaming default → keyEntryDefault
open CoreCmpPartialEqKeyEntry renaming eq → keyEntryEq
open database.BlobMetaData.Insts renaming CoreCmpPartialEqBlobMetaData → blobMetaDataEq
open database.KeyMetaData.Insts renaming CoreCmpPartialEqKeyMetaData.eq → keyMetaDataEq

/-- conditional: entropy failure while initializing the metadata map propagates through the derived default.
Intent: database.rs:139-162, 210-238, 708 and std/src/hash/random.rs. -/
theorem key_entry_default_seed_panics
    (hblob : OptionDefaultSpec (alloc.vec.Vec Std.U8 × database.BlobMetaData))
    (hcert : OptionDefaultSpec (alloc.vec.Vec Std.U8))
    (hparams : VecDefaultSpec key_parameter.KeyParameter)
    (hmap : MetaMapSeedPanicSpec database.KeyMetaEntry)
    (hseed : std.hash.random.RandomState.Insts.CoreDefaultDefault.default = fail .panic) :
    keyEntryDefault = fail .panic := by
  sorry

/-- exact: `eq` returns `false` when the ids differ, and when the ids are equal but `pure_cert`
differs. In the derived implementation that was translated, these two checks come first (the Rust
source declares `pure_cert` last), and the comparison of the other fields is not reached. -/
theorem key_entry_eq_id_pure (a b : database.KeyEntry) :
    (a.id ≠ b.id → keyEntryEq a b = ok false) ∧
    (a.id = b.id → a.pure_cert ≠ b.pure_cert → keyEntryEq a b = ok false) := by
  sorry

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialEq<keystore2::database::KeyEntry> for keystore2::database::KeyEntry}::eq`**

conditional: the comparison of the key blobs (`blobInfoEq`) is the third check. Hypotheses:
`id` and `pure_cert` are equal. If the comparison returns `false`, `eq` returns `false`.
Intent: the derived `PartialEq` at database.rs:708 returns `false` when the key blobs differ; the
test `test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) compares a loaded entry
with a key blob and blob metadata against the expected entry. -/
theorem key_entry_eq_blob (a b : database.KeyEntry) (hid : a.id = b.id)
    (hpure : a.pure_cert = b.pure_cert)
    (hbi : blobInfoEq a.key_blob_info b.key_blob_info = ok false) :
    keyEntryEq a b ⦃ (result : Bool) =>
      result = false ⦄ := by
  sorry

/-- conditional: the key blob check when a key blob is absent. If exactly one of the two entries
has a key blob, `eq` returns `false`. If neither has one, the comparison of the key blobs returns
`true`. Hypotheses: `id` and `pure_cert` are equal, and `OptionEqSpec` for the pair of a key blob
and its metadata (assumption about `Option::eq`). -/
theorem key_entry_eq_blob_absent (a b : database.KeyEntry) (hid : a.id = b.id)
    (hpure : a.pure_cert = b.pure_cert)
    (hopt : OptionEqSpec (Pair.Insts.CoreCmpPartialEqPair
      (core.cmp.PartialEqVec core.cmp.PartialEqU8) blobMetaDataEq)) :
    (a.key_blob_info.isSome ≠ b.key_blob_info.isSome → keyEntryEq a b = ok false) ∧
    (a.key_blob_info = none → b.key_blob_info = none →
      blobInfoEq a.key_blob_info b.key_blob_info = ok true) := by
  sorry

/-- conditional: the next checks compare the certificate, the certificate chain and the KeyMint
uuid. Each returns `false` from `eq` when its field differs and the earlier checks passed.
Hypotheses: `id` and `pure_cert` are equal, the comparison of the key blobs returned `true`, and
`OptionEqSpec` for byte vectors (assumption about `Option::eq`). -/
theorem key_entry_eq_certs (a b : database.KeyEntry) (hid : a.id = b.id)
    (hpure : a.pure_cert = b.pure_cert)
    (hkb : blobInfoEq a.key_blob_info b.key_blob_info = ok true)
    (hopt : OptionEqSpec (core.cmp.PartialEqVec core.cmp.PartialEqU8)) :
    (a.cert ≠ b.cert → keyEntryEq a b = ok false) ∧
    (a.cert = b.cert → a.cert_chain ≠ b.cert_chain → keyEntryEq a b = ok false) ∧
    (a.cert = b.cert → a.cert_chain = b.cert_chain → a.km_uuid ≠ b.km_uuid →
      keyEntryEq a b = ok false) := by
  sorry

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialEq<keystore2::database::KeyEntry> for keystore2::database::KeyEntry}::eq`**

conditional: the comparison of the key parameters (`keyParametersEq`) follows. If it returns
`false`, `eq` returns `false`. Hypotheses:
the earlier fields are equal (`id`, `pure_cert`, key blob by `blobInfoEq`, certificate,
certificate chain, uuid), and `OptionEqSpec` for byte vectors.
Intent: the derived `PartialEq` at database.rs:708 returns `false` when the key parameters differ;
the test `test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) compares a loaded
entry with key parameters against the expected entry. -/
theorem key_entry_eq_parameters (a b : database.KeyEntry) (hid : a.id = b.id)
    (hpure : a.pure_cert = b.pure_cert)
    (hkb : blobInfoEq a.key_blob_info b.key_blob_info = ok true)
    (hopt : OptionEqSpec (core.cmp.PartialEqVec core.cmp.PartialEqU8))
    (hcert : a.cert = b.cert) (hchain : a.cert_chain = b.cert_chain)
    (huuid : a.km_uuid = b.km_uuid)
    (hkp : keyParametersEq a.parameters b.parameters = ok false) :
    keyEntryEq a b ⦃ (result : Bool) =>
      result = false ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialEq<keystore2::database::KeyEntry> for keystore2::database::KeyEntry}::eq`**

conditional: the comparison of the metadata is the last check, and its result is the result of
`eq`. Hypotheses: the earlier fields are equal
(as for `key_entry_eq_parameters`), the comparison of the key parameters returned `true`, and
`OptionEqSpec` for byte vectors.
Intent: when all other fields are equal, the derived `PartialEq` at database.rs:708 returns the
result of the comparison of the key metadata; the test
`test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) compares a loaded entry with
key metadata against the expected entry. -/
theorem key_entry_eq_metadata (a b : database.KeyEntry) (hid : a.id = b.id)
    (hpure : a.pure_cert = b.pure_cert)
    (hkb : blobInfoEq a.key_blob_info b.key_blob_info = ok true)
    (hopt : OptionEqSpec (core.cmp.PartialEqVec core.cmp.PartialEqU8))
    (hcert : a.cert = b.cert) (hchain : a.cert_chain = b.cert_chain)
    (huuid : a.km_uuid = b.km_uuid)
    (hp : keyParametersEq a.parameters b.parameters = ok true)
    (m : Bool) (hm : keyMetaDataEq a.metadata b.metadata = ok m) :
    keyEntryEq a b ⦃ (result : Bool) =>
      result = m ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialEq<keystore2::database::KeyEntry> for keystore2::database::KeyEntry}::eq`**

conditional: the derived `eq` of `KeyEntry` never fails, and it returns `true` exactly when the
two entries have the same id, `pure_cert` flag, key blob bytes with blob metadata that hold the same
entries (or both no key blob), certificate, certificate chain, KeyMint uuid and key parameters (in
order, with their security levels), and key metadata that hold the same entries. Observations:
`viewK` and `viewB`, the entries of the key and blob metadata maps. Hypotheses: `HashMapEqSpec` for
both maps, `BlobInfoPairEqSpec`, `OptionEqSpec` for the key blob and for the certificates, and the premise
`hkp` that the derived `eq` of `KeyParameter` decides equality (stated with the key parameter
statements, not proved here).
Intent: the test `test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) asserts
that a loaded entry with a key blob, blob metadata, parameters and key metadata equals the expected
entry; the derived `PartialEq` at database.rs:708 compares every field. -/
theorem key_entry_eq (viewK : MetaView database.KeyMetaEntry)
    (viewB : MetaView database.BlobMetaEntry)
    (hk : HashMapEqSpec viewK database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry)
    (hb : HashMapEqSpec viewB database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry)
    (hpair : ExternalsMore.BlobInfoPairEqSpec)
    (hoptB : OptionEqSpec (Pair.Insts.CoreCmpPartialEqPair
      (core.cmp.PartialEqVec core.cmp.PartialEqU8) blobMetaDataEq))
    (hoptC : OptionEqSpec (core.cmp.PartialEqVec core.cmp.PartialEqU8))
    (hkp : ∀ x y : key_parameter.KeyParameter, ∃ r,
      key_parameter.KeyParameter.Insts.CoreCmpPartialEqKeyParameter.eq x y = ok r ∧
        (r = true ↔ x = y))
    (a b : database.KeyEntry) :
    keyEntryEq a b ⦃ (result : Bool) =>
      result = true ↔ a.id = b.id ∧ a.pure_cert = b.pure_cert ∧
        blobInfoEqv viewB a.key_blob_info b.key_blob_info ∧ a.cert = b.cert ∧
        a.cert_chain = b.cert_chain ∧ a.km_uuid = b.km_uuid ∧ a.parameters = b.parameters ∧
        metaEqv viewK a.metadata.data b.metadata.data ⦄ := by
  sorry

end Keystore2Verify.Database
