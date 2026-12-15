import Keystore2Verify.Specs.Defs.Database

/-!
# Spec theorems for `KeyEntry`

`KeyEntry` is a key as loaded from the database: its id, key blob with metadata,
certificates, KeyMint uuid, key parameters and key metadata. The statements cover the
derived `default`, the derived `eq` (one triple, `eq_spec`, whose result is the conjunction of its
checks in order), the accessors, and the `take_*` functions that move a field out.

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

end Keystore2Verify.Database

namespace keystore2.database.KeyEntry.Insts.CoreCmpPartialEqKeyEntry
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open database.KeyMetaData.Insts renaming CoreCmpPartialEqKeyMetaData.eq → keyMetaDataEq

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialEq<keystore2::database::KeyEntry> for keystore2::database::KeyEntry}::eq`**

conditional: `eq` never fails. In the derived implementation that was translated, it checks the
fields in this order and returns `false` at the first check that fails: the id, `pure_cert` (the
Rust source declares it last), the key blob with its blob metadata (`blobInfoEq`), the certificate,
the certificate chain, the KeyMint uuid, the key parameters (`keyParametersEq`) and the key metadata
(`keyMetaDataEq`). The result is the conjunction of the eight checks.
Hypotheses, each guarded by the earlier checks passing: `blobInfoEq` returns `b_blob`,
`OptionEqSpec` for byte vectors (assumption about `Option::eq`), `keyParametersEq` returns
`b_params`, and `keyMetaDataEq` returns `b_meta`.
Intent: the derived `PartialEq` at database.rs:708 returns `false` when the key blobs differ; the
test `test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) compares a loaded entry
with a key blob and blob metadata against the expected entry.
Intent: the derived `PartialEq` at database.rs:708 returns `false` when the key parameters differ;
the test `test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) compares a loaded
entry with key parameters against the expected entry.
Intent: when all other fields are equal, the derived `PartialEq` at database.rs:708 returns the
result of the comparison of the key metadata; the test
`test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) compares a loaded entry with
key metadata against the expected entry.
Intent: the test `test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) asserts
that a loaded entry with a key blob, blob metadata, parameters and key metadata equals the expected
entry; the derived `PartialEq` at database.rs:708 compares every field. -/
@[step]
theorem eq_spec (self other : database.KeyEntry) (b_blob b_params b_meta : Bool)
    (hbi : self.id = other.id → self.pure_cert = other.pure_cert →
      blobInfoEq self.key_blob_info other.key_blob_info = ok b_blob)
    (hoptC : self.id = other.id → self.pure_cert = other.pure_cert → b_blob = true →
      OptionEqSpec (core.cmp.PartialEqVec core.cmp.PartialEqU8))
    (hkp : self.id = other.id → self.pure_cert = other.pure_cert → b_blob = true →
      self.cert = other.cert → self.cert_chain = other.cert_chain →
      self.km_uuid = other.km_uuid →
      keyParametersEq self.parameters other.parameters = ok b_params)
    (hkm : self.id = other.id → self.pure_cert = other.pure_cert → b_blob = true →
      self.cert = other.cert → self.cert_chain = other.cert_chain →
      self.km_uuid = other.km_uuid → b_params = true →
      keyMetaDataEq self.metadata other.metadata = ok b_meta) :
    eq self other ⦃ (result : Bool) =>
      result = (decide (self.id = other.id) && decide (self.pure_cert = other.pure_cert) &&
        b_blob && decide (self.cert = other.cert) &&
        decide (self.cert_chain = other.cert_chain) && decide (self.km_uuid = other.km_uuid) &&
        b_params && b_meta) ⦄ := by
  sorry

end keystore2.database.KeyEntry.Insts.CoreCmpPartialEqKeyEntry
