import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Database.Uuid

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
  unfold OptionDefaultSpec OptionDefaultAssumption Globals.OptionDefaultAssumption at hblob hcert
  obtain ⟨v, hv, hv_empty⟩ := hparams
  obtain ⟨hm, hhm, hm_empty⟩ := hmap.2 hseed
  unfold default
  simp [hblob, hcert, database.Uuid.Insts.CoreDefaultDefault.default,
    core.default.DefaultArray.default, Array.repeat, hv,
    database.KeyMetaData.Insts.CoreDefaultDefault.default, hhm,
    core.default.DefaultBool.default, core.default.DefaultI64.default,
    hv_empty, hm_empty]
  exact ⟨rfl, rfl⟩

end keystore2.database.KeyEntry.Insts.CoreDefaultDefault

namespace keystore2.database.KeyEntry.impl
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::id`**

exact: `id` never fails and returns the `id` field. -/
@[step]
theorem id_spec (self : database.KeyEntry) :
    id self ⦃ (result : Std.I64) =>
      result = self.id ⦄ := by
  simp [id]

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::key_blob_info`**

exact: `key_blob_info` never fails and returns the `key_blob_info` field. -/
@[step]
theorem key_blob_info_spec (self : database.KeyEntry) :
    key_blob_info self ⦃ (result : Option (alloc.vec.Vec Std.U8 × database.BlobMetaData)) =>
      result = self.key_blob_info ⦄ := by
  simp [key_blob_info]

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::cert`**

exact: `cert` never fails and returns the `cert` field. -/
@[step]
theorem cert_spec (self : database.KeyEntry) :
    cert self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      result = self.cert ⦄ := by
  simp [cert]

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::km_uuid`**

exact: `km_uuid` never fails and returns the `km_uuid` field. -/
@[step]
theorem km_uuid_spec (self : database.KeyEntry) :
    km_uuid self ⦃ (result : database.Uuid) =>
      result = self.km_uuid ⦄ := by
  simp [km_uuid]

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::metadata`**

exact: `metadata` never fails and returns the `metadata` field. -/
@[step]
theorem metadata_spec (self : database.KeyEntry) :
    metadata self ⦃ (result : database.KeyMetaData) =>
      result = self.metadata ⦄ := by
  simp [metadata]

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::pure_cert`**

exact: `pure_cert` never fails and returns the `pure_cert` field. -/
@[step]
theorem pure_cert_spec (self : database.KeyEntry) :
    pure_cert self ⦃ (result : Bool) =>
      result = self.pure_cert ⦄ := by
  simp [pure_cert]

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
  simp [take_key_blob_info, core.option.Option.take]

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::take_cert`**

exact: `take_cert` never fails. It returns the certificate and leaves `None` in its place.
Nothing else changes. -/
@[step]
theorem take_cert_spec (self : database.KeyEntry) :
    take_cert self ⦃ (result : Option (alloc.vec.Vec Std.U8) × database.KeyEntry) =>
      result = (self.cert, { self with cert := none }) ⦄ := by
  simp [take_cert, core.option.Option.take]

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::take_cert_chain`**

exact: `take_cert_chain` never fails. It returns the certificate chain and leaves `None` in
its place. Nothing else changes. -/
@[step]
theorem take_cert_chain_spec (self : database.KeyEntry) :
    take_cert_chain self ⦃ (result : Option (alloc.vec.Vec Std.U8) × database.KeyEntry) =>
      result = (self.cert_chain, { self with cert_chain := none }) ⦄ := by
  simp [take_cert_chain, core.option.Option.take]

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::into_key_parameters`**

exact: `into_key_parameters` never fails and returns the `parameters` field. -/
@[step]
theorem into_key_parameters_spec (self : database.KeyEntry) :
    into_key_parameters self ⦃ (result : alloc.vec.Vec key_parameter.KeyParameter) =>
      result = self.parameters ⦄ := by
  simp [into_key_parameters]

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::is_attested`**

exact: `is_attested` never fails. It returns `true` exactly when the entry has a certificate
chain. -/
@[step]
theorem is_attested_spec (self : database.KeyEntry) :
    is_attested self ⦃ (result : Bool) =>
      result = self.cert_chain.isSome ⦄ := by
  cases h : self.cert_chain <;> simp [is_attested, core.option.Option.is_some, h]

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
  unfold OptionDefaultSpec OptionDefaultAssumption Globals.OptionDefaultAssumption at hblob hcert
  obtain ⟨v, hv, _⟩ := hparams
  unfold keyEntryDefault
  simp [hblob, hcert, database.Uuid.Insts.CoreDefaultDefault.default,
    core.default.DefaultArray.default, hv,
    database.KeyMetaData.Insts.CoreDefaultDefault.default, hmap hseed]

end Keystore2Verify.Database

namespace keystore2.database.KeyEntry.Insts.CoreCmpPartialEqKeyEntry
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open database.KeyMetaData.Insts renaming CoreCmpPartialEqKeyMetaData.eq → keyMetaDataEq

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

private lemma optVecU8_eq_decide
    (hopt : OptionEqSpec (core.cmp.PartialEqVec core.cmp.PartialEqU8))
    (a b : Option (alloc.vec.Vec Std.U8)) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (core.cmp.PartialEqVec core.cmp.PartialEqU8) a b = ok (decide (a = b)) := by
  cases a <;> cases b
  · exact hopt.1
  · exact hopt.2.1 _
  · exact hopt.2.2.1 _
  · rw [hopt.2.2.2]
    simp [vecU8_eq_decide]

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
  unfold eq
  by_cases hid : self.id = other.id
  · by_cases hpc : self.pure_cert = other.pure_cert
    · have hbi' := hbi hid hpc
      simp only [hid, hpc, ↓reduceIte, hbi', bind_ok]
      cases b_blob with
      | false => simp
      | true =>
        have hopt := hoptC hid hpc rfl
        rw [optVecU8_eq_decide hopt self.cert other.cert]
        simp only [bind_ok]
        by_cases hc : self.cert = other.cert
        · simp only [hc, decide_true, ↓reduceIte]
          rw [optVecU8_eq_decide hopt self.cert_chain other.cert_chain]
          simp only [bind_ok]
          by_cases hcc : self.cert_chain = other.cert_chain
          · simp only [hcc, decide_true, ↓reduceIte]
            step with database.Uuid.Insts.CoreCmpPartialEqUuid.eq_spec as ⟨b3, hb3⟩
            by_cases hu : self.km_uuid = other.km_uuid
            · have hb3t : b3 = true := hb3.mpr hu
              have hkp' := hkp hid hpc rfl hc hcc hu
              simp only [hb3t, ↓reduceIte, hkp', bind_ok]
              cases b_params with
              | false => simp
              | true =>
                have hkm' := hkm hid hpc rfl hc hcc hu rfl
                simp [hu, hkm']
            · have hb3f : b3 = false := by
                cases b3 with
                | false => rfl
                | true => exact absurd (hb3.mp rfl) hu
              simp [hb3f, hu]
          · simp [hcc]
        · simp [hc]
    · simp [hid, hpc]
  · simp [hid]

end keystore2.database.KeyEntry.Insts.CoreCmpPartialEqKeyEntry
