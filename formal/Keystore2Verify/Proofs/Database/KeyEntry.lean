/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.Database.Uuid
import Keystore2Verify.Proofs.Database.BlobMetaData
import Keystore2Verify.Proofs.Database.KeyMetaData
import Keystore2Verify.Proofs.KeyParameter.ParamTraits
import Keystore2Verify.Proofs.KeyParameter.ValueEq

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

/-- **Spec theorem for
`keystore2::database::{impl core::default::Default for keystore2::database::KeyEntry}::default`**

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
  have hoptB :
      core.option.Option.Insts.CoreDefaultDefault.default
        (T := alloc.vec.Vec Std.U8 × database.BlobMetaData) ⦃ r => r = none ⦄ :=
    Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hblob
  have hoptC :
      core.option.Option.Insts.CoreDefaultDefault.default
        (T := alloc.vec.Vec Std.U8) ⦃ r => r = none ⦄ :=
    Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hcert
  have hvec :
      alloc.vec.Vec.Insts.CoreDefaultDefault.default
        (T := key_parameter.KeyParameter) ⦃ v => v.val = [] ⦄ :=
    Keystore2Verify.SpecStyle.spec_iff_ok.mpr hparams
  have hkm := database.KeyMetaData.Insts.CoreDefaultDefault.default_spec view hmap hseed
  have hbool : core.default.DefaultBool.default ⦃ (b : Bool) => b = false ⦄ :=
    Keystore2Verify.SpecStyle.spec_of_ok rfl rfl
  unfold default
  step*
  exact ⟨rfl, o_post, o1_post, o1_post, u_post, v_post, kmd_post, b_post⟩

end keystore2.database.KeyEntry.Insts.CoreDefaultDefault

namespace keystore2.database.KeyEntry.impl
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::id`**

exact: `id` never fails and returns the `id` field. -/
@[step]
theorem id_spec (self : database.KeyEntry) :
    id self ⦃ (result : Std.I64) =>
      result = self.id ⦄ := by
  unfold id
  step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::key_blob_info`**

exact: `key_blob_info` never fails and returns the `key_blob_info` field. -/
@[step]
theorem key_blob_info_spec (self : database.KeyEntry) :
    key_blob_info self ⦃ (result : Option (alloc.vec.Vec Std.U8 × database.BlobMetaData)) =>
      result = self.key_blob_info ⦄ := by
  unfold key_blob_info
  step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::cert`**

exact: `cert` never fails and returns the `cert` field. -/
@[step]
theorem cert_spec (self : database.KeyEntry) :
    cert self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      result = self.cert ⦄ := by
  unfold cert
  step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::km_uuid`**

exact: `km_uuid` never fails and returns the `km_uuid` field. -/
@[step]
theorem km_uuid_spec (self : database.KeyEntry) :
    km_uuid self ⦃ (result : database.Uuid) =>
      result = self.km_uuid ⦄ := by
  unfold km_uuid
  step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::metadata`**

exact: `metadata` never fails and returns the `metadata` field. -/
@[step]
theorem metadata_spec (self : database.KeyEntry) :
    metadata self ⦃ (result : database.KeyMetaData) =>
      result = self.metadata ⦄ := by
  unfold metadata
  step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::pure_cert`**

exact: `pure_cert` never fails and returns the `pure_cert` field. -/
@[step]
theorem pure_cert_spec (self : database.KeyEntry) :
    pure_cert self ⦃ (result : Bool) =>
      result = self.pure_cert ⦄ := by
  unfold pure_cert
  step*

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
  unfold take_key_blob_info
  step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::take_cert`**

exact: `take_cert` never fails. It returns the certificate and leaves `None` in its place.
Nothing else changes. -/
@[step]
theorem take_cert_spec (self : database.KeyEntry) :
    take_cert self ⦃ (result : Option (alloc.vec.Vec Std.U8) × database.KeyEntry) =>
      result = (self.cert, { self with cert := none }) ⦄ := by
  unfold take_cert
  step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::take_cert_chain`**

exact: `take_cert_chain` never fails. It returns the certificate chain and leaves `None` in
its place. Nothing else changes. -/
@[step]
theorem take_cert_chain_spec (self : database.KeyEntry) :
    take_cert_chain self ⦃ (result : Option (alloc.vec.Vec Std.U8) × database.KeyEntry) =>
      result = (self.cert_chain, { self with cert_chain := none }) ⦄ := by
  unfold take_cert_chain
  step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::into_key_parameters`**

exact: `into_key_parameters` never fails and returns the `parameters` field. -/
@[step]
theorem into_key_parameters_spec (self : database.KeyEntry) :
    into_key_parameters self ⦃ (result : alloc.vec.Vec key_parameter.KeyParameter) =>
      result = self.parameters ⦄ := by
  unfold into_key_parameters
  step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyEntry}::is_attested`**

exact: `is_attested` never fails. It returns `true` exactly when the entry has a certificate
chain. -/
@[step]
theorem is_attested_spec (self : database.KeyEntry) :
    is_attested self ⦃ (result : Bool) =>
      result = self.cert_chain.isSome ⦄ := by
  unfold is_attested
  step*

end keystore2.database.KeyEntry

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.KeyEntry.Insts
open CoreDefaultDefault renaming default → keyEntryDefault

/-- conditional: entropy failure while initializing the metadata map propagates through the
derived default.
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
open Keystore2Verify Keystore2Verify.Database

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

private lemma optVecU8_eq_spec
    (hopt : OptionEqSpec (core.cmp.PartialEqVec core.cmp.PartialEqU8))
    (a b : Option (alloc.vec.Vec Std.U8)) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (core.cmp.PartialEqVec core.cmp.PartialEqU8) a b
      ⦃ (r : Bool) => r = true ↔ a = b ⦄ := by
  cases a <;> cases b
  · rw [hopt.1]; simp
  · rw [hopt.2.1]; simp
  · rw [hopt.2.2.1]; simp
  · rw [hopt.2.2.2]
    change alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 _ _ ⦃ _ ⦄
    rw [vecU8_eq_decide]
    simp

private lemma metaEqv_iff_map_eq {V : Type} (view : MetaView V) (m n : I64Map V) :
    (∀ k, (view m k = none ∧ view n k = none) ∨
      ∃ x y, view m k = some x ∧ view n k = some y ∧ x = y) ↔
    metaEqv view m n := by
  constructor
  · intro h k
    rcases h k with ⟨h1, h2⟩ | ⟨x, y, h1, h2, rfl⟩ <;> rw [h1, h2]
  · intro h k
    have hk := h k
    cases hm : view m k with
    | none => exact Or.inl ⟨rfl, hk ▸ hm⟩
    | some x => exact Or.inr ⟨x, x, rfl, hk ▸ hm, rfl⟩

private lemma blobInfo_eq_spec
    (bview : MetaView database.BlobMetaEntry)
    (a b : Option (alloc.vec.Vec Std.U8 × database.BlobMetaData))
    (hopt : OptionEqSpec (Pair.Insts.CoreCmpPartialEqPair
      (core.cmp.PartialEqVec core.cmp.PartialEqU8)
      database.BlobMetaData.Insts.CoreCmpPartialEqBlobMetaData))
    (hpair : (∃ x y, a = some x ∧ b = some y) → ExternalsMore.BlobInfoPairEqSpec)
    (hbm : (∃ xb mb nb, a = some (xb, mb) ∧ b = some (xb, nb)) →
      HashMapEqSpec bview database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (Pair.Insts.CoreCmpPartialEqPair
        (core.cmp.PartialEqVec core.cmp.PartialEqU8)
        database.BlobMetaData.Insts.CoreCmpPartialEqBlobMetaData)
      a b ⦃ (r : Bool) => r = true ↔ blobInfoEqv bview a b ⦄ := by
  cases a with
  | none =>
    cases b with
    | none => rw [hopt.1]; simp [blobInfoEqv]
    | some _ => rw [hopt.2.1]; simp [blobInfoEqv]
  | some p =>
    cases b with
    | none => rw [hopt.2.2.1]; simp [blobInfoEqv]
    | some q =>
      rcases p with ⟨xa, ma⟩
      rcases q with ⟨xb, mb⟩
      rw [hopt.2.2.2]
      dsimp only [Pair.Insts.CoreCmpPartialEqPair]
      rw [hpair ⟨(xa, ma), (xb, mb), rfl, rfl⟩ (xa, ma) (xb, mb)]
      dsimp only [core.cmp.PartialEqVec]
      rw [vecU8_eq_decide, bind_ok]
      by_cases hxy : xa = xb
      · subst hxy
        simp only [decide_true, ↓reduceIte]
        step with database.BlobMetaData.Insts.CoreCmpPartialEqBlobMetaData.eq_spec
          ma mb bview (hbm ⟨xa, ma, mb, rfl, rfl⟩) as ⟨r, hr⟩
        rw [metaEqv_iff_map_eq] at hr
        simpa [blobInfoEqv] using hr
      · simp [hxy, blobInfoEqv]

private lemma keyParam_eq_spec (a b : key_parameter.KeyParameter)
    (hKP : KeyParameter.KeyPurposeTraitsSpec)
    (hAlg : KeyParameter.AlgorithmTraitsSpec)
    (hBM : KeyParameter.BlockModeTraitsSpec)
    (hDig : KeyParameter.DigestTraitsSpec)
    (hPad : KeyParameter.PaddingModeTraitsSpec)
    (hEc : KeyParameter.EcCurveTraitsSpec)
    (hMl : KeyParameter.MlDsaVariantTraitsSpec)
    (hHat : DatabasePerboot.HardwareAuthenticatorTypeEqSpec)
    (hOrig : KeyParameter.KeyOriginTraitsSpec)
    (hSec : KeyParameter.SecurityLevelTraitsSpec) :
    key_parameter.KeyParameter.Insts.CoreCmpPartialEqKeyParameter.eq a b
      ⦃ (r : Bool) => r = true ↔ a = b ⦄ := by
  have hval :
      key_parameter.KeyParameterValue.Insts.CoreCmpPartialEqKeyParameterValue.eq
        a.value b.value ⦃ (r : Bool) => r = true ↔ a.value = b.value ⦄ :=
    key_parameter.KeyParameterValue.Insts.CoreCmpPartialEqKeyParameterValue.eq_spec
      a.value b.value
      (fun _ _ _ _ => hKP) (fun _ _ _ _ => hAlg) (fun _ _ _ _ => hBM)
      (fun _ _ _ _ => hDig) (fun _ _ _ _ => hDig) (fun _ _ _ _ => hPad)
      (fun _ _ _ _ => hEc) (fun _ _ _ _ => hMl) (fun _ _ _ _ => hHat)
      (fun _ _ _ _ => hOrig)
  have hvalTrue :
      key_parameter.KeyParameterValue.Insts.CoreCmpPartialEqKeyParameterValue.eq
        a.value b.value ⦃ fun _ => True ⦄ :=
    WP.spec_mono hval fun _ _ => trivial
  step with key_parameter.KeyParameter.Insts.CoreCmpPartialEqKeyParameter.eq_spec
    a b hvalTrue (fun _ => hSec) as ⟨r, bv, hbv, hr⟩
  obtain ⟨bv', hbv', hbv'_iff⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hval
  rw [hbv] at hbv'
  obtain rfl := Result.ok_injective hbv'
  rw [hr, hbv'_iff]
  cases a; cases b
  simp

private lemma list_allM_kp_eq
    (hkp : ∀ x y : key_parameter.KeyParameter,
      key_parameter.KeyParameter.Insts.CoreCmpPartialEqKeyParameter.eq x y
        ⦃ (r : Bool) => r = true ↔ x = y ⦄)
    (xs ys : List key_parameter.KeyParameter) (hlen : xs.length = ys.length) :
    List.allM (fun (p : key_parameter.KeyParameter × key_parameter.KeyParameter) =>
      key_parameter.KeyParameter.Insts.CoreCmpPartialEqKeyParameter.eq p.1 p.2)
      (List.zip xs ys) ⦃ (r : Bool) => r = true ↔ xs = ys ⦄ := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [pure]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zip_cons_cons, List.allM]
      step with hkp x y as ⟨r1, hr1⟩
      cases r1 with
      | false =>
        have hne : x ≠ y := fun h => Bool.false_ne_true (hr1.mpr h)
        simp [hne]
      | true =>
        have hxy : x = y := hr1.mp rfl
        subst hxy
        step with ih ys hlen as ⟨r2, hr2⟩
        simpa using hr2

private lemma keyParamsVec_eq_spec (a b : alloc.vec.Vec key_parameter.KeyParameter)
    (hkp : a.val.length = b.val.length → a.val ≠ [] →
      KeyParameter.KeyPurposeTraitsSpec ∧
      KeyParameter.AlgorithmTraitsSpec ∧
      KeyParameter.BlockModeTraitsSpec ∧
      KeyParameter.DigestTraitsSpec ∧
      KeyParameter.PaddingModeTraitsSpec ∧
      KeyParameter.EcCurveTraitsSpec ∧
      KeyParameter.MlDsaVariantTraitsSpec ∧
      DatabasePerboot.HardwareAuthenticatorTypeEqSpec ∧
      KeyParameter.KeyOriginTraitsSpec ∧
      KeyParameter.SecurityLevelTraitsSpec) :
    alloc.vec.partial_eq.PartialEqVec.eq
      key_parameter.KeyParameter.Insts.CoreCmpPartialEqKeyParameter a b
      ⦃ (r : Bool) => r = true ↔ a = b ⦄ := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  by_cases hl : a.length = b.length
  · simp only [hl, ↓reduceIte]
    have hval : a.val.length = b.val.length := by simpa [alloc.vec.Vec.length] using hl
    by_cases hnil : a.val = []
    · have hbnil : b.val = [] := List.length_eq_zero_iff.mp (by rw [← hval, hnil]; rfl)
      rw [hnil, hbnil]
      simp [pure, alloc.vec.Vec.eq_iff, hnil, hbnil]
    · obtain ⟨hKP, hAlg, hBM, hDig, hPad, hEc, hMl, hHat, hOrig, hSec⟩ := hkp hval hnil
      step with list_allM_kp_eq
        (fun x y => keyParam_eq_spec x y hKP hAlg hBM hDig hPad hEc hMl hHat hOrig hSec)
        a.val b.val hval as ⟨r, hr⟩
      simpa [alloc.vec.Vec.eq_iff] using hr
  · simp only [hl, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun h => hl (by rw [h])

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialEq<keystore2::database::KeyEntry> for
keystore2::database::KeyEntry}::eq`**

conditional: `eq` never fails. In the derived implementation that was translated, it checks the
fields in this order and returns `false` at the first check that fails: the id, `pure_cert` (the
Rust source declares it last), the key blob with its blob metadata (`blobInfoEqv bview`), the
certificate, the certificate chain, the KeyMint uuid, the key parameters and the key metadata
(`metaEqv kview`). It returns `true` exactly when all eight fields agree.
Hypotheses, each guarded by the earlier checks passing: `OptionEqSpec` for `Option<(Vec<u8>,
BlobMetaData)>` (assumption about `Option::eq`), `ExternalsMore.BlobInfoPairEqSpec` when both blobs
are present (assumption about pair `eq`), `HashMapEqSpec` for `bview` and `BlobMetaEntry` equality
when both blobs are present with equal byte vectors, `OptionEqSpec` for `Option<Vec<u8>>`, the
derived-trait assumptions for the AIDL enums in `KeyParameter` (`KeyPurposeTraitsSpec`,
`AlgorithmTraitsSpec`, `BlockModeTraitsSpec`, `DigestTraitsSpec`, `PaddingModeTraitsSpec`,
`EcCurveTraitsSpec`, `MlDsaVariantTraitsSpec`, `DatabasePerboot.HardwareAuthenticatorTypeEqSpec`,
`KeyOriginTraitsSpec`, `SecurityLevelTraitsSpec`) when the parameter vectors have equal non-zero
length, and `HashMapEqSpec` for `kview` and `KeyMetaEntry` equality.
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
theorem eq_spec (self other : database.KeyEntry)
    (bview : MetaView database.BlobMetaEntry)
    (kview : MetaView database.KeyMetaEntry)
    (hoptB : self.id = other.id → self.pure_cert = other.pure_cert →
      OptionEqSpec (Pair.Insts.CoreCmpPartialEqPair
        (core.cmp.PartialEqVec core.cmp.PartialEqU8)
        database.BlobMetaData.Insts.CoreCmpPartialEqBlobMetaData))
    (hpair : self.id = other.id → self.pure_cert = other.pure_cert →
      (∃ x y, self.key_blob_info = some x ∧ other.key_blob_info = some y) →
      ExternalsMore.BlobInfoPairEqSpec)
    (hbm : self.id = other.id → self.pure_cert = other.pure_cert →
      (∃ xb mb nb, self.key_blob_info = some (xb, mb) ∧ other.key_blob_info = some (xb, nb)) →
      HashMapEqSpec bview database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry)
    (hoptC : self.id = other.id → self.pure_cert = other.pure_cert →
      blobInfoEqv bview self.key_blob_info other.key_blob_info →
      OptionEqSpec (core.cmp.PartialEqVec core.cmp.PartialEqU8))
    (hkp : self.id = other.id → self.pure_cert = other.pure_cert →
      blobInfoEqv bview self.key_blob_info other.key_blob_info →
      self.cert = other.cert → self.cert_chain = other.cert_chain →
      self.km_uuid = other.km_uuid →
      self.parameters.val.length = other.parameters.val.length →
      self.parameters.val ≠ [] →
      KeyParameter.KeyPurposeTraitsSpec ∧
      KeyParameter.AlgorithmTraitsSpec ∧
      KeyParameter.BlockModeTraitsSpec ∧
      KeyParameter.DigestTraitsSpec ∧
      KeyParameter.PaddingModeTraitsSpec ∧
      KeyParameter.EcCurveTraitsSpec ∧
      KeyParameter.MlDsaVariantTraitsSpec ∧
      DatabasePerboot.HardwareAuthenticatorTypeEqSpec ∧
      KeyParameter.KeyOriginTraitsSpec ∧
      KeyParameter.SecurityLevelTraitsSpec)
    (hkm : self.id = other.id → self.pure_cert = other.pure_cert →
      blobInfoEqv bview self.key_blob_info other.key_blob_info →
      self.cert = other.cert → self.cert_chain = other.cert_chain →
      self.km_uuid = other.km_uuid → self.parameters = other.parameters →
      HashMapEqSpec kview database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔
        self.id = other.id ∧
        self.pure_cert = other.pure_cert ∧
        blobInfoEqv bview self.key_blob_info other.key_blob_info ∧
        self.cert = other.cert ∧
        self.cert_chain = other.cert_chain ∧
        self.km_uuid = other.km_uuid ∧
        self.parameters = other.parameters ∧
        metaEqv kview self.metadata.data other.metadata.data ⦄ := by
  unfold eq
  split
  · rename_i hid
    split
    · rename_i hpc
      step with blobInfo_eq_spec bview self.key_blob_info other.key_blob_info
        (hoptB hid hpc) (hpair hid hpc) (hbm hid hpc) as ⟨b, hb⟩
      split
      · rename_i hbt
        have hbi : blobInfoEqv bview self.key_blob_info other.key_blob_info := hb.mp hbt
        step with optVecU8_eq_spec (hoptC hid hpc hbi) self.cert other.cert as ⟨b1, hb1⟩
        split
        · rename_i hb1t
          have hc : self.cert = other.cert := hb1.mp hb1t
          step with optVecU8_eq_spec (hoptC hid hpc hbi) self.cert_chain other.cert_chain
            as ⟨b2, hb2⟩
          split
          · rename_i hb2t
            have hcc : self.cert_chain = other.cert_chain := hb2.mp hb2t
            step with database.Uuid.Insts.CoreCmpPartialEqUuid.eq_spec as ⟨b3, hb3⟩
            split
            · rename_i hb3t
              have hu : self.km_uuid = other.km_uuid := hb3.mp hb3t
              step with keyParamsVec_eq_spec self.parameters other.parameters
                (hkp hid hpc hbi hc hcc hu) as ⟨b4, hb4⟩
              split
              · rename_i hb4t
                have hp : self.parameters = other.parameters := hb4.mp hb4t
                step with database.KeyMetaData.Insts.CoreCmpPartialEqKeyMetaData.eq_spec
                  self.metadata other.metadata kview (hkm hid hpc hbi hc hcc hu hp) as ⟨b5, hb5⟩
                rw [metaEqv_iff_map_eq] at hb5
                simpa [hid, hpc, hbi, hc, hcc, hu, hp] using hb5
              · rename_i hb4f
                simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
                intro ⟨_, _, _, _, _, _, hp, _⟩
                exact hb4f (hb4.mpr hp)
            · rename_i hb3f
              simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
              intro ⟨_, _, _, _, _, hu, _, _⟩
              exact hb3f (hb3.mpr hu)
          · rename_i hb2f
            simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
            intro ⟨_, _, _, _, hcc, _, _, _⟩
            exact hb2f (hb2.mpr hcc)
        · rename_i hb1f
          simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
          intro ⟨_, _, _, hc, _, _, _, _⟩
          exact hb1f (hb1.mpr hc)
      · rename_i hbf
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        intro ⟨_, _, hbi, _, _, _, _, _⟩
        exact hbf (hb.mpr hbi)
    · rename_i hpc
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      intro ⟨_, h, _⟩
      exact hpc h
  · rename_i hid
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro ⟨h, _⟩
    exact hid h

end keystore2.database.KeyEntry.Insts.CoreCmpPartialEqKeyEntry
