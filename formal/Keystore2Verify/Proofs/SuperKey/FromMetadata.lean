/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Proofs.Database.BlobMetaData
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `SuperKeyIdentifier::from_metadata`

`from_metadata` reads the identifier of a super key from the metadata of its database blob: an
`EncryptedBy(KeyId(_))` entry gives a database id, and otherwise a `MaxBootLevel` entry gives a
boot level. The statement gives the three outcomes: a database id, a boot level and `None`.

Source: "keystore2/src/super_key.rs"
-/

namespace keystore2.super_key.SuperKeyIdentifier
open Aeneas Aeneas.Std Result
open Keystore2Verify.SuperKey

/-- **Spec theorem for
`keystore2::super_key::{keystore2::super_key::SuperKeyIdentifier}::from_metadata`**

conditional: the map of a `BlobMetaData` binds the tag 0 to the `EncryptedBy` entry and the tag 6
to the `MaxBootLevel` entry, and `ents` reads the entries of the map. If the metadata has an
`EncryptedBy` entry `KeyId(k)`, the function returns `Some(DatabaseId(k))`, whatever else the
metadata holds. In the Rust source this path returns before `max_boot_level` is called. If the
metadata has no `EncryptedBy` entry `KeyId(_)` (there is no `EncryptedBy` entry, or it is
`Password`) and it has a `MaxBootLevel` entry `n`, the function returns
`Some(BootLevel(n as usize))`. The cast `i32 as usize` keeps a number from `0` to `i32::MAX`, and
gives `n + 2^64` for a negative `n` on a 64-bit target (the statement uses the cast of the
translation, which follows the width of `usize`). If the metadata has no `EncryptedBy` entry
`KeyId(_)` and no `MaxBootLevel` entry, the function returns `None`. Hypothesis: the assumption
for `HashMap::get` on the map.
Intent: the code super_key.rs:147-155 (a `KeyId` gives the database id; otherwise the boot level
of the metadata, if any, gives the identifier). -/
@[step]
theorem from_metadata_spec (ents : MetaEntries) (hget : MetaGetSpec ents)
    (metadata : database.BlobMetaData) :
    from_metadata metadata ⦃ (result : Option SuperKeyIdentifier) =>
      (∀ k, (0#i64, database.BlobMetaEntry.EncryptedBy (database.EncryptedBy.KeyId k)) ∈
        ents metadata.data → result = some (.DatabaseId k)) ∧
      ((∀ k, (0#i64, database.BlobMetaEntry.EncryptedBy (database.EncryptedBy.KeyId k)) ∉
        ents metadata.data) →
        (∀ n, (6#i64, database.BlobMetaEntry.MaxBootLevel n) ∈ ents metadata.data →
          result = some (.BootLevel (IScalar.hcast .Usize n))) ∧
        ((∀ n, (6#i64, database.BlobMetaEntry.MaxBootLevel n) ∉ ents metadata.data) →
          result = none)) ⦄ := by
  let view : Keystore2Verify.Database.MetaView database.BlobMetaEntry :=
    fun hm k => (hget hm k).choose
  have hget_view : Keystore2Verify.Database.HashMapGetSpec view :=
    fun hm k => (hget hm k).choose_spec.1
  have hview_iff : ∀ hm k v, view hm k = some v ↔ (k, v) ∈ ents hm :=
    fun hm k => (hget hm k).choose_spec.2
  have hstep_mbl :
      (∀ k, (0#i64, database.BlobMetaEntry.EncryptedBy (database.EncryptedBy.KeyId k)) ∉
        ents metadata.data) →
      (do
        let o1 ← database.BlobMetaData.max_boot_level metadata
        core.option.Option.map
          from_metadata.closure.Insts.CoreOpsFunctionFnOnceTupleShared0I32SuperKeyIdentifier
          o1 ()) ⦃ (result : Option SuperKeyIdentifier) =>
        (∀ k, (0#i64, database.BlobMetaEntry.EncryptedBy (database.EncryptedBy.KeyId k)) ∈
          ents metadata.data → result = some (.DatabaseId k)) ∧
        ((∀ k, (0#i64, database.BlobMetaEntry.EncryptedBy (database.EncryptedBy.KeyId k)) ∉
          ents metadata.data) →
          (∀ n, (6#i64, database.BlobMetaEntry.MaxBootLevel n) ∈ ents metadata.data →
            result = some (.BootLevel (IScalar.hcast .Usize n))) ∧
          ((∀ n, (6#i64, database.BlobMetaEntry.MaxBootLevel n) ∉ ents metadata.data) →
            result = none)) ⦄ := by
    intro hno0
    step with database.BlobMetaData.max_boot_level_spec metadata view hget_view as ⟨o1, ho1⟩
    unfold core.option.Option.map
    cases o1 with
    | none =>
      step*
      refine ⟨fun k hk => (hno0 k hk).elim, fun _ => ⟨fun n hn => ?_, fun _ => trivial⟩⟩
      exact nomatch (ho1 n).mpr ((hview_iff metadata.data 6#i64 _).mpr hn)
    | some n =>
      dsimp only
      unfold
        from_metadata.closure.Insts.CoreOpsFunctionFnOnceTupleShared0I32SuperKeyIdentifier.call_once
      simp only [lift]
      step*
      refine ⟨fun k hk => (hno0 k hk).elim, fun _ => ⟨fun n' hn' => ?_, fun hno6 => ?_⟩⟩
      · have h1 := (ho1 n').mpr ((hview_iff metadata.data 6#i64 _).mpr hn')
        cases h1; rfl
      · exact (hno6 n ((hview_iff metadata.data 6#i64 _).mp ((ho1 n).mp rfl))).elim
  unfold from_metadata
  step with database.BlobMetaData.encrypted_by_spec metadata view hget_view as ⟨o, ho⟩
  cases o with
  | none =>
    exact hstep_mbl fun k hk =>
      nomatch (ho (.KeyId k)).mpr ((hview_iff metadata.data 0#i64 _).mpr hk)
  | some eb =>
    cases eb with
    | Password =>
      exact hstep_mbl fun k hk =>
        nomatch (ho (.KeyId k)).mpr ((hview_iff metadata.data 0#i64 _).mpr hk)
    | KeyId key_id =>
      step*
      refine ⟨fun k hk => ?_, fun hno => ?_⟩
      · have h1 := (ho (.KeyId k)).mpr ((hview_iff metadata.data 0#i64 _).mpr hk)
        cases h1; rfl
      · exact (hno key_id ((hview_iff metadata.data 0#i64 _).mp ((ho (.KeyId key_id)).mp rfl))).elim

end keystore2.super_key.SuperKeyIdentifier
