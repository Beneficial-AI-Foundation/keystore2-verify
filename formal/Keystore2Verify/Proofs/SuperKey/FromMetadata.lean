import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Proofs.Database.BlobMetaData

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

/-- **Spec theorem for `keystore2::super_key::{keystore2::super_key::SuperKeyIdentifier}::from_metadata`**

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
  have heb_tag : database.BlobMetaData.EncryptedBy = 0#i64 := by
    unfold database.BlobMetaData.EncryptedBy; rfl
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
  have hmbl_tag : database.BlobMetaData.MaxBootLevel = ok 6#i64 := by
    unfold database.BlobMetaData.MaxBootLevel
    have h1 : 0#i64 + 1#i64 = ok 1#i64 := hadd 0#i64 1#i64 (by decide)
    have h2 : 1#i64 + 1#i64 = ok 2#i64 := hadd 1#i64 2#i64 (by decide)
    have h3 : 2#i64 + 1#i64 = ok 3#i64 := hadd 2#i64 3#i64 (by decide)
    have h4 : 3#i64 + 1#i64 = ok 4#i64 := hadd 3#i64 4#i64 (by decide)
    have h5 : 4#i64 + 1#i64 = ok 5#i64 := hadd 4#i64 5#i64 (by decide)
    have h6 : 5#i64 + 1#i64 = ok 6#i64 := hadd 5#i64 6#i64 (by decide)
    simp [h1, h2, h3, h4, h5, h6]
  obtain ⟨o0, ho0_eq, ho0_iff⟩ := hget metadata.data 0#i64
  obtain ⟨o6, ho6_eq, ho6_iff⟩ := hget metadata.data 6#i64
  have huniq0 : ∀ {v1 v2 : database.BlobMetaEntry},
      (0#i64, v1) ∈ ents metadata.data → (0#i64, v2) ∈ ents metadata.data → v1 = v2 := by
    intro v1 v2 h1 h2
    have e1 := (ho0_iff v1).mpr h1
    have e2 := (ho0_iff v2).mpr h2
    rw [e1] at e2
    exact Option.some.inj e2
  have huniq6 : ∀ {v1 v2 : database.BlobMetaEntry},
      (6#i64, v1) ∈ ents metadata.data → (6#i64, v2) ∈ ents metadata.data → v1 = v2 := by
    intro v1 v2 h1 h2
    have e1 := (ho6_iff v1).mpr h1
    have e2 := (ho6_iff v2).mpr h2
    rw [e1] at e2
    exact Option.some.inj e2
  have hstep_mbl : ∀ (hno0 : ∀ k, (0#i64, database.BlobMetaEntry.EncryptedBy (database.EncryptedBy.KeyId k)) ∉ ents metadata.data),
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
    cases o6 with
    | none =>
      have heq : (do
          let o1 ← database.BlobMetaData.max_boot_level metadata
          core.option.Option.map
            from_metadata.closure.Insts.CoreOpsFunctionFnOnceTupleShared0I32SuperKeyIdentifier
            o1 ()) = ok none := by
        unfold database.BlobMetaData.max_boot_level
        simp [hmbl_tag, ho6_eq, core.option.Option.map]
      rw [heq, WP.spec_ok]
      refine ⟨fun k hk => False.elim (hno0 k hk), fun _ => ⟨fun n hn => ?_, fun _ => rfl⟩⟩
      have := (ho6_iff _).mpr hn; cases this
    | some bme6 =>
      cases bme6 with
      | MaxBootLevel n =>
        have heq : (do
            let o1 ← database.BlobMetaData.max_boot_level metadata
            core.option.Option.map
              from_metadata.closure.Insts.CoreOpsFunctionFnOnceTupleShared0I32SuperKeyIdentifier
              o1 ()) = ok (some (.BootLevel (IScalar.hcast .Usize n))) := by
          unfold database.BlobMetaData.max_boot_level
          simp [hmbl_tag, ho6_eq, core.option.Option.map,
            from_metadata.closure.Insts.CoreOpsFunctionFnOnceTupleShared0I32SuperKeyIdentifier.call_once,
            lift]
        rw [heq, WP.spec_ok]
        refine ⟨fun k hk => False.elim (hno0 k hk), fun _ => ⟨fun n' hn' => ?_, fun hno6 => False.elim (hno6 n ((ho6_iff _).mp rfl))⟩⟩
        have heq' := huniq6 ((ho6_iff _).mp rfl) hn'; cases heq'; rfl
      | _ =>
        have heq : (do
            let o1 ← database.BlobMetaData.max_boot_level metadata
            core.option.Option.map
              from_metadata.closure.Insts.CoreOpsFunctionFnOnceTupleShared0I32SuperKeyIdentifier
              o1 ()) = ok none := by
          unfold database.BlobMetaData.max_boot_level
          simp [hmbl_tag, ho6_eq, core.option.Option.map]
        rw [heq, WP.spec_ok]
        refine ⟨fun k hk => False.elim (hno0 k hk), fun _ => ⟨fun n' hn' => ?_, fun _ => rfl⟩⟩
        have heq' := huniq6 ((ho6_iff _).mp rfl) hn'; cases heq'
  cases o0 with
  | none =>
    have heq : from_metadata metadata = (do
        let o1 ← database.BlobMetaData.max_boot_level metadata
        core.option.Option.map
          from_metadata.closure.Insts.CoreOpsFunctionFnOnceTupleShared0I32SuperKeyIdentifier
          o1 ()) := by
      unfold from_metadata database.BlobMetaData.encrypted_by
      simp [heb_tag, ho0_eq]
    rw [heq]
    exact hstep_mbl (fun k hk => by have := (ho0_iff _).mpr hk; cases this)
  | some bme0 =>
    cases bme0 with
    | EncryptedBy eb =>
      cases eb with
      | KeyId key_id =>
        have heq : from_metadata metadata = ok (some (.DatabaseId key_id)) := by
          unfold from_metadata database.BlobMetaData.encrypted_by
          simp [heb_tag, ho0_eq]
        rw [heq, WP.spec_ok]
        refine ⟨fun k hk => ?_, fun hno => False.elim (hno key_id ((ho0_iff _).mp rfl))⟩
        have heq' := huniq0 ((ho0_iff _).mp rfl) hk; cases heq'; rfl
      | Password =>
        have heq : from_metadata metadata = (do
            let o1 ← database.BlobMetaData.max_boot_level metadata
            core.option.Option.map
              from_metadata.closure.Insts.CoreOpsFunctionFnOnceTupleShared0I32SuperKeyIdentifier
              o1 ()) := by
          unfold from_metadata database.BlobMetaData.encrypted_by
          simp [heb_tag, ho0_eq]
        rw [heq]
        exact hstep_mbl (fun k hk => by have heq' := huniq0 ((ho0_iff _).mp rfl) hk; cases heq')
    | _ =>
      have heq : from_metadata metadata = (do
          let o1 ← database.BlobMetaData.max_boot_level metadata
          core.option.Option.map
            from_metadata.closure.Insts.CoreOpsFunctionFnOnceTupleShared0I32SuperKeyIdentifier
            o1 ()) := by
        unfold from_metadata database.BlobMetaData.encrypted_by
        simp [heb_tag, ho0_eq]
      rw [heq]
      exact hstep_mbl (fun k hk => by have heq' := huniq0 ((ho0_iff _).mp rfl) hk; cases heq')

end keystore2.super_key.SuperKeyIdentifier
