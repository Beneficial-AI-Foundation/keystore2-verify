/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.SuperKey.GetOrCreateSuperKey

/-!
# Regression tests for `SuperKeyManager::get_or_create_super_key_spec`

Tests contrasting the previous unconstrained database post-state of `create_super_key` /
`NewSuperKeyCreated` with the exported `get_or_create_super_key_spec` and `NewSuperKeyCreated`:
1. Wrong-answer rejection directly via `get_or_create_super_key_spec`: on a creation run
   (`load_super_key` initially returning `Ok none`), any `Ok k` result rejects a returned
   database `db1` on which `load_super_key` returns `Ok none` or an entry with `ke.id ≠ id`.
2. Caller fact directly via `get_or_create_super_key_spec`: on a creation run, any succeeding
   `load_super_key` on `db1` returns `some (g, ke)` whose `DatabaseId ke.id` equals `(view k).id`.
3. Parametric witness satisfying `SuperKey.CreateSuperKeyAssumption` showing the test premises
   are jointly satisfiable.
-/

namespace Keystore2Verify.Tests.SuperKey.GetOrCreatePostDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.SuperKey

/-- Previous `NewSuperKeyCreated` predicate leaving the returned database `db1` unconstrained. -/
private def oldNewCreated (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (self : super_key.SuperKeyManager) (db : database.KeystoreDB) (user : utils.AndroidUserId)
    (key_type : super_key.SuperKeyType) (password : keystore2_crypto.Password)
    (reencrypt_with : Option SuperKeyArc) (k : SuperKeyArc) (db1 : database.KeystoreDB) : Prop :=
  ∃ db0 self2, database.KeystoreDB.load_super_key db key_type user = ok (.Ok none, db0) ∧
    super_key.SuperKeyManager.create_super_key self db0 user key_type password reencrypt_with =
      ok (.Ok k, self2, db1) ∧
    (view k).algorithm = key_type.algorithm ∧ (∃ id, (view k).id = .DatabaseId id) ∧
    (view k).reencryptWith = reencrypt_with

/-- Against the old specification: `oldNewCreated` accepts an `Ok k` creation even when a
subsequent `load_super_key` on `db1` still returns `Ok none` or a mismatched key id. -/
theorem old_post_accepts_unstored_create (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (self self2 : super_key.SuperKeyManager) (db db0 db1 : database.KeystoreDB)
    (user : utils.AndroidUserId) (kt : super_key.SuperKeyType)
    (pw : keystore2_crypto.Password) (rw : Option SuperKeyArc) (k : SuperKeyArc) (id : Std.I64)
    (hload : database.KeystoreDB.load_super_key db kt user = ok (.Ok none, db0))
    (hcreate : super_key.SuperKeyManager.create_super_key self db0 user kt pw rw =
      ok (.Ok k, self2, db1))
    (halg : (view k).algorithm = kt.algorithm) (hid : (view k).id = .DatabaseId id)
    (hrw : (view k).reencryptWith = rw) :
    oldNewCreated view self db user kt pw rw k db1 :=
  ⟨db0, self2, hload, hcreate, halg, ⟨id, hid⟩, hrw⟩

/-- Direct application of `get_or_create_super_key_spec`: on a creation path
(`load_super_key db kt user = ok (.Ok none, db0)`), any `Ok k` return produces a database `db1`
on which every succeeding `load_super_key db1 kt user = ok (.Ok opt, db2)` yields `some (g, ke)`
with `DatabaseId ke.id = (view k).id` (rejecting both `Ok none` and wrong-id entries). -/
theorem new_post_caller_load_matches_id_from_spec (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (material : SuperKeyArc → List Std.U8) (hkdf kdf : KdfFn) (gcmOpen : GcmOpenFn)
    (ops : ExtractOps) (dropsGuard : database.KeyIdGuard → Prop) (dropsRw : SuperKeyArc → Prop)
    (self : super_key.SuperKeyManager) (db db0 : database.KeystoreDB)
    (user : utils.AndroidUserId) (kt : super_key.SuperKeyType)
    (pw : keystore2_crypto.Password) (rw : Option SuperKeyArc)
    (hload : database.KeystoreDB.load_super_key db kt user = ok (.Ok none, db0))
    (hcr_c : CreateSuperKeyContract view)
    (hcr_ret : super_key.SuperKeyManager.create_super_key self db0 user kt pw rw
      ⦃ fun _ => True ⦄) :
    super_key.SuperKeyManager.get_or_create_super_key self db user kt pw rw ⦃
      fun (res, self1, db1) =>
        self1 = self ∧
        ∀ k, res = .Ok k →
          (∀ db2, database.KeystoreDB.load_super_key db1 kt user ≠ ok (.Ok none, db2)) ∧
          (∀ opt db2, database.KeystoreDB.load_super_key db1 kt user = ok (.Ok opt, db2) →
            ∃ g ke, opt = some (g, ke) ∧
              super_key.SuperKeyIdentifier.DatabaseId ke.id = (view k).id) ⦄ := by
  have hspec := super_key.SuperKeyManager.get_or_create_super_key_spec root walks view material
    hkdf kdf gcmOpen ops dropsGuard dropsRw self db user kt pw rw
    (Keystore2Verify.SpecStyle.spec_of_ok hload trivial)
    (fun _ _ hl => by rw [hload] at hl; have h := Result.ok_injective hl; cases h)
    (fun _ _ _ hl => by rw [hload] at hl; have h := Result.ok_injective hl; cases h)
    (fun db0' hl => by
      rw [hload] at hl
      have h := Result.ok_injective hl
      injection h with _ hdb
      subst hdb
      exact ⟨hcr_c, hcr_ret⟩)
  refine WP.spec_mono hspec ?_
  rintro ⟨res, self1, db1⟩ ⟨hself, hbody⟩
  refine ⟨hself, fun k hk => ?_⟩
  subst hk
  rcases hbody with ⟨_, _, hload_some, _⟩ | ⟨_, _, _, _, _, ⟨id, hid, hpost⟩, _⟩
  · rw [hload] at hload_some
    have h := Result.ok_injective hload_some
    cases h
  · refine ⟨fun db2 hnone => ?_, fun opt db2 hload2 => ?_⟩
    · obtain ⟨_, _, hsome, _⟩ := hpost (.Ok none) db2 hnone none rfl
      cases hsome
    · obtain ⟨g, ke, hopt, hke⟩ := hpost (.Ok opt) db2 hload2 opt rfl
      exact ⟨g, ke, hopt, by rw [hke, hid]⟩

/-- Against the exported `NewSuperKeyCreated` predicate: a returned database `db1` whose reload
gives a mismatched `ke.id ≠ id` is rejected. -/
theorem new_post_rejects_wrong_id_create (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (self : super_key.SuperKeyManager) (db db1 db2 : database.KeystoreDB)
    (user : utils.AndroidUserId) (kt : super_key.SuperKeyType)
    (pw : keystore2_crypto.Password) (rw : Option SuperKeyArc) (k : SuperKeyArc) (id : Std.I64)
    (g : database.KeyIdGuard) (ke : database.KeyEntry)
    (hid : (view k).id = .DatabaseId id)
    (hload2 : database.KeystoreDB.load_super_key db1 kt user = ok (.Ok (some (g, ke)), db2))
    (hne : ke.id ≠ id) :
    ¬ NewSuperKeyCreated view self db user kt pw rw k db1 := by
  rintro ⟨_, _, _, _, _, ⟨id', hid', hpost⟩, _⟩
  rw [hid] at hid'
  injection hid' with hid_eq
  subst hid_eq
  obtain ⟨_, ke', hsome, hke⟩ := hpost (.Ok (some (g, ke))) db2 hload2 (some (g, ke)) rfl
  injection hsome with hp
  injection hp with _ hke_eq
  subst hke_eq
  exact hne hke

private inductive ModelKey where
  | mk : super_key.SuperEncryptionAlgorithm → super_key.SuperKeyIdentifier →
      Option ModelKey → ModelKey

private def ModelKey.fields : ModelKey → SuperKeyFields ModelKey
  | .mk alg id rw => ⟨alg, id, rw⟩

/-- Parametric witness satisfying `CreateSuperKeyAssumption` with a stateful database model
showing `create` stores `(kt, user) ↦ 41#i64` and `load` reads back `41#i64 ≠ 99#i64`. -/
theorem get_or_create_test_premises_satisfiable :
    ∃ (K S D G E Err : Type) (view : K → SuperKeyFields K) (entryId : E → Std.I64)
      (load : D → super_key.SuperKeyType → utils.AndroidUserId →
        Result (core.result.Result (Option (G × E)) Err × D))
      (create : S → D → utils.AndroidUserId → super_key.SuperKeyType →
        keystore2_crypto.Password → Option K → Result (core.result.Result K Err × S × D)),
      CreateSuperKeyAssumption view entryId load create ∧
      (∃ db0, ∀ kt u, load db0 kt u = ok (.Ok none, db0)) ∧
      (∀ s db user kt pw rw, ∃ k s' db', create s db user kt pw rw = ok (.Ok k, s', db')) ∧
      (99#i64 : Std.I64) ≠ 41#i64 := by
  classical
  let DB := super_key.SuperKeyType → utils.AndroidUserId → Option Std.I64
  let loadM : DB → super_key.SuperKeyType → utils.AndroidUserId →
      Result (core.result.Result (Option (Unit × Std.I64)) ErrRoot × DB) :=
    fun db kt u => ok (.Ok ((db kt u).map (fun id => ((), id))), db)
  let createM : Unit → DB → utils.AndroidUserId → super_key.SuperKeyType →
      keystore2_crypto.Password → Option ModelKey →
      Result (core.result.Result ModelKey ErrRoot × Unit × DB) :=
    fun s db user kt _ rw =>
      ok (.Ok (.mk kt.algorithm (.DatabaseId 41#i64) rw), s,
        fun kt' u' => if kt' = kt ∧ u' = user then some 41#i64 else db kt' u')
  refine ⟨ModelKey, Unit, DB, Unit, Std.I64, ErrRoot, ModelKey.fields, id, loadM, createM,
    ?_, ⟨fun _ _ => none, fun _ _ => rfl⟩, fun _ _ _ _ _ _ => ⟨_, _, _, rfl⟩, by decide⟩
  intro s db user kt pw rw r s' db' h
  simp only [createM, Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨hr, -, hdb⟩ := h
  subst hr; subst hdb
  refine ⟨Subsingleton.elim _ _, fun k hk => ?_⟩
  cases hk
  refine ⟨rfl, ⟨41#i64, rfl, ?_⟩, rfl⟩
  intro r2 db2 hl opt hopt
  simp only [loadM, Result.ok.injEq, Prod.mk.injEq, and_self, ↓reduceIte, Option.map_some] at hl
  obtain ⟨rfl, -⟩ := hl
  cases hopt
  exact ⟨(), 41#i64, rfl, rfl⟩

end Keystore2Verify.Tests.SuperKey.GetOrCreatePostDb
