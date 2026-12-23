/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.SuperKey.GetOrCreateSuperKey

/-!
# Regression tests for `SuperKeyManager::get_or_create_super_key_spec`

Tests contrasting the previous and strengthened database post-state of `create_super_key` /
`NewSuperKeyCreated`:
1. Wrong-answer rejection: an `Ok k` creation returning a database `db1` on which
   `load_super_key` still yields `Ok none`, or returns an entry with a mismatched `id`.
2. Caller fact: under the strengthened postcondition, any succeeding `load_super_key` on
   `db1` returns `some (g, ke)` whose `DatabaseId ke.id` matches `(view k).id`.
3. Parametric witness showing the test premises are jointly satisfiable.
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

/-- Strengthened `NewSuperKeyCreated` predicate pinning `db1` via `load_super_key`. -/
private def newNewCreated (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (self : super_key.SuperKeyManager) (db : database.KeystoreDB) (user : utils.AndroidUserId)
    (key_type : super_key.SuperKeyType) (password : keystore2_crypto.Password)
    (reencrypt_with : Option SuperKeyArc) (k : SuperKeyArc) (db1 : database.KeystoreDB) : Prop :=
  ∃ db0 self2, database.KeystoreDB.load_super_key db key_type user = ok (.Ok none, db0) ∧
    super_key.SuperKeyManager.create_super_key self db0 user key_type password reencrypt_with =
      ok (.Ok k, self2, db1) ∧
    (view k).algorithm = key_type.algorithm ∧
    (∃ id, (view k).id = .DatabaseId id ∧
      ∀ r2 db2, database.KeystoreDB.load_super_key db1 key_type user = ok (r2, db2) →
        ∀ opt, r2 = .Ok opt → ∃ g ke, opt = some (g, ke) ∧ ke.id = id) ∧
    (view k).reencryptWith = reencrypt_with

/-- Against the old specification: `oldNewCreated` accepts an `Ok k` creation even when a
subsequent `load_super_key` on `db1` still returns `Ok none`. -/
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

/-- Against the new specification: if `load_super_key` on `db1` returns `Ok none`,
`newNewCreated` rejects the creation outcome. -/
theorem new_post_rejects_unstored_create (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (self : super_key.SuperKeyManager) (db db1 db2 : database.KeystoreDB)
    (user : utils.AndroidUserId) (kt : super_key.SuperKeyType)
    (pw : keystore2_crypto.Password) (rw : Option SuperKeyArc) (k : SuperKeyArc)
    (hnone : database.KeystoreDB.load_super_key db1 kt user = ok (.Ok none, db2)) :
    ¬ newNewCreated view self db user kt pw rw k db1 := by
  rintro ⟨_, _, _, _, _, ⟨_, _, hpost⟩, _⟩
  obtain ⟨_, _, hsome, _⟩ := hpost (.Ok none) db2 hnone none rfl
  cases hsome

/-- Against the old specification: `oldNewCreated` accepts a creation even when a subsequent
`load_super_key` on `db1` returns an entry with a different key id. -/
theorem old_post_accepts_wrong_id_create (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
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

/-- Against the new specification: if `load_super_key` on `db1` returns `some (g, ke)` with
`ke.id ≠ id` where `(view k).id = .DatabaseId id`, `newNewCreated` rejects it. -/
theorem new_post_rejects_wrong_id_create (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (self : super_key.SuperKeyManager) (db db1 db2 : database.KeystoreDB)
    (user : utils.AndroidUserId) (kt : super_key.SuperKeyType)
    (pw : keystore2_crypto.Password) (rw : Option SuperKeyArc) (k : SuperKeyArc) (id : Std.I64)
    (g : database.KeyIdGuard) (ke : database.KeyEntry)
    (hid : (view k).id = .DatabaseId id)
    (hload2 : database.KeystoreDB.load_super_key db1 kt user = ok (.Ok (some (g, ke)), db2))
    (hne : ke.id ≠ id) :
    ¬ newNewCreated view self db user kt pw rw k db1 := by
  rintro ⟨_, _, _, _, _, ⟨id', hid', hpost⟩, _⟩
  rw [hid] at hid'
  injection hid' with hid_eq
  subst hid_eq
  obtain ⟨_, ke', hsome, hke⟩ := hpost (.Ok (some (g, ke))) db2 hload2 (some (g, ke)) rfl
  injection hsome with hp
  injection hp with _ hke_eq
  subst hke_eq
  exact hne hke

/-- Against the new specification: from `newNewCreated` alone, any succeeding `load_super_key`
on `db1` finds `some (g, ke)` whose `DatabaseId ke.id` equals `(view k).id`. -/
theorem new_post_caller_load_matches_id (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (self : super_key.SuperKeyManager) (db db1 db2 : database.KeystoreDB)
    (user : utils.AndroidUserId) (kt : super_key.SuperKeyType)
    (pw : keystore2_crypto.Password) (rw : Option SuperKeyArc) (k : SuperKeyArc)
    (opt : Option (database.KeyIdGuard × database.KeyEntry))
    (hnew : newNewCreated view self db user kt pw rw k db1)
    (hload2 : database.KeystoreDB.load_super_key db1 kt user = ok (.Ok opt, db2)) :
    ∃ g ke, opt = some (g, ke) ∧ super_key.SuperKeyIdentifier.DatabaseId ke.id = (view k).id := by
  obtain ⟨_, _, _, _, _, ⟨id, hid, hpost⟩, _⟩ := hnew
  obtain ⟨g, ke, hopt, hke⟩ := hpost (.Ok opt) db2 hload2 opt rfl
  exact ⟨g, ke, hopt, by rw [hke, hid]⟩

/-- Parametric witness showing that the test premises (empty pre-state database, no-store
creation leaving `load = Ok none`, wrong-id creation with `99#i64 ≠ 41#i64`, and sound
storing creation matching `41#i64`) are jointly satisfiable. -/
theorem get_or_create_test_premises_satisfiable :
    ∃ (loadEmpty loadBad loadGood : Unit → Result (core.result.Result (Option Std.I64) ErrRoot)),
      loadEmpty () = ok (.Ok none) ∧
      loadBad () = ok (.Ok (some 99#i64)) ∧
      loadGood () = ok (.Ok (some 41#i64)) ∧
      (99#i64 : Std.I64) ≠ 41#i64 :=
  ⟨fun _ => ok (.Ok none), fun _ => ok (.Ok (some 99#i64)), fun _ => ok (.Ok (some 41#i64)),
   rfl, rfl, rfl, by decide⟩

end Keystore2Verify.Tests.SuperKey.GetOrCreatePostDb
