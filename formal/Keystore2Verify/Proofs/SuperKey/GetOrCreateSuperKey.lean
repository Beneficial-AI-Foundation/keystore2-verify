import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorems for `SuperKeyManager::get_or_create_super_key`

`get_or_create_super_key` loads the super key of a user from the database, or creates it when the
database has none. The spec theorem gives the paths of the function that return: a key that is
found, a key that is created, and the errors of the load, the extraction and the creation. The
panics of the load and of the creation are separate statements.

Source: "keystore2/src/super_key.rs"
-/

namespace keystore2.super_key.SuperKeyManager
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey

/-! `KeystoreDB::load_super_key` is a database call that the translation keeps opaque; the
statements pin its arguments and take its outcome as a hypothesis (a boundary).
`extract_super_key_from_key_entry` and `create_super_key` are items of keystore2 that the
translation keeps opaque; the statements use their contracts (`ExtractSuperKeyContract`,
`CreateSuperKeyContract`) and observe the fields of the key through `view` (and, in the contract of
the extraction, its key bytes through `material`). The caller must hold
the lock on the manager (a comment in the Rust source, not code). When the load returns a key, the
guard of its key id is dropped at the end of the call: the drop locks the mutex of the key id lock
and panics when it is poisoned (database.rs:629-635), so these statements take the premise
`dropsGuard g` that the drop returns (idealisation I1). When the load fails or returns an error, the
method drops the key `reencrypt_with` that it owns unused; the statements of these two paths take
the premise `ReencryptDropReturns dropsRw reencrypt_with` that this drop returns (it holds for
`None`, and when another strong reference to the key lives, as at the call super_key.rs:864-870). -/

/-- **Spec theorem for `keystore2::super_key::{keystore2::super_key::SuperKeyManager}::get_or_create_super_key`**

boundary(KeystoreDB::load_super_key): the statement pins the arguments `key_type` and `user`
and the outcome of the load.
dropped effect: when the load returns a key, the guard `g` of the key id is dropped, which unlocks
the key id; the model does not represent the drop (idealisation I1). The key `reencrypt_with`, if
any, is dropped unused when the load returns an error, and is dropped when the extraction or
`create_super_key`, to which the method passes it, returns its error; when that is its last strong
reference, its key bytes are zeroed and unlocked (the destructor of `ZVec`, crypto/zvec.rs:74-89;
at the call super_key.rs:864-870 the caller keeps another strong reference), and the drop of its
own chain of keys to re-encrypt with need not return (`ReencryptDropReturns`); the model does not
represent the drop (idealisation I1).
conditional: the manager is returned unchanged on every path. If `db.load_super_key(key_type,
user)` returns a key (`Some((g, ke))`, new database `db1`) and `extract_super_key_from_key_entry`
returns `Ok(k)`, the function returns `Ok(k)` and `db1`; the key has the algorithm of `key_type`,
the identifier `DatabaseId(ke.id)` and `reencrypt_with`. If the load returns a key and the
extraction returns an error `x`, the function returns an error with the same root cause (no
context) and `db1`; by the contract of the extraction, the root cause is
`Error::Rc(VALUE_CORRUPTED)` when the entry has no password-protected blob (`PasswordBlob`), and a
`keystore2_crypto` error otherwise. If the load returns `None` (new database `db0`) and `create_super_key(self, db0, user,
key_type, password, reencrypt_with)` returns `Ok(k)` with the database `db1`, the function returns
`Ok(k)` and `db1`; the key has the algorithm of `key_type`, an identifier `DatabaseId(id)` and
`reencrypt_with`. If the creation returns an error `x` with the database `db1`, the function
returns an error with the root cause of `x` and `db1`. If the load returns an error `x` (new
database `db1`), the function returns an error with the same root cause (the `?` adds no context)
and `db1`; in the Rust source this path returns before the extraction.
Hypotheses: the load returns (its panic is `SuperKeyManager_get_or_create_super_key_load_fails`).
Only when the load returns an error: the drop of `reencrypt_with` returns
(`ReencryptDropReturns dropsRw reencrypt_with`; it does for `None`, and at the call
super_key.rs:864-870, where the caller keeps another strong reference). Only when the load returns
a key `Some((g, ke))`: the contract of the extraction (`ExtractSuperKeyContract`), `dropsGuard g`,
and the extraction returns (a panic in it is not stated). Only when the load returns `None`: the
contract of `create_super_key`, and the creation returns (its panic is
`SuperKeyManager_get_or_create_super_key_create_fails`).
Intent: the doc comment super_key.rs:795 (a key that exists is fetched from the database, and a key
that does not exist is created), the fields of `SuperKey` (super_key.rs:169-179), the comment
super_key.rs:776-777 and the code super_key.rs:787-792.
Intent: the code super_key.rs:815 (the result of the creation is returned as it is).
Intent: the `?` at super_key.rs:806 (a failed load is passed on to the caller; no key is
extracted or created).
Intent: the `?` at super_key.rs:813 (a key that exists but cannot be extracted is an error; no new
key is created) and the error super_key.rs:582 (an entry without a complete password-protected blob
is `VALUE_CORRUPTED`). -/
@[step]
theorem get_or_create_super_key_spec (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (material : SuperKeyArc → List Std.U8) (hkdf kdf : KdfFn) (gcmOpen : GcmOpenFn)
    (ops : ExtractOps) (dropsGuard : database.KeyIdGuard → Prop) (dropsRw : SuperKeyArc → Prop)
    (self : SuperKeyManager) (db : database.KeystoreDB) (user : utils.AndroidUserId)
    (key_type : SuperKeyType) (password : keystore2_crypto.Password)
    (reencrypt_with : Option SuperKeyArc)
    (hload : database.KeystoreDB.load_super_key db key_type user ⦃ fun _ => True ⦄)
    (hrw : ∀ x db1, database.KeystoreDB.load_super_key db key_type user = ok (.Err x, db1) →
      ReencryptDropReturns dropsRw reencrypt_with)
    (hext : ∀ g ke db1,
      database.KeystoreDB.load_super_key db key_type user = ok (.Ok (some (g, ke)), db1) →
      ExtractSuperKeyContract view material walks root hkdf kdf gcmOpen ops ∧ dropsGuard g ∧
      extract_super_key_from_key_entry key_type.algorithm ke password reencrypt_with
        ⦃ fun _ => True ⦄)
    (hcreate : ∀ db1, database.KeystoreDB.load_super_key db key_type user = ok (.Ok none, db1) →
      CreateSuperKeyContract view ∧
      create_super_key self db1 user key_type password reencrypt_with ⦃ fun _ => True ⦄) :
    get_or_create_super_key self db user key_type password reencrypt_with ⦃
        ((res : core.result.Result SuperKeyArc anyhow.Error), (self1 : SuperKeyManager),
         (db1 : database.KeystoreDB)) =>
      self1 = self ∧
      (match res with
      | .Ok k =>
          ExistingSuperKeyLoaded view db user key_type password reencrypt_with k db1 ∨
          NewSuperKeyCreated view self db user key_type password reencrypt_with k db1
      | .Err e =>
          SuperKeyLoadFailed root db user key_type e db1 ∨
          ExistingSuperKeyExtractFailed root db user key_type password reencrypt_with e db1 ∨
          NewSuperKeyCreateFailed root self db user key_type password reencrypt_with e db1) ⦄ := by
  let _ := hrw
  obtain ⟨⟨rload, db1⟩, hload_eq, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hload
  cases rload with
  | Err x =>
    apply Keystore2Verify.SpecStyle.spec_of_ok
    · unfold get_or_create_super_key
      simp [hload_eq, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      rfl
    · exact ⟨rfl, Or.inl ⟨x, hload_eq, rfl⟩⟩
  | Ok opt =>
    cases opt with
    | none =>
      obtain ⟨hcr_c, hcr_spec⟩ := hcreate db1 hload_eq
      obtain ⟨⟨rcr, self2, db2⟩, hcr_eq, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hcr_spec
      obtain ⟨hself2, hcr_ok⟩ := hcr_c self db1 user key_type password reencrypt_with rcr self2 db2 hcr_eq
      cases rcr with
      | Ok k =>
        obtain ⟨halg, hid, hrw'⟩ := hcr_ok k rfl
        apply Keystore2Verify.SpecStyle.spec_of_ok
        · unfold get_or_create_super_key
          simp [hload_eq, core.result.Result.Insts.CoreOpsTry.branch, hcr_eq]
          rfl
        · exact ⟨hself2, Or.inr ⟨db1, self2, hload_eq, hcr_eq, halg, hid, hrw'⟩⟩
      | Err x =>
        apply Keystore2Verify.SpecStyle.spec_of_ok
        · unfold get_or_create_super_key
          simp [hload_eq, core.result.Result.Insts.CoreOpsTry.branch, hcr_eq]
          rfl
        · exact ⟨hself2, Or.inr (Or.inr ⟨db1, self2, x, hload_eq, hcr_eq, rfl⟩)⟩
    | some p =>
      obtain ⟨g, ke⟩ := p
      obtain ⟨hext_c, _, hext_spec⟩ := hext g ke db1 hload_eq
      obtain ⟨rext, hext_eq, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hext_spec
      obtain ⟨hext_ok, hext_err, -⟩ := hext_c key_type.algorithm ke password reencrypt_with rext hext_eq
      cases rext with
      | Ok k =>
        obtain ⟨_, hview⟩ := hext_ok k rfl
        apply Keystore2Verify.SpecStyle.spec_of_ok
        · unfold get_or_create_super_key
          simp [hload_eq, core.result.Result.Insts.CoreOpsTry.branch, hext_eq]
          rfl
        · exact ⟨rfl, Or.inl ⟨g, ke, hload_eq, hext_eq, hview⟩⟩
      | Err x =>
        obtain ⟨_, hnpb, hpb⟩ := hext_err x rfl
        apply Keystore2Verify.SpecStyle.spec_of_ok
        · unfold get_or_create_super_key
          simp [hload_eq, core.result.Result.Insts.CoreOpsTry.branch, hext_eq,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          rfl
        · exact ⟨rfl, Or.inr (Or.inl ⟨g, ke, x, hload_eq, hext_eq, rfl, hnpb, hpb⟩)⟩

end keystore2.super_key.SuperKeyManager

namespace Keystore2Verify.SuperKey
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.Globals

/-- boundary(KeystoreDB::load_super_key): the statement pins the arguments `key_type` and `user`
and the failure of the load.
dropped effect: the key `reencrypt_with`, if any, which the method owns, is dropped unused while
the panic unwinds; when that is its last strong reference, its key bytes are zeroed and unlocked
(the destructor of `ZVec`, crypto/zvec.rs:74-89), and the drop of its own chain of keys to
re-encrypt with need not return (`ReencryptDropReturns`); the model does not represent the drop
(idealisation I1), so the statement takes the premise that the drop returns.
conditional: if `db.load_super_key(key_type, user)` fails with `er` (a panic) and the drop of
`reencrypt_with` while the panic unwinds returns (`ReencryptDropReturns dropsRw reencrypt_with`),
the function fails with `er`. In the Rust source this path ends before the extraction and the
creation. Hypotheses: the outcome of the load; the drop of `reencrypt_with` returns (it does for
`None`, and at the call super_key.rs:864-870, where the caller keeps another strong reference).
Intent: the code super_key.rs:806 (the load is the first call, and the method does not catch a
panic). -/
theorem SuperKeyManager_get_or_create_super_key_load_fails
    (self : super_key.SuperKeyManager) (db : database.KeystoreDB)
    (user : utils.AndroidUserId) (key_type : super_key.SuperKeyType)
    (password : keystore2_crypto.Password) (reencrypt_with : Option SuperKeyArc)
    (dropsRw : SuperKeyArc → Prop) (hrw : ReencryptDropReturns dropsRw reencrypt_with) (er : Error)
    (hload : database.KeystoreDB.load_super_key db key_type user = fail er) :
    super_key.SuperKeyManager.get_or_create_super_key self db user key_type password
      reencrypt_with = fail er := by
  let _ := hrw
  unfold super_key.SuperKeyManager.get_or_create_super_key
  simp [hload]

/-- boundary(KeystoreDB::load_super_key): the statement pins the arguments `key_type` and `user`
and the outcome of the load.
dropped effect: the key `reencrypt_with`, if any, which the method passes to `create_super_key`, is
dropped while the panic unwinds;
when that is its last strong reference, its key bytes are zeroed and unlocked (the destructor of
`ZVec`, crypto/zvec.rs:74-89; at the call super_key.rs:864-870 the caller keeps another strong
reference); the model does not represent the drop (idealisation I1).
conditional: if the load returns `None` (new database `db1`) and `create_super_key` fails with `er`
(a panic), the function fails with `er`. Hypotheses: the outcomes of the two calls.
Intent: the code super_key.rs:815 (the creation is the last call, and the method does not catch a
panic). -/
theorem SuperKeyManager_get_or_create_super_key_create_fails
    (self : super_key.SuperKeyManager) (db db1 : database.KeystoreDB)
    (user : utils.AndroidUserId) (key_type : super_key.SuperKeyType)
    (password : keystore2_crypto.Password) (reencrypt_with : Option SuperKeyArc) (er : Error)
    (hload : database.KeystoreDB.load_super_key db key_type user = ok (.Ok none, db1))
    (hcreate : super_key.SuperKeyManager.create_super_key self db1 user key_type password
      reencrypt_with = fail er) :
    super_key.SuperKeyManager.get_or_create_super_key self db user key_type password
      reencrypt_with = fail er := by
  unfold super_key.SuperKeyManager.get_or_create_super_key
  simp [hload, core.result.Result.Insts.CoreOpsTry.branch, hcreate]

end Keystore2Verify.SuperKey
