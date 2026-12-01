import Keystore2Verify.Specs.Defs.SuperKey

namespace Keystore2Verify.SuperKey
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.Globals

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

/-- boundary(KeystoreDB::load_super_key): the statement pins the arguments `key_type` and `user`
and the outcome of the load.
dropped effect: the guard `g` of the key id is dropped, which unlocks the key id; the model does not
represent the drop (idealisation I1).
conditional: if `db.load_super_key(key_type, user)` returns a key (`Some((g, ke))`, new
database `db1`) and `extract_super_key_from_key_entry` returns `Ok(k)`, the function returns
`Ok(k)`, the manager `self` unchanged and `db1`. The key has the algorithm of `key_type`, the
identifier `DatabaseId(ke.id)` and `reencrypt_with`. Hypotheses: the outcomes of the two calls;
the contract of the extraction; `dropsGuard g`.
Intent: the doc comment super_key.rs:795 (a key that exists is fetched from the database) and the
fields of `SuperKey` (super_key.rs:169-179). -/
theorem SuperKeyManager_get_or_create_super_key_found (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (material : SuperKeyArc → List Std.U8) (hkdf kdf : KdfFn) (gcmOpen : GcmOpenFn)
    (ops : ExtractOps) (hxc : ExtractSuperKeyContract view material walks root hkdf kdf gcmOpen ops)
    (dropsGuard : database.KeyIdGuard → Prop)
    (self : super_key.SuperKeyManager) (db db1 : database.KeystoreDB)
    (user : utils.AndroidUserId) (key_type : super_key.SuperKeyType)
    (password : keystore2_crypto.Password) (reencrypt_with : Option SuperKeyArc)
    (g : database.KeyIdGuard) (ke : database.KeyEntry) (k : SuperKeyArc)
    (hload : database.KeystoreDB.load_super_key db key_type user = ok (.Ok (some (g, ke)), db1))
    (hgd : dropsGuard g)
    (hext : super_key.SuperKeyManager.extract_super_key_from_key_entry key_type.algorithm ke
      password reencrypt_with = ok (.Ok k)) :
    super_key.SuperKeyManager.get_or_create_super_key self db user key_type password
      reencrypt_with = ok (.Ok k, self, db1) ∧
    view k = ⟨key_type.algorithm, .DatabaseId ke.id, reencrypt_with⟩ := by
  sorry

/-- boundary(KeystoreDB::load_super_key): the statement pins the arguments `key_type` and `user`
and the outcome of the load.
conditional: if `db.load_super_key(key_type, user)` returns `None` (new database `db1`) and
`create_super_key(self, db1, user, key_type, password, reencrypt_with)` returns `Ok(k)` with the
manager `self2` and the database `db2`, the function returns `Ok(k)`, the manager `self`
unchanged and `db2`. The key has the algorithm of `key_type`, an identifier `DatabaseId(id)` and
`reencrypt_with`. Hypotheses: the outcomes of the two calls; the contract of `create_super_key`.
Intent: the doc comment super_key.rs:795 (a key that does not exist is created), the comment
super_key.rs:776-777 and the code super_key.rs:787-792. -/
theorem SuperKeyManager_get_or_create_super_key_create
    (view : SuperKeyArc → SuperKeyFields SuperKeyArc) (hcc : CreateSuperKeyContract view)
    (self self2 : super_key.SuperKeyManager) (db db1 db2 : database.KeystoreDB)
    (user : utils.AndroidUserId) (key_type : super_key.SuperKeyType)
    (password : keystore2_crypto.Password) (reencrypt_with : Option SuperKeyArc)
    (k : SuperKeyArc)
    (hload : database.KeystoreDB.load_super_key db key_type user = ok (.Ok none, db1))
    (hcreate : super_key.SuperKeyManager.create_super_key self db1 user key_type password
      reencrypt_with = ok (.Ok k, self2, db2)) :
    super_key.SuperKeyManager.get_or_create_super_key self db user key_type password
      reencrypt_with = ok (.Ok k, self, db2) ∧
    (view k).algorithm = key_type.algorithm ∧ (∃ id, (view k).id = .DatabaseId id) ∧
    (view k).reencryptWith = reencrypt_with := by
  sorry

/-- boundary(KeystoreDB::load_super_key): the statement pins the arguments `key_type` and `user`
and the outcome of the load.
dropped effect: the key `reencrypt_with`, if any, which the method passes to `create_super_key`, is
dropped when the creation returns its error;
when that is its last strong reference, its key bytes are zeroed and unlocked (the destructor of
`ZVec`, crypto/zvec.rs:74-89; at the call super_key.rs:864-870 the caller keeps another strong
reference); the model does not represent the drop (idealisation I1).
conditional: if `db.load_super_key(key_type, user)` returns `None` (new database `db1`) and
`create_super_key(self, db1, user, key_type, password, reencrypt_with)` returns an error `e` with
the manager `self2` and the database `db2`, the function returns an error with the root cause of
`e`, the manager `self` unchanged and `db2`. Hypotheses: the outcomes of the two calls; the
contract of `create_super_key`.
Intent: the code super_key.rs:815 (the result of the creation is returned as it is). -/
theorem SuperKeyManager_get_or_create_super_key_create_error (root : anyhow.Error → ErrRoot)
    (view : SuperKeyArc → SuperKeyFields SuperKeyArc) (hcc : CreateSuperKeyContract view)
    (self self2 : super_key.SuperKeyManager) (db db1 db2 : database.KeystoreDB)
    (user : utils.AndroidUserId) (key_type : super_key.SuperKeyType)
    (password : keystore2_crypto.Password) (reencrypt_with : Option SuperKeyArc)
    (e : anyhow.Error)
    (hload : database.KeystoreDB.load_super_key db key_type user = ok (.Ok none, db1))
    (hcreate : super_key.SuperKeyManager.create_super_key self db1 user key_type password
      reencrypt_with = ok (.Err e, self2, db2)) :
    ∃ e', super_key.SuperKeyManager.get_or_create_super_key self db user key_type password
      reencrypt_with = ok (.Err e', self, db2) ∧ root e' = root e := by
  sorry

/-- boundary(KeystoreDB::load_super_key): the statement pins the arguments `key_type` and `user`
and the outcome of the load.
dropped effect: the key `reencrypt_with`, if any, which the method owns, is dropped unused when the
method returns; when that is its last strong reference, its key bytes are zeroed and unlocked (the
destructor of `ZVec`, crypto/zvec.rs:74-89), and the drop of its own chain of keys to re-encrypt
with need not return (`ReencryptDropReturns`); the model does not represent the drop
(idealisation I1), so the statement takes the premise that the drop returns.
conditional: if `db.load_super_key(key_type, user)` returns an error (new database `db1`) and the
drop of `reencrypt_with` returns (`ReencryptDropReturns dropsRw reencrypt_with`), the function
returns an error with the same root cause (the `?` adds no context), the manager `self` unchanged
and `db1`. In the Rust source this path returns before the extraction. Hypotheses: the outcome of
the load; the drop of `reencrypt_with` returns (it does for `None`, and at the call
super_key.rs:864-870, where the caller keeps another strong reference).
Intent: the `?` at super_key.rs:806 (a failed load is passed on to the caller; no key is
extracted or created). -/
theorem SuperKeyManager_get_or_create_super_key_load_error (root : anyhow.Error → ErrRoot)
    (self : super_key.SuperKeyManager) (db db1 : database.KeystoreDB)
    (user : utils.AndroidUserId) (key_type : super_key.SuperKeyType)
    (password : keystore2_crypto.Password) (reencrypt_with : Option SuperKeyArc)
    (dropsRw : SuperKeyArc → Prop) (hrw : ReencryptDropReturns dropsRw reencrypt_with)
    (e : anyhow.Error)
    (hload : database.KeystoreDB.load_super_key db key_type user = ok (.Err e, db1)) :
    ∃ e', super_key.SuperKeyManager.get_or_create_super_key self db user key_type password
      reencrypt_with = ok (.Err e', self, db1) ∧ root e' = root e := by
  sorry

/-- boundary(KeystoreDB::load_super_key): the statement pins the arguments `key_type` and `user`
and the outcome of the load.
dropped effect: the guard `g` of the key id is dropped, which unlocks the key id; the model does not
represent the drop (idealisation I1). The key `reencrypt_with`, if any, which the method passes to
the extraction, is dropped when the extraction returns its error; when that is its last strong
reference, its key bytes are zeroed and unlocked (the destructor of `ZVec`, crypto/zvec.rs:74-89; at
the call super_key.rs:864-870 the caller keeps another strong reference); the model does not
represent the drop (I1).
conditional: if the load returns a key and `extract_super_key_from_key_entry` returns an error
`e`, the function returns an error with the same root cause (no context), the manager `self`
unchanged and `db1`; by the contract of the extraction, the root cause is
`Error::Rc(VALUE_CORRUPTED)` when the entry has no password-protected blob (`PasswordBlob`), and a
`keystore2_crypto` error otherwise. Hypotheses: the outcomes of the two calls; the contract of the
extraction (`ExtractSuperKeyContract`); `dropsGuard g`.
Intent: the `?` at super_key.rs:813 (a key that exists but cannot be extracted is an error; no new
key is created) and the error super_key.rs:582 (an entry without a complete password-protected blob
is `VALUE_CORRUPTED`). -/
theorem SuperKeyManager_get_or_create_super_key_extract_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (material : SuperKeyArc → List Std.U8) (hkdf kdf : KdfFn) (gcmOpen : GcmOpenFn)
    (ops : ExtractOps) (hxc : ExtractSuperKeyContract view material walks root hkdf kdf gcmOpen ops)
    (dropsGuard : database.KeyIdGuard → Prop)
    (self : super_key.SuperKeyManager) (db db1 : database.KeystoreDB)
    (user : utils.AndroidUserId) (key_type : super_key.SuperKeyType)
    (password : keystore2_crypto.Password) (reencrypt_with : Option SuperKeyArc)
    (g : database.KeyIdGuard) (ke : database.KeyEntry) (e : anyhow.Error)
    (hload : database.KeystoreDB.load_super_key db key_type user = ok (.Ok (some (g, ke)), db1))
    (hgd : dropsGuard g)
    (hext : super_key.SuperKeyManager.extract_super_key_from_key_entry key_type.algorithm ke
      password reencrypt_with = ok (.Err e)) :
    ∃ e', super_key.SuperKeyManager.get_or_create_super_key self db user key_type password
      reencrypt_with = ok (.Err e', self, db1) ∧ root e' = root e ∧
      (¬ PasswordBlob ke → root e' = valueCorrupted) ∧
      (PasswordBlob ke → ∃ c, root e' = ErrRoot.crypto c) := by
  sorry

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
  sorry

/-- boundary(KeystoreDB::load_super_key): the statement pins the arguments `key_type` and `user`
and the outcome of the load.
dropped effect: the guard `g` of the key id is dropped while the panic unwinds, which unlocks the
key id; the model does not represent the drop (idealisation I1). The key `reencrypt_with`, if any,
which the method passes to the extraction, is dropped while the panic unwinds; when that is its
last strong reference, its key bytes are zeroed and unlocked (the destructor of `ZVec`,
crypto/zvec.rs:74-89; at the call super_key.rs:864-870 the caller keeps another strong reference);
the model does not represent the drop (I1).
conditional: if the load returns a key and `extract_super_key_from_key_entry` fails with `er` (a
panic), the function fails with `er`. Hypotheses: the outcomes of the two calls; `dropsGuard g`
(the drop of the guard returns, so the panic is not turned into an abort).
Intent: the code super_key.rs:808-813 (the method does not catch a panic of the extraction). -/
theorem SuperKeyManager_get_or_create_super_key_extract_fails
    (dropsGuard : database.KeyIdGuard → Prop)
    (self : super_key.SuperKeyManager) (db db1 : database.KeystoreDB)
    (user : utils.AndroidUserId) (key_type : super_key.SuperKeyType)
    (password : keystore2_crypto.Password) (reencrypt_with : Option SuperKeyArc)
    (g : database.KeyIdGuard) (ke : database.KeyEntry) (er : Error)
    (hload : database.KeystoreDB.load_super_key db key_type user = ok (.Ok (some (g, ke)), db1))
    (hgd : dropsGuard g)
    (hext : super_key.SuperKeyManager.extract_super_key_from_key_entry key_type.algorithm ke
      password reencrypt_with = fail er) :
    super_key.SuperKeyManager.get_or_create_super_key self db user key_type password
      reencrypt_with = fail er := by
  sorry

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
  sorry

end Keystore2Verify.SuperKey
