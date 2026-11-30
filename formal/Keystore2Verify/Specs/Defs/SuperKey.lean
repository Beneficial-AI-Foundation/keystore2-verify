import Keystore2Verify.Specs.Defs.Globals
import Keystore2Verify.Specs.Defs.Permission

/-! # Definitions for the statements about `super_key.rs`

The hash maps of the blob metadata and of the super key manager, and the `Arc` and `Option` helpers
that the translated functions call. The general assumptions are in `Specs.Defs.Globals`. Nothing
here is an axiom. -/

namespace Keystore2Verify.SuperKey
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.Globals
open alloc.alloc.Global
open alloc.sync.Arc
open alloc.sync.Arc.Insts
open core.option
open std.collections.hash.map
open std.collections.hash.map.HashMapKVSGlobal.Insts
open std.hash.random.RandomState
open utils.AndroidUserId

/-! ## Blob metadata -/

/-- The entries of the map of a `BlobMetaData`, by tag. -/
abbrev MetaEntries : Type := Entries Std.I64 database.BlobMetaEntry

open std.hash.random.RandomState.Insts renaming CoreHashBuildHasherDefaultHasher → rsHasher
open core.borrow.Borrow renaming Blanket → borrowSelf

/-- `HashMap::get` on the map of a `BlobMetaData`. -/
abbrev MetaGetSpec (ents : MetaEntries) : Prop :=
  HashMapGetAssumption ents
    (HashMap.get core.cmp.EqI64 I64.Insts.CoreHashHash rsHasher
      (borrowSelf Std.I64) I64.Insts.CoreHashHash core.cmp.EqI64)

/-- `HashMap::insert` on the map of a `BlobMetaData`. -/
abbrev MetaInsertSpec (ents : MetaEntries) : Prop :=
  HashMapInsertAssumption ents
    (HashMap.insert core.cmp.EqI64 I64.Insts.CoreHashHash rsHasher)

/-- The metadata `m` is the metadata `m0` with the entries `new` added: the entries of `m` are
those of `new` and those of `m0` whose tag is not the tag of an entry of `new`. The tags are the
numbers that the macro in `database.rs` gives in declaration order: `EncryptedBy` 0, `Salt` 1,
`Iv` 2, `AeadTag` 3, `KmUuid` 4, `PublicKey` 5, `MaxBootLevel` 6. The list `new` has distinct
tags, and `m` has one entry for each tag, so this fixes the entries of `m` up to their order. -/
def MetaEntriesAre (ents : MetaEntries) (m0 m : database.BlobMetaData)
    (new : List (Std.I64 × database.BlobMetaEntry)) : Prop :=
  NodupKeys new ∧ NodupKeys (ents m.data) ∧
  ∀ e, e ∈ ents m.data ↔ e ∈ new ∨ (e ∈ ents m0.data ∧ e.1 ∉ new.map Prod.fst)

/-! ## The super key manager -/

/-- A super key behind an `Arc`. -/
abbrev SuperKeyArc : Type := alloc.sync.Arc super_key.SuperKey

/-- Assumption about the clone of an `Arc` of a super key (register record
`ks2-ext-alloc-sync-arc-insts-corecloneclone-clone`). The call never panics and returns the same
`Arc`. Idealisation: the count of references does not overflow. -/
def ArcCloneSpec : Prop :=
  ∀ a : SuperKeyArc,
    CoreCloneClone.clone
      Insts.CoreAllocAllocatorClone a = ok a

/-- Assumption about `Option::cloned` at an `Arc` of a super key (register record
`ks2-ext-core-option-optionshared0t-cloned`). The call never panics and returns the same option:
the `Arc` inside is the same. Idealisation: the count of references does not overflow. -/
def OptionClonedArcSpec : Prop :=
  ∀ o : Option SuperKeyArc,
    OptionShared0T.cloned
      (Insts.CoreCloneClone super_key.SuperKey
        Insts.CoreAllocAllocatorClone) o = ok o

/-- The user keys: the entries of the map `user_keys` of the manager state. -/
abbrev UserKeyEntries : Type := Entries utils.AndroidUserId super_key.UserSuperKeys

/-- `HashMap::get` on `user_keys`. -/
abbrev UserKeysGetSpec (ents : UserKeyEntries) : Prop :=
  HashMapGetAssumption ents
    (HashMap.get Insts.CoreCmpEq
      Insts.CoreHashHash rsHasher (borrowSelf utils.AndroidUserId)
      Insts.CoreHashHash Insts.CoreCmpEq)

open super_key.SuperKeyManager.get_credential_encrypted_key_by_user_id_internal.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared0UserSuperKeysOptionArcSuperKey → credentialFnOnce in
/-- `Option::and_then` at the call of `get_credential_encrypted_key_by_user_id_internal`: the
shared assumption `ExternalsMore.OptionAndThenAssumption` at this closure, which captures nothing
(`DropSafe.captureless`).
Domain: the closure of `get_credential_encrypted_key_by_user_id_internal`; call sites:
super_key.rs:429. -/
abbrev CredentialAndThenSpec : Prop :=
  ExternalsMore.OptionAndThenAssumption credentialFnOnce (Option.and_then credentialFnOnce)

/-- The assumption for `Default::default` that makes the map `user_keys`. -/
abbrev UserKeysEmptySpec (ents : UserKeyEntries) : Prop :=
  HashMapDefaultEmptySpec utils.AndroidUserId super_key.UserSuperKeys ents

/-- The assumption for `Default::default` that makes the map `key_index`. -/
abbrev KeyIndexEmptySpec
    (ents : Entries Std.I64 (alloc.sync.Weak super_key.SuperKey alloc.alloc.Global)) : Prop :=
  HashMapDefaultEmptySpec Std.I64 (alloc.sync.Weak super_key.SuperKey alloc.alloc.Global) ents

/-! ## Context calls -/

open core.result.Result.Insts.AnyhowContext in
open anyhow.context.ext.StdError renaming Blanket → StdBlanket in
open keystore2_crypto.error.Error.Insts renaming CoreErrorError → CryptoErrorError in
/-- A call `r.context("..")` with a `&str` message on a result that holds a `T` and a crypto
error. The root cause of the new error is the crypto error, and an `Ok` stays `Ok`. -/
abbrev CryptoStrCtxSpec (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ResultContextLaw (fun x => ErrRoot.crypto x) root
    (context (T := T) (StdBlanket CryptoErrorError)
      (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay))

/-! ## Contracts of the opaque functions of `super_key.rs` and of `BlobMetaData::new` -/

/-- Unproved assumption about keystore2 code: `BlobMetaData::new` (record
`ks2-ext-database-blobmetadata-new`), made by the macro `impl_metadata!` (database/utils.rs:219-221,
`Self { data: HashMap::new() }`): `ExternalsMore.EmptyCollectionAssumption` at the opaque function,
with the observation `ents` of the entries of the map. If the hasher seed is available, the call
never panics and returns metadata with no entry. Idealisation: an empty table does not allocate.
Intent: the doc comment database/utils.rs:218 (a new, empty instance) and `HashMap::new`
(std/src/collections/hash/map.rs: an empty map).
Domain: the hasher `RandomState`; call sites: super_key.rs:597. -/
def BlobMetaDataNewSpec (ents : MetaEntries) : Prop :=
  ExternalsMore.EmptyCollectionAssumption (fun m : database.BlobMetaData => ents m.data = [])
    database.BlobMetaData.new

/-- The fields of a super key that the statements observe: its algorithm, its identifier and the
key that it is re-encrypted with (super_key.rs:169-179). The translation keeps `SuperKey` opaque, so
a statement observes the fields of the key behind an `Arc` through a parameter
`view : SuperKeyArc → SuperKeyFields SuperKeyArc`. The key material (`key`, a `ZVec`) is not
observed. -/
structure SuperKeyFields (K : Type) where
  algorithm : super_key.SuperEncryptionAlgorithm
  id : super_key.SuperKeyIdentifier
  reencryptWith : Option K

/-- The metadata `md` says that its blob is encrypted with a key derived from a password and has a
salt, an IV and an AEAD tag: the four getters that `extract_super_key_from_key_entry` reads
(super_key.rs:542-545) give `Some`, the first one `Some(Password)`. -/
def PasswordProtected (md : database.BlobMetaData) : Prop :=
  md.encrypted_by = ok (some .Password) ∧ (∃ s, md.salt = ok (some s)) ∧
    (∃ iv, md.iv = ok (some iv)) ∧ ∃ t, md.aead_tag = ok (some t)

/-- The key entry `entry` has a blob whose metadata is `PasswordProtected`. -/
def PasswordBlob (entry : database.KeyEntry) : Prop :=
  ∃ blob md, entry.key_blob_info = some (blob, md) ∧ PasswordProtected md

/-- The root class of `Error::Rc(ResponseCode::VALUE_CORRUPTED)`; the code is 8 in
ResponseCode.aidl (fvs-harness/aidl/android_system_keystore2/src/lib.rs:307). -/
def valueCorrupted : ErrRoot := ErrRoot.ks (error.Error.Rc 8#i32)

/-- Unproved assumption about keystore2 code: `SuperKeyManager::extract_super_key_from_key_entry`
(super_key.rs:534-584) (the shape of the contract, over function parameters), over the observation
`view` of the fields of a super key, the cause-chain predicate `walks`, the classifier `root` and
the function `extract`. When `extract(algorithm, entry, pw, reencrypt_with)` returns:
* `Ok(k)`: the entry has a password-protected blob (`PasswordBlob`), and `k` has the algorithm
  `algorithm`, the identifier `DatabaseId(entry.id)` and `reencrypt_with`;
* an error `e`: its cause chain can be walked; if the entry has no blob or its metadata is not
  complete, its root cause is `Error::Rc(VALUE_CORRUPTED)`; otherwise the password key could not be
  derived or the blob could not be decrypted, and its root cause is a `keystore2_crypto` error.
The key material, decrypted from the blob with a key derived from `pw` and the salt (HKDF, then
PBKDF2 for keys stored before HKDF), is not stated.
Intent: the doc comment super_key.rs:533 (the super key is extracted from the entry loaded from
the database), the errors super_key.rs:563-571, 582 (incomplete metadata or no blob is
`VALUE_CORRUPTED`), the comment super_key.rs:554 and the fields of `SuperKey` (super_key.rs:169-179:
the identifier is the one used to write re-encrypted blobs back), the code super_key.rs:576-580.
Domain: runs that return; call sites: super_key.rs:526, 808. -/
def ExtractSuperKeyAssumption {K Err : Type} (view : K → SuperKeyFields K)
    (walks : Err → Prop) (root : Err → ErrRoot)
    (extract : super_key.SuperEncryptionAlgorithm → database.KeyEntry →
      keystore2_crypto.Password → Option K → Result (core.result.Result K Err)) : Prop :=
  ∀ algorithm entry pw rw r, extract algorithm entry pw rw = ok r →
    (∀ k, r = .Ok k → PasswordBlob entry ∧
      view k = ⟨algorithm, .DatabaseId entry.id, rw⟩) ∧
    (∀ e, r = .Err e → walks e ∧ (¬ PasswordBlob entry → root e = valueCorrupted) ∧
      (PasswordBlob entry → ∃ c, root e = ErrRoot.crypto c))

/-- Unproved assumption about keystore2 code: `SuperKeyManager::extract_super_key_from_key_entry`
(record `ks2-ext-super-key-superkeymanager-extract-super-key-from-key-entry`), the contract
`ExtractSuperKeyAssumption` at the opaque function.
Intent: super_key.rs:533, 554, 563-571, 582, 169-179, 576-580.
Domain: runs that return; call sites: super_key.rs:526, 808. -/
def ExtractSuperKeyContract (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot) : Prop :=
  ExtractSuperKeyAssumption view walks root
    super_key.SuperKeyManager.extract_super_key_from_key_entry

/-- The map `m'` of user keys is the map `m` in which the entry of `user` holds the
credential-encrypted key `k`: the new value `v` has `cred v = some k`, and the other fields
(`rest`) of the old entry of `user`, or the empty fields `restEmpty` if `user` had no entry
(`or_default`). Every other entry stays (`MapUpdate`). -/
def CredentialInstalled {UK V K R : Type} (ents : UK → List (utils.AndroidUserId × V))
    (cred : V → Option K) (rest : V → R) (restEmpty : R) (m m' : UK) (user : utils.AndroidUserId)
    (k : K) : Prop :=
  ∃ v, cred v = some k ∧
    ((∃ old, (user, old) ∈ ents m ∧ rest v = rest old) ∨
      ((∀ old, (user, old) ∉ ents m) ∧ rest v = restEmpty)) ∧
    MapUpdate ents m m' user v

/-- Unproved assumption about keystore2 code:
`SuperKeyManager::install_credential_encrypted_key_for_user` (super_key.rs:379-389, with
`SkmState::add_key_to_key_index`, super_key.rs:292-299) (the shape of the contract, over function
parameters), over the observation `view` of the fields of a super key, the cause-chain predicate
`walks`, the classifier `root`, the parts `userKeys`, `keyIndex` and `cache` of a manager state,
the observations `ukEnts` and `kiEnts` of the entries of the two maps, the observations `cred`
and `rest` of a value of `user_keys`, and the function `install`. For a manager `s`, a user and a
key `k`:
* if the identifier of `k` is `DatabaseId(id)`, the call returns `Ok(())` and a manager whose
  key index binds `id` to a weak reference (the model does not show its target) and keeps the other
  entries, whose map of user keys holds `k` as the credential-encrypted key of `user`
  (`CredentialInstalled`), and whose boot level cache is that of `s`;
* if it is `BootLevel(_)`, the call returns the manager `s` unchanged and an error whose cause chain
  can be walked and whose root cause is `Error::sys()`.
Idealisations: allocation never fails; the counts of references do not overflow.
Intent: the code super_key.rs:379-389 and 292-299, the doc comment of
`UserSuperKeys::credential_encrypted` (super_key.rs:266-272: the key stays in memory once the user
has unlocked), and `lookup_key` (super_key.rs:391-397: a key is found by its database id through the
key index).
Domain: every manager, user and key; call sites: super_key.rs:528. -/
def InstallCredentialKeyAssumption {S UK KI C V W K R Err : Type} (view : K → SuperKeyFields K)
    (walks : Err → Prop) (root : Err → ErrRoot) (userKeys : S → UK) (keyIndex : S → KI)
    (cache : S → C) (ukEnts : UK → List (utils.AndroidUserId × V)) (cred : V → Option K)
    (rest : V → R) (restEmpty : R) (kiEnts : KI → List (Std.I64 × W))
    (install : S → utils.AndroidUserId → K → Result (core.result.Result Unit Err × S)) : Prop :=
  ∀ s user k,
    (∀ id, (view k).id = .DatabaseId id → ∃ s', install s user k = ok (.Ok (), s') ∧
      cache s' = cache s ∧ (∃ w, MapUpdate kiEnts (keyIndex s) (keyIndex s') id w) ∧
      CredentialInstalled ukEnts cred rest restEmpty (userKeys s) (userKeys s') user k) ∧
    (∀ lv, (view k).id = .BootLevel lv → ∃ e, install s user k = ok (.Err e, s) ∧ walks e ∧
      root e = ErrRoot.ks Keystore2Verify.Permission.sysError)

/-- The entries of the key index of the manager. -/
abbrev KeyIndexEntries : Type :=
  Entries Std.I64 (alloc.sync.Weak super_key.SuperKey alloc.alloc.Global)

/-- The three fields of `UserSuperKeys` other than `credential_encrypted`. -/
abbrev UserKeysRest : Type :=
  Option SuperKeyArc × Option SuperKeyArc × Option super_key.BiometricUnlock

/-- The fields of `u` other than `credential_encrypted`. -/
def userKeysRest (u : super_key.UserSuperKeys) : UserKeysRest :=
  (u.unlocked_device_required_symmetric, u.unlocked_device_required_private, u.biometric_unlock)

/-- Unproved assumption about keystore2 code:
`SuperKeyManager::install_credential_encrypted_key_for_user` (record
`ks2-ext-super-key-superkeymanager-install-credential-encrypted-key-for-user`), the contract
`InstallCredentialKeyAssumption` at the opaque function and the fields of `SuperKeyManager`; the
default of the other fields is `None` (the derived `Default` of `UserSuperKeys`,
super_key.rs:264).
Intent: super_key.rs:379-389, 292-299, 266-272, 391-397.
Domain: every manager, user and key; call sites: super_key.rs:528. -/
def InstallCredentialKeyContract (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot) (ukEnts : UserKeyEntries)
    (kiEnts : KeyIndexEntries) : Prop :=
  InstallCredentialKeyAssumption view walks root (fun s : super_key.SuperKeyManager =>
      s.data.user_keys) (fun s => s.data.key_index) (fun s => s.data.boot_level_key_cache)
    ukEnts super_key.UserSuperKeys.credential_encrypted userKeysRest (none, none, none) kiEnts
    super_key.SuperKeyManager.install_credential_encrypted_key_for_user

/-- Unproved assumption about keystore2 code: `SuperKeyManager::create_super_key`
(super_key.rs:754-793) (the shape of the contract, over function parameters), over the observation
`view` of the fields of a super key and the function `create`. When
`create(s, db, user, key_type, password, reencrypt_with)` returns, the manager is `s` unchanged
(the function does not use it), and a returned key `k` has the algorithm of `key_type`, an
identifier `DatabaseId(id)` (the id of the entry that `store_super_key` wrote) and
`reencrypt_with`. The database part (the new key, its encryption with the password by
`encrypt_with_password`, the public key in the metadata of an ECDH key, the write by
`store_super_key`) is a boundary: the database that the call returns is not stated.
Intent: the comment super_key.rs:776-777 (the new key is encrypted with a key derived from the
password before it is stored) and the code super_key.rs:787-792 (the identifier is the id of the
stored entry); the caller `get_or_create_super_key` (doc comment super_key.rs:795: the key is
created when it does not exist).
Domain: runs that return; call sites: super_key.rs:815. -/
def CreateSuperKeyAssumption {S D K Err : Type} (view : K → SuperKeyFields K)
    (create : S → D → utils.AndroidUserId → super_key.SuperKeyType → keystore2_crypto.Password →
      Option K → Result (core.result.Result K Err × S × D)) : Prop :=
  ∀ s db user kt pw rw r s' db', create s db user kt pw rw = ok (r, s', db') →
    s' = s ∧ ∀ k, r = .Ok k → (view k).algorithm = kt.algorithm ∧
      (∃ id, (view k).id = .DatabaseId id) ∧ (view k).reencryptWith = rw

/-- Unproved assumption about keystore2 code: `SuperKeyManager::create_super_key` (record
`ks2-ext-super-key-superkeymanager-create-super-key`), the contract `CreateSuperKeyAssumption` at
the opaque function.
Intent: super_key.rs:776-777, 787-792, 795.
Domain: runs that return; call sites: super_key.rs:815. -/
def CreateSuperKeyContract (view : SuperKeyArc → SuperKeyFields SuperKeyArc) : Prop :=
  CreateSuperKeyAssumption view super_key.SuperKeyManager.create_super_key

end Keystore2Verify.SuperKey
