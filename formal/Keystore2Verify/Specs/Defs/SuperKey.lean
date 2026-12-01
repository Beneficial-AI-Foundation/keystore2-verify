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

/-- `HashMap::get` on the map of a `BlobMetaData`.
Domain: every metadata map and tag;
call sites: all translated uses (not restricted). -/
abbrev MetaGetSpec (ents : MetaEntries) : Prop :=
  HashMapGetAssumption ents
    (HashMap.get core.cmp.EqI64 I64.Insts.CoreHashHash rsHasher
      (borrowSelf Std.I64) I64.Insts.CoreHashHash core.cmp.EqI64)

/-- `HashMap::insert` on the map of a `BlobMetaData`.
Domain: every metadata map, tag and entry;
call sites: all translated uses (not restricted). -/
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

/-- Assumption about an external function, over the clone `clone` of an `Arc` and the observation
`strong` of the call (`strong a`: the largest strong count of the allocation behind `a` at any time
during the call `clone a`): while that count stays at most `isize::MAX`, the call never panics and
returns the same `Arc` (the model shows no count). `Arc::clone` increments the strong count and
aborts the process when the count it read is above `isize::MAX` (`MAX_REFCOUNT`,
alloc/src/sync.rs:56-64, 2533-2555). Such a count is reached only by leaking clones
(`mem::forget`); keystore2 leaks none. The run in which the count overflows is not stated: it is a
resource limit, which the model treats as it treats allocation failure (idealisation I5). The
`Arc` type `A` is a parameter of the shape only; `ArcCloneSpec` fixes `Arc<SuperKey>`.
Domain: the closed instance; call sites: super_key.rs:528 (through `ArcCloneSpec`). -/
def ArcCloneAssumption {A : Type} (strong : A → Nat) (clone : A → Result A) : Prop :=
  ∀ a, (strong a : Int) ≤ Std.Isize.max → clone a = ok a

/-- Assumption about the clone of an `Arc` of a super key (register record
`ks2-ext-alloc-sync-arc-insts-corecloneclone-clone`): `ArcCloneAssumption` at the extracted
symbol, with the observation `strong` of the call. The run in which the count overflows is not
stated.
Domain: `Arc<SuperKey>` whose strong count stays at most `isize::MAX` during the call; call sites:
super_key.rs:528. -/
def ArcCloneSpec (strong : SuperKeyArc → Nat) : Prop :=
  ArcCloneAssumption strong
    (CoreCloneClone.clone Insts.CoreAllocAllocatorClone)

/-- Assumption about an external function, over `cloned` of an option of an `Arc` and the
observation `strong` of `ArcCloneAssumption` (the largest strong count of the allocation behind
the `Arc` during the call): on `None` the call returns `None`, and on `Some(a)`, while that count of
`a` stays at most `isize::MAX`, the call never panics and returns the same option (`cloned` calls
`Arc::clone` on the value, core/src/option.rs:2162-2167). The run in which the count overflows is
not stated (idealisation I5, as for `ArcCloneAssumption`). The `Arc` type `A` is a parameter of the
shape only; `OptionClonedArcSpec` fixes `Arc<SuperKey>`.
Domain: the closed instance; call sites: super_key.rs:429 (through `OptionClonedArcSpec`). -/
def OptionClonedArcAssumption {A : Type} (strong : A → Nat)
    (cloned : Option A → Result (Option A)) : Prop :=
  ∀ o, (∀ a, o = some a → (strong a : Int) ≤ Std.Isize.max) → cloned o = ok o

/-- Assumption about `Option::cloned` at an `Arc` of a super key (register record
`ks2-ext-core-option-optionshared0t-cloned`): `OptionClonedArcAssumption` at the extracted symbol,
with the observation `strong` of the call. The `Arc` inside is the same.
Domain: `None`, and `Some` of an `Arc<SuperKey>` whose strong count stays at most `isize::MAX`
during the call; call sites: super_key.rs:429. -/
def OptionClonedArcSpec (strong : SuperKeyArc → Nat) : Prop :=
  OptionClonedArcAssumption strong
    (OptionShared0T.cloned
      (Insts.CoreCloneClone super_key.SuperKey
        Insts.CoreAllocAllocatorClone))

/-- The user keys: the entries of the map `user_keys` of the manager state. -/
abbrev UserKeyEntries : Type := Entries utils.AndroidUserId super_key.UserSuperKeys

/-- `HashMap::get` on `user_keys`.
Domain: every map `user_keys` and user;
call sites: all translated uses (not restricted). -/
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

/-- The assumption for `Default::default` that makes the map `user_keys`.
Domain: runs in which the hasher seed is available (the premise of
`ExternalsMore.HashMapDefaultSpec`); call sites: super_key.rs:284 (the derived `Default` of
`SkmState`). -/
abbrev UserKeysEmptySpec (ents : UserKeyEntries) : Prop :=
  HashMapDefaultEmptySpec utils.AndroidUserId super_key.UserSuperKeys ents

/-- The assumption for `Default::default` that makes the map `key_index`.
Domain: runs in which the hasher seed is available (the premise of
`ExternalsMore.HashMapDefaultSpec`); call sites: super_key.rs:284 (the derived `Default` of
`SkmState`). -/
abbrev KeyIndexEmptySpec
    (ents : Entries Std.I64 (alloc.sync.Weak super_key.SuperKey alloc.alloc.Global)) : Prop :=
  HashMapDefaultEmptySpec Std.I64 (alloc.sync.Weak super_key.SuperKey alloc.alloc.Global) ents

/-! ## Context calls -/

open core.result.Result.Insts.AnyhowContext in
open anyhow.context.ext.StdError renaming Blanket → StdBlanket in
open keystore2_crypto.error.Error.Insts renaming CoreErrorError → CryptoErrorError in
/-- A call `r.context("..")` with a `&str` message on a result that holds a `T` and a crypto
error. The root cause of the new error is the crypto error, and an `Ok` stays `Ok`.
Domain: every crypto error (no variant of `keystore2_crypto::Error` has a source; the two
`transparent` variants wrap a `LayoutErr` and a `nix::Error`, which have none), every `&str`
context, every `T`;
call sites: all translated uses (not restricted). -/
abbrev CryptoStrCtxSpec (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ResultContextLaw (fun x => ErrRoot.crypto x) root
    (context (T := T) (StdBlanket CryptoErrorError)
      (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay))

/-! ## Key derivation -/

/-- Assumption about an external function, over the view `deref` of a secret vector as a slice and
the key derivation `derive` (the shape): when `derive pw salt AES_256_KEY_LENGTH` returns `Ok z`,
`z` has 32 bytes. `Password::derive_key_hkdf` extracts a key from the password and the salt with
HKDF and expands it with `hkdf_expand(out_len, ..)`, which makes the vector with
`ZVec::new(out_len)` and returns it whole (crypto/lib.rs:237-241, 280-291; zvec.rs:46-54);
`AES_256_KEY_LENGTH` is 32 (crypto/lib.rs:37). Nothing is said about the bytes, or when the call
returns `Err` or panics. The secret type `Z` is a parameter of the shape only; `DeriveKeyHkdfSpec`
fixes `ZVec`.
Domain: the closed instance; call sites: super_key.rs:595 (through `DeriveKeyHkdfSpec`). -/
def DeriveKeyHkdfLenAssumption {Z : Type} (deref : Z → Result (Slice Std.U8))
    (derive : keystore2_crypto.Password → Slice Std.U8 → Std.Usize →
      Result (core.result.Result Z keystore2_crypto.error.Error)) : Prop :=
  ∀ pw salt z, derive pw salt keystore2_crypto.AES_256_KEY_LENGTH = ok (.Ok z) →
    ∃ s, deref z = ok s ∧ s.length = 32

/-- Assumption about an external function: `Password::derive_key_hkdf` (register record
`ks2-ext-keystore2-crypto-password-derive-key-hkdf`), `DeriveKeyHkdfLenAssumption` at the
extracted symbol, with the `deref` of `ZVec` as the view. With it the key that
`encrypt_with_password` passes to `aes_gcm_encrypt` has 32 bytes, a length that `aes_gcm_encrypt`
accepts (crypto/lib.rs:154-157), so its key-length error is not reached.
Domain: the output length `AES_256_KEY_LENGTH`; call sites: super_key.rs:595; 550 (in
`extract_super_key_from_key_entry`, which the translation keeps opaque). -/
def DeriveKeyHkdfSpec : Prop :=
  DeriveKeyHkdfLenAssumption keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref
    keystore2_crypto.Password.derive_key_hkdf

/-! ## Contracts of the opaque functions of `super_key.rs` and of `BlobMetaData::new` -/

/-- Unproved assumption about keystore2 code: `BlobMetaData::new` (record
`ks2-ext-database-blobmetadata-new`), made by the macro `impl_metadata!` (database/utils.rs:219-221,
`Self { data: HashMap::new() }`): `ExternalsMore.EmptyCollectionAssumption` at the opaque function,
with the observation `ents` of the entries of the map. If the hasher seed is available, the call
never panics and returns metadata with no entry. Idealisation: an empty table does not allocate.
Intent: the doc comment database/utils.rs:218 (a new, empty instance) and `HashMap::new`
(std/src/collections/hash/map.rs: an empty map).
The definition is the shape `EmptyCollectionAssumption` at the opaque function: its witness
(`blob_metadata_new_satisfiable`) instantiates that shape with a model constructor, not this
closed contract on the opaque `BlobMetaData::new`.
Domain: the hasher `RandomState` (Rust also calls it at raw_device.rs:270, in
`upgrade_keyblob_if_required_with`, which the translation keeps opaque, so no translated call);
call sites: super_key.rs:597. -/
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
and `rest` of a value of `user_keys`, the observation `weak` of the call (`weak s user k`: the
largest weak count of the allocation behind `k` at any time during the call `install s user k`),
the observation `drops` of the call (`drops s user k`: each drop that the call `install s user k`
makes returns: for a database identifier the drop of the credential-encrypted key that the call
replaces, if any, and for a boot level identifier the drop of `k` itself) and the function
`install`. For a manager `s`, a user and a key `k`:
* if the identifier of `k` is `DatabaseId(id)`, the weak count of `k` stays at most `isize::MAX`
  during the call and the drop of the replaced key returns (`drops`), the call returns `Ok(())` and
  a manager whose key index binds `id` to a weak reference (the model does not show its target) and
  keeps the other entries, whose map of user keys holds `k` as the credential-encrypted key of
  `user` (`CredentialInstalled`), and whose boot level cache is that of `s`;
* if it is `BootLevel(_)` and the drop of `k` returns (`drops`), the call returns the manager `s`
  unchanged and an error whose cause chain can be walked and whose root cause is `Error::sys()`.
The weak reference is made by `Arc::downgrade` before the insertion (super_key.rs:293-295).
`Arc::downgrade` loads the weak count of the allocation (its `Weak` references plus one for its
strong references together, alloc/src/sync.rs:447-450), retries its compare-exchange while another
thread changes the count, and panics with "Arc counter overflow" on every count that it loads
above `isize::MAX` (`MAX_REFCOUNT`, alloc/src/sync.rs:56-64, 2048-2074). So the bound is on every
count during the call, not on one read. A count above `isize::MAX` is reached only by leaking weak
references (`mem::forget`); keystore2 leaks none. The run in which the count overflows is not
stated: it is a resource limit, which the model treats as it treats allocation failure
(idealisation I5). The call clones no `Arc`, so it reads no strong count.
The call assigns `k` over the credential-encrypted key that the user's entry held before
(super_key.rs:387), which drops that key; the translation runs no destructor (idealisation I1).
Such a drop need not return: when it releases the last strong reference, the key is dropped, and
with it the key in its `reencrypt_with` field (super_key.rs:169-179), one nested drop per key of
the chain (alloc/src/sync.rs:2239-2254), and a long enough chain exhausts the thread's stack, on
which Rust aborts the process (std/src/sys/pal/unix/stack_overflow.rs:116-133). So the clause for a
database identifier is stated only for runs in which that drop returns (`drops`). The call takes
`k` by value (super_key.rs:382); for a boot level identifier `add_key_to_key_index` returns an error
(super_key.rs:296-298) and `?` returns before `k` is moved (super_key.rs:386), so the call drops
`k`, which drops its chain in the same way when it releases the last strong reference to `k`. So
the clause for a boot level identifier is stated only for runs in which that drop returns
(`drops`). The keys that keystore2 chains are those of the doc comment of the field
(super_key.rs:174-176: an ECDH key points at the corresponding AES key). Idealisation: allocation
never fails.
Intent: the code super_key.rs:379-389 and 292-299, the doc comment of
`UserSuperKeys::credential_encrypted` (super_key.rs:266-272: the key stays in memory once the user
has unlocked), and `lookup_key` (super_key.rs:391-397: a key is found by its database id through the
key index).
Domain: every manager and user, keys whose weak count stays at most `isize::MAX` during the call,
runs in which the drops that the call makes return (the replaced key, or `k` on the error return)
(Rust also calls it at super_key.rs:1148, in `initialize_user`, which the translation keeps opaque,
so no translated call); call sites: super_key.rs:528. -/
def InstallCredentialKeyAssumption {S UK KI C V W K R Err : Type} (view : K → SuperKeyFields K)
    (walks : Err → Prop) (root : Err → ErrRoot) (userKeys : S → UK) (keyIndex : S → KI)
    (cache : S → C) (ukEnts : UK → List (utils.AndroidUserId × V)) (cred : V → Option K)
    (rest : V → R) (restEmpty : R) (kiEnts : KI → List (Std.I64 × W))
    (weak : S → utils.AndroidUserId → K → Nat) (drops : S → utils.AndroidUserId → K → Prop)
    (install : S → utils.AndroidUserId → K → Result (core.result.Result Unit Err × S)) : Prop :=
  ∀ s user k,
    (∀ id, (view k).id = .DatabaseId id → (weak s user k : Int) ≤ Std.Isize.max →
      drops s user k → ∃ s', install s user k = ok (.Ok (), s') ∧
      cache s' = cache s ∧ (∃ w, MapUpdate kiEnts (keyIndex s) (keyIndex s') id w) ∧
      CredentialInstalled ukEnts cred rest restEmpty (userKeys s) (userKeys s') user k) ∧
    (∀ lv, (view k).id = .BootLevel lv → drops s user k →
      ∃ e, install s user k = ok (.Err e, s) ∧ walks e ∧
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
The observation `weak` of the call is that of the shape (the largest weak count of the allocation
behind the key during the call); the run in which `Arc::downgrade` overflows the count is not
stated. The observation `drops` is that of the shape (the drops that the call makes return: the
key that the call replaces, or `k` on the error return of a boot level key); a run in which such a
drop does not return is not stated.
Intent: super_key.rs:379-389, 292-299, 266-272, 391-397.
Domain: every manager and user, keys whose weak count stays at most `isize::MAX` during the call,
runs in which the drops that the call makes return (the replaced key, or `k` on the error return)
(Rust also calls it at super_key.rs:1148, in `initialize_user`, which the translation keeps opaque,
so no translated call); call sites: super_key.rs:528. -/
def InstallCredentialKeyContract (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot) (ukEnts : UserKeyEntries)
    (kiEnts : KeyIndexEntries)
    (weak : super_key.SuperKeyManager → utils.AndroidUserId → SuperKeyArc → Nat)
    (drops : super_key.SuperKeyManager → utils.AndroidUserId → SuperKeyArc → Prop) : Prop :=
  InstallCredentialKeyAssumption view walks root (fun s : super_key.SuperKeyManager =>
      s.data.user_keys) (fun s => s.data.key_index) (fun s => s.data.boot_level_key_cache)
    ukEnts super_key.UserSuperKeys.credential_encrypted userKeysRest (none, none, none) kiEnts weak
    drops super_key.SuperKeyManager.install_credential_encrypted_key_for_user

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
Domain: runs that return (Rust also calls it at super_key.rs:1145, in `initialize_user`, which
the translation keeps opaque, so no translated call); call sites: super_key.rs:815. -/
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
Domain: runs that return (Rust also calls it at super_key.rs:1145, in `initialize_user`, which
the translation keeps opaque, so no translated call); call sites: super_key.rs:815. -/
def CreateSuperKeyContract (view : SuperKeyArc → SuperKeyFields SuperKeyArc) : Prop :=
  CreateSuperKeyAssumption view super_key.SuperKeyManager.create_super_key

end Keystore2Verify.SuperKey
