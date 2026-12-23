/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Globals
import Keystore2Verify.Specs.Defs.Permission
import Keystore2Verify.Specs.Defs.LegacyBlob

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
  ResultContextAssumption (fun x => ErrRoot.crypto x) root
    (context (T := T) (StdBlanket CryptoErrorError)
      (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay))

/-! ## Key derivation and encryption with a password -/

/-- A key derivation, as a function of the bytes of the password, the salt and the length. -/
abbrev KdfFn : Type := List Std.U8 → List Std.U8 → Nat → List Std.U8

/-- Authenticated AES-GCM decryption, as a function of the key, the 12-byte IV, the ciphertext and
the tag, as in `LegacyBlob.AesGcmOpenAssumption`: the plaintext, or `none` when the tag does not
authenticate them. -/
abbrev GcmOpenFn : Type :=
  List Std.U8 → List Std.U8 → List Std.U8 → List Std.U8 → Option (List Std.U8)

/-- Assumption about an external function, over the key derivation `derive`, the view `slice` of a
secret vector, the observation `pwBytes` of the bytes of a password and the function `hkdf` (the
bytes of the password, the salt and the length give the derived bytes): when the call returns
`Ok z`, the slice view of `z` has exactly the requested number of bytes, and they are `hkdf` of the
bytes of the password, the salt and the length. Nothing is said when the call returns `Err` or
panics. `hkdf` stands for HKDF with SHA-256: HKDF-Extract with the salt, then HKDF-Expand with an
empty `info`; the model does not compute it. The types `P` and `Z` are parameters of the shape
only; `DeriveKeyHkdfSpec` fixes `Password` and `ZVec`.
Domain: the closed instance; call sites: super_key.rs:595 (through `DeriveKeyHkdfSpec`). -/
def DeriveKeyHkdfAssumption {P Z : Type} (slice : Z → Result (Slice Std.U8))
    (pwBytes : P → List Std.U8 → Prop) (hkdf : KdfFn)
    (derive : P → Slice Std.U8 → Std.Usize →
      Result (core.result.Result Z keystore2_crypto.error.Error)) : Prop :=
  ∀ pw salt n z, derive pw salt n = ok (.Ok z) → ∃ s, slice z = ok s ∧ s.val.length = n.val ∧
    ∀ b, pwBytes pw b → s.val = hkdf b salt.val n.val

/-- Assumption about an external function: `Password::derive_key_hkdf` (register record
`ks2-ext-keystore2-crypto-password-derive-key-hkdf`), with the function `hkdf`. It is
`DeriveKeyHkdfAssumption` at the extracted symbol, with the slice view of a `ZVec` and the bytes of
a password (`LegacyBlob.PasswordBytes`). Source: crypto/lib.rs:236-241 (`hkdf_extract` of
`get_key()` and the salt, then `hkdf_expand(out_len, &prk, &[])`), 249-291 (each failure of the
BoringSSL calls is an error; `hkdf_expand` makes the vector with `ZVec::new(out_len)` and returns it
whole), crypto/crypto.cpp:208-220 (`HKDF_extract` and `HKDF_expand` with SHA-256), zvec.rs:46-54,
92-97 (`new(size)` has the length `size`, `deref` is `elems[0..len]`). With it the key that
`encrypt_with_password` passes to `aes_gcm_encrypt` has 32 bytes (`AES_256_KEY_LENGTH`,
crypto/lib.rs:37), a length that `aes_gcm_encrypt` accepts (crypto/lib.rs:154-157), so its
key-length error is not reached.
Domain: every password, salt and length; call sites: super_key.rs:595; 550 (in
`extract_super_key_from_key_entry`, which the translation keeps opaque). -/
def DeriveKeyHkdfSpec (hkdf : KdfFn) : Prop :=
  DeriveKeyHkdfAssumption LegacyBlob.zvecSlice LegacyBlob.PasswordBytes hkdf
    keystore2_crypto.Password.derive_key_hkdf

/-- Assumption about an external function, over the encryption `enc` and the function `gcmOpen`
(authenticated AES-GCM decryption, `GcmOpenFn`): when `enc m key` returns `Ok (ct, iv, tag)`,
`gcmOpen` of the key, the IV, the ciphertext and the tag is `some` of the bytes of `m`: the
ciphertext and the tag are the AES-GCM encryption of `m` under the key and the IV, which decrypts
to `m`. Nothing is said when the call returns an error or panics.
Domain: the closed instance;
call sites: super_key.rs:600 and utils.rs:709 (through `AesGcmSealSpec`). -/
def AesGcmSealAssumption (gcmOpen : GcmOpenFn)
    (enc : Slice Std.U8 → Slice Std.U8 → Result (core.result.Result
      (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8)
      keystore2_crypto.error.Error)) : Prop :=
  ∀ m key ct iv tag, enc m key = ok (.Ok (ct, iv, tag)) →
    gcmOpen key.val iv.val ct.val tag.val = some m.val

/-- Assumption about an external function: `keystore2_crypto::aes_gcm_encrypt`, with the function
`gcmOpen`. It is `AesGcmSealAssumption` at the extracted symbol. It adds the relation between the
plaintext, the key and the result to the lengths that `EcCrypto.AesGcmEncryptSpec` (the assumption
of the register record of this function) gives. Source: crypto/lib.rs:143-179 (a random IV of 12
bytes, a key of 16 or 32 bytes, else an error; `AES_gcm_encrypt` writes the ciphertext and the tag,
and its false result is `EncryptionFailed`), crypto/crypto.cpp:83-117 (`AES_gcm_encrypt`:
BoringSSL's AES-128-GCM for a 16-byte key and AES-256-GCM otherwise, with the 12-byte IV, no
additional data and a 16-byte tag).
Domain: every plaintext and key; call sites: super_key.rs:600 and utils.rs:709. -/
def AesGcmSealSpec (gcmOpen : GcmOpenFn) : Prop :=
  AesGcmSealAssumption gcmOpen keystore2_crypto.aes_gcm_encrypt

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
`view : SuperKeyArc → SuperKeyFields SuperKeyArc`. The key material (`key`, a `ZVec`) is observed
separately, where a contract states it, through a parameter `material : SuperKeyArc → List U8` (the
bytes of the slice view of `key`). -/
structure SuperKeyFields (K : Type) where
  /-- Super encryption algorithm used with this key. -/
  algorithm : super_key.SuperEncryptionAlgorithm
  /-- Identifier of this super key (database row ID or boot level). -/
  id : super_key.SuperKeyIdentifier
  /-- Optional super key used to re-encrypt blobs encrypted under this key. -/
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

/-- The parts of a password-protected key entry that `extract_super_key_from_key_entry` decrypts
(super_key.rs:540-546): `blob` is the encrypted key of the entry, and `salt`, `iv` and `tag` are the
values of the getters of its metadata, which says that a key derived from a password encrypts the
blob (`EncryptedBy(Password)`). -/
def PasswordParts (entry : database.KeyEntry) (blob salt iv tag : List Std.U8) : Prop :=
  ∃ b md s v t, entry.key_blob_info = some (b, md) ∧ md.encrypted_by = ok (some .Password) ∧
    md.salt = ok (some s) ∧ md.iv = ok (some v) ∧ md.aead_tag = ok (some t) ∧
    b.val = blob ∧ s.val = salt ∧ v.val = iv ∧ t.val = tag

/-- The fallback of `extract_super_key_from_key_entry` for a key stored before the switch to HKDF
(super_key.rs:553-559), on the bytes `pwb` of the password and the parts of the entry, over the
functions `kdf` (PBKDF2, as in `LegacyBlob.DeriveKeyPbkdf2Assumption`) and `gcmOpen`, in a run
without operational failure: `derive_key_pbkdf2` rejects a salt of another length than 16 bytes
(crypto/lib.rs:209-212) and otherwise gives the 32-byte key `kdf pwb salt 32`; `aes_gcm_decrypt`
with that key rejects an IV of another length than 12 or 16 bytes and a tag of another length than
16 bytes, and otherwise gives the plaintext that `gcmOpen` gives under the first 12 bytes of the IV,
or `DecryptionFailed` (crypto/lib.rs:105-141). -/
def pbkdf2Fallback (kdf : KdfFn) (gcmOpen : GcmOpenFn) (pwb blob salt iv tag : List Std.U8) :
    core.result.Result (List Std.U8) keystore2_crypto.error.Error :=
  if salt.length ≠ 16 then .Err .InvalidSaltLength
  else if ¬ (iv.length = 12 ∨ iv.length = 16) then .Err .InvalidIvLength
  else if tag.length ≠ 16 then .Err .InvalidAeadTagLength
  else match gcmOpen (kdf pwb salt 32) (iv.take 12) blob tag with
    | some p => .Ok p
    | none => .Err .DecryptionFailed

/-- The password decryption of `extract_super_key_from_key_entry` (super_key.rs:547-560) in a run
without operational failure, on the bytes `pwb` of the password and the parts of the entry: the
32-byte key `hkdf pwb salt 32` that `derive_key_hkdf` derives decrypts the blob when the IV and the
tag have lengths that `aes_gcm_decrypt` accepts and `gcmOpen` authenticates the blob under it;
otherwise, and only then, the PBKDF2 fallback (`pbkdf2Fallback`) gives the result, the key bytes or
the error of the call that fails. -/
def passwordDecrypt (hkdf kdf : KdfFn) (gcmOpen : GcmOpenFn) (pwb blob salt iv tag : List Std.U8) :
    core.result.Result (List Std.U8) keystore2_crypto.error.Error :=
  match (if (iv.length = 12 ∨ iv.length = 16) ∧ tag.length = 16 then
      gcmOpen (hkdf pwb salt 32) (iv.take 12) blob tag else none) with
  | some p => .Ok p
  | none => pbkdf2Fallback kdf gcmOpen pwb blob salt iv tag

/-- Unproved assumption about keystore2 code: `SuperKeyManager::extract_super_key_from_key_entry`
(super_key.rs:534-584) (the shape of the contract, over function parameters), over the observation
`view` of the fields of a super key, the observation `material` of its key bytes, the cause-chain
predicate `walks`, the classifier `root`, the functions `hkdf` (`DeriveKeyHkdfAssumption`), `kdf`
(`LegacyBlob.DeriveKeyPbkdf2Assumption`) and `gcmOpen` (`LegacyBlob.AesGcmOpenAssumption`), the
observation `ops` of the call and the function `extract`. When `extract(algorithm, entry, pw,
reencrypt_with)` returns:
* `Ok(k)`: the entry has a password-protected blob (`PasswordBlob`), and `k` has the algorithm
  `algorithm`, the identifier `DatabaseId(entry.id)` and `reencrypt_with`;
* an error `e`: its cause chain can be walked; if the entry has no blob or its metadata is not
  complete, its root cause is `Error::Rc(VALUE_CORRUPTED)`; otherwise the password key could not be
  derived or the blob could not be decrypted, and its root cause is a `keystore2_crypto` error;
* in a run without operational failure (`ops algorithm entry pw reencrypt_with`), for the bytes
  `pwb` of the password (`LegacyBlob.PasswordBytes`) and the blob, salt, IV and tag of the entry
  (`PasswordParts`): the result is that of `passwordDecrypt`. A key `k` has the key bytes
  `material k` that it gives, the plaintext of the blob under the HKDF key, or, only when that
  decryption fails, under the PBKDF2 key; an error, for a blob of fewer than 2^31 bytes, has the
  root cause `keystore2_crypto` error that it gives (as `LegacyBlob.AesGcmOpenAssumption`, whose
  error is stated for a ciphertext of fewer than 2^31 bytes).
`ops algorithm entry pw rw` observes that the call meets no operational failure: the `mlock` call
of every `ZVec::new` that it makes returns success (zvec.rs:46-54), and the BoringSSL calls
`HKDFExtract`, `HKDFExpand` and `PKCS5_PBKDF2_HMAC` succeed (crypto/lib.rs:249-291;
crypto/crypto.cpp:195-220, where the result of `PKCS5_PBKDF2_HMAC` is not checked). In a run with
such a failure the call can return an error of that call, or, after a failed decryption with the
HKDF key, the result of the fallback; that run is stated only by the first two clauses (operational
failures are allowed).
The source of the third clause: the code super_key.rs:547-560 (HKDF with `AES_256_KEY_LENGTH`, the
decryption, and in `or_else` the PBKDF2 key and a second decryption), crypto/lib.rs:105-141,
209-234, 236-241 and the assumptions about the three external functions.
Intent: the doc comment super_key.rs:533 (the super key is extracted from the entry loaded from
the database), the errors super_key.rs:563-571, 582 (incomplete metadata or no blob is
`VALUE_CORRUPTED`), the comment super_key.rs:554 (keys stored before the switch to HKDF are
decrypted with the PBKDF2 key) and the fields of `SuperKey` (super_key.rs:169-179: the identifier is
the one used to write re-encrypted blobs back), the code super_key.rs:576-580, and the test
`test_store_super_key` (database/tests.rs:2294-2325: a key encrypted with the password by
`encrypt_with_password` and loaded back is extracted with the same password and decrypts a secret
encrypted with the original key).
Domain: runs that return; the third clause: runs without operational failure, and for an error,
blobs of fewer than 2^31 bytes; call sites: super_key.rs:526, 808. -/
def ExtractSuperKeyAssumption {K Err : Type} (view : K → SuperKeyFields K)
    (material : K → List Std.U8) (walks : Err → Prop) (root : Err → ErrRoot)
    (hkdf kdf : KdfFn) (gcmOpen : GcmOpenFn)
    (ops : super_key.SuperEncryptionAlgorithm → database.KeyEntry → keystore2_crypto.Password →
      Option K → Prop)
    (extract : super_key.SuperEncryptionAlgorithm → database.KeyEntry →
      keystore2_crypto.Password → Option K → Result (core.result.Result K Err)) : Prop :=
  ∀ algorithm entry pw rw r, extract algorithm entry pw rw = ok r →
    (∀ k, r = .Ok k → PasswordBlob entry ∧
      view k = ⟨algorithm, .DatabaseId entry.id, rw⟩) ∧
    (∀ e, r = .Err e → walks e ∧ (¬ PasswordBlob entry → root e = valueCorrupted) ∧
      (PasswordBlob entry → ∃ c, root e = ErrRoot.crypto c)) ∧
    (ops algorithm entry pw rw → ∀ pwb blob salt iv tag, LegacyBlob.PasswordBytes pw pwb →
      PasswordParts entry blob salt iv tag →
      (∀ k, r = .Ok k → passwordDecrypt hkdf kdf gcmOpen pwb blob salt iv tag = .Ok (material k)) ∧
      (∀ e, r = .Err e → blob.length < 2 ^ 31 →
        ∃ c, passwordDecrypt hkdf kdf gcmOpen pwb blob salt iv tag = .Err c ∧
          root e = ErrRoot.crypto c))

/-- The observation `ops` of `ExtractSuperKeyAssumption` at the closed instance: `ops algorithm
entry pw rw` holds when the call `extract_super_key_from_key_entry(algorithm, entry, pw, rw)` meets
no operational failure. -/
abbrev ExtractOps : Type :=
  super_key.SuperEncryptionAlgorithm → database.KeyEntry → keystore2_crypto.Password →
    Option SuperKeyArc → Prop

/-- Unproved assumption about keystore2 code: `SuperKeyManager::extract_super_key_from_key_entry`
(record `ks2-ext-super-key-superkeymanager-extract-super-key-from-key-entry`), the contract
`ExtractSuperKeyAssumption` at the opaque function, with the observations `view`, `material` (the
key bytes of a super key) and `ops` (no operational failure in the call) and the functions `hkdf`,
`kdf` and `gcmOpen` of the assumptions about `derive_key_hkdf` (`DeriveKeyHkdfSpec`),
`derive_key_pbkdf2` (`LegacyBlob.DeriveKeyPbkdf2Spec`) and `aes_gcm_decrypt`
(`LegacyBlob.AesGcmOpenSpec`).
Intent: super_key.rs:533, 554, 563-571, 582, 169-179, 576-580; test `test_store_super_key`
(database/tests.rs:2294-2325).
Domain: runs that return; the key bytes and the error class: runs without operational failure,
and for the error class, blobs of fewer than 2^31 bytes; call sites: super_key.rs:526, 808. -/
def ExtractSuperKeyContract (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (material : SuperKeyArc → List Std.U8) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot) (hkdf kdf : KdfFn) (gcmOpen : GcmOpenFn) (ops : ExtractOps) :
    Prop :=
  ExtractSuperKeyAssumption view material walks root hkdf kdf gcmOpen ops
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
and `rest` of a value of `user_keys`, the observation `weakTo` of a weak reference (`weakTo w k`:
`w` points at the allocation behind the `Arc` `k`; the model identifies an `Arc` with its
allocation, as `ArcCloneAssumption` does: a clone is the same value), the observation `weak` of
the call (`weak s user k`: the
largest weak count of the allocation behind `k` at any time during the call `install s user k`),
the observation `drops` of the call (`drops s user k`: each drop that the call `install s user k`
makes returns: for a database identifier the drop of the credential-encrypted key that the call
replaces, if any, and for a boot level identifier the drop of `k` itself) and the function
`install`. For a manager `s`, a user and a key `k`:
* if the identifier of `k` is `DatabaseId(id)`, the weak count of `k` stays at most `isize::MAX`
  during the call and the drop of the replaced key returns (`drops`), the call returns `Ok(())` and
  a manager whose key index binds `id` to a weak reference that points at the allocation behind `k`
  (`weakTo`) and keeps the other entries, whose map of user keys holds `k` as the
  credential-encrypted key of `user` (`CredentialInstalled`), and whose boot level cache is that of
  `s`;
* if it is `BootLevel(_)` and the drop of `k` returns (`drops`), the call returns the manager `s`
  unchanged and an error whose cause chain can be walked and whose root cause is `Error::sys()`.
The weak reference is made by `Arc::downgrade(super_key)` of the key that the call then stores in
the user's entry (super_key.rs:293-295, 387), so both point at the same allocation; `lookup_key`
finds the key through it (`LookupKeyAssumption`).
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
has unlocked), and `lookup_key` (super_key.rs:391-395: a key is found by its database id through the
key index, and is the installed key while a strong reference to it lives).
Domain: every manager and user, keys whose weak count stays at most `isize::MAX` during the call,
runs in which the drops that the call makes return (the replaced key, or `k` on the error return)
(Rust also calls it at super_key.rs:1148, in `initialize_user`, which the translation keeps opaque,
so no translated call); call sites: super_key.rs:528. -/
def InstallCredentialKeyAssumption {S UK KI C V W K R Err : Type} (view : K → SuperKeyFields K)
    (walks : Err → Prop) (root : Err → ErrRoot) (userKeys : S → UK) (keyIndex : S → KI)
    (cache : S → C) (ukEnts : UK → List (utils.AndroidUserId × V)) (cred : V → Option K)
    (rest : V → R) (restEmpty : R) (kiEnts : KI → List (Std.I64 × W)) (weakTo : W → K → Prop)
    (weak : S → utils.AndroidUserId → K → Nat) (drops : S → utils.AndroidUserId → K → Prop)
    (install : S → utils.AndroidUserId → K → Result (core.result.Result Unit Err × S)) : Prop :=
  ∀ s user k,
    (∀ id, (view k).id = .DatabaseId id → (weak s user k : Int) ≤ Std.Isize.max →
      drops s user k → ∃ s', install s user k = ok (.Ok (), s') ∧
      cache s' = cache s ∧ (∃ w, MapUpdate kiEnts (keyIndex s) (keyIndex s') id w ∧ weakTo w k) ∧
      CredentialInstalled ukEnts cred rest restEmpty (userKeys s) (userKeys s') user k) ∧
    (∀ lv, (view k).id = .BootLevel lv → drops s user k →
      ∃ e, install s user k = ok (.Err e, s) ∧ walks e ∧
      root e = ErrRoot.ks Keystore2Verify.Permission.sysError)

/-- The entries of the key index of the manager. -/
abbrev KeyIndexEntries : Type :=
  Entries Std.I64 (alloc.sync.Weak super_key.SuperKey alloc.alloc.Global)

/-- The observation `weakTo` at the closed instances: `weakTo w k` holds when the weak reference `w`
points at the allocation behind the `Arc` `k`. -/
abbrev WeakToArc : Type :=
  alloc.sync.Weak super_key.SuperKey alloc.alloc.Global → SuperKeyArc → Prop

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
super_key.rs:264). The observation `weakTo` is that of the shape (the weak reference points at the
allocation behind the key): the key index entry and the user's credential-encrypted key refer to
the same allocation.
The observation `weak` of the call is that of the shape (the largest weak count of the allocation
behind the key during the call); the run in which `Arc::downgrade` overflows the count is not
stated. The observation `drops` is that of the shape (the drops that the call makes return: the
key that the call replaces, or `k` on the error return of a boot level key); a run in which such a
drop does not return is not stated.
Intent: super_key.rs:379-389, 292-299, 266-272, 391-395.
Domain: every manager and user, keys whose weak count stays at most `isize::MAX` during the call,
runs in which the drops that the call makes return (the replaced key, or `k` on the error return)
(Rust also calls it at super_key.rs:1148, in `initialize_user`, which the translation keeps opaque,
so no translated call); call sites: super_key.rs:528. -/
def InstallCredentialKeyContract (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot) (ukEnts : UserKeyEntries)
    (kiEnts : KeyIndexEntries) (weakTo : WeakToArc)
    (weak : super_key.SuperKeyManager → utils.AndroidUserId → SuperKeyArc → Nat)
    (drops : super_key.SuperKeyManager → utils.AndroidUserId → SuperKeyArc → Prop) : Prop :=
  InstallCredentialKeyAssumption view walks root (fun s : super_key.SuperKeyManager =>
      s.data.user_keys) (fun s => s.data.key_index) (fun s => s.data.boot_level_key_cache)
    ukEnts super_key.UserSuperKeys.credential_encrypted userKeysRest (none, none, none) kiEnts
    weakTo weak drops super_key.SuperKeyManager.install_credential_encrypted_key_for_user

/-- Unproved assumption about keystore2 code: `SuperKeyManager::lookup_key` (super_key.rs:391-413),
the parameterised shape for database identifiers. Lookup observes the strong holders at the instant
of the weak upgrade. `weakTo w k` identifies the indexed allocation and `live s id k` says its
strong count is positive during that upgrade. A key held in any of the manager’s
credential-encrypted, unlocked-device-required symmetric or private fields, or by an external
holder, is live. An indexed weak reference can outlast the last strong holder when a user is
forgotten.
Intent: super_key.rs:375-395 and 439-444, alloc/src/sync.rs (`Weak::upgrade`).
Domain: returning database-id lookups; call sites: super_key.rs:441, 726. -/
def LookupKeyAssumption {S UK KI V W K Err : Type} (userKeys : S → UK) (keyIndex : S → KI)
    (ukEnts : UK → List (utils.AndroidUserId × V)) (cred symmetric privateKey : V → Option K)
    (kiEnts : KI → List (Std.I64 × W)) (weakTo : W → K → Prop)
    (held live : S → Std.I64 → K → Prop)
    (lookup : S → super_key.SuperKeyIdentifier → Result (core.result.Result (Option K) Err)) :
    Prop :=
  ∀ s id r, lookup s (.DatabaseId id) = ok r →
    (∀ k, ((∃ u v, (u, v) ∈ ukEnts (userKeys s) ∧
      (cred v = some k ∨ symmetric v = some k ∨ privateKey v = some k)) ∨ held s id k) →
      live s id k) ∧
    (∀ k, r = .Ok (some k) ↔ ∃ w, (id, w) ∈ kiEnts (keyIndex s) ∧ weakTo w k ∧ live s id k) ∧
    (r = .Ok none ↔ ¬ ∃ w k, (id, w) ∈ kiEnts (keyIndex s) ∧ weakTo w k ∧ live s id k)

/-- Unproved assumption about keystore2 code: `SuperKeyManager::lookup_key` (record
`ks2-ext-super-key-superkeymanager-lookup-key`), at the translated manager. A missing binding or
expired allocation yields `Ok(None)`. A live upgrade returns a strong reference to that same
allocation.
Intent: super_key.rs:375-395, 439-444.
Domain: returning database-id lookups; call sites: super_key.rs:441, 726. -/
def LookupKeyContract (ukEnts : UserKeyEntries) (kiEnts : KeyIndexEntries) (weakTo : WeakToArc)
    (held live : super_key.SuperKeyManager → Std.I64 → SuperKeyArc → Prop) : Prop :=
  LookupKeyAssumption (fun s : super_key.SuperKeyManager => s.data.user_keys)
    (fun s => s.data.key_index) ukEnts super_key.UserSuperKeys.credential_encrypted
    super_key.UserSuperKeys.unlocked_device_required_symmetric
    super_key.UserSuperKeys.unlocked_device_required_private kiEnts weakTo
    held live super_key.SuperKeyManager.lookup_key

/-- Unproved assumption about keystore2 code: `SuperKeyManager::create_super_key` (record
`ks2-ext-super-key-superkeymanager-create-super-key`), parameterised over the types of the
manager, the database, the keys, the guard, the entry, and the errors. The call leaves the manager
unchanged; on `Ok k`, `k` has the requested algorithm, a database identifier `id`, and the
requested `reencrypt_with`, and any succeeding `load` on the returned database `db'` for
`(kt, user)` returns `some (g, ke)` with `entryId ke = id`. Err outcomes and encrypted blob bytes
remain outside the contract.
Intent: the comment super_key.rs:776-777 (the new key is encrypted with a key derived from the
password before it is stored) and the code super_key.rs:787-792 (the identifier is the id of the
stored entry); the caller `get_or_create_super_key` (doc comment super_key.rs:795: the key is
created when it does not exist).
Domain: runs that return (Rust also calls it at super_key.rs:1145, in `initialize_user`, which
the translation keeps opaque, so no translated call); call sites: super_key.rs:815. -/
def CreateSuperKeyAssumption {S D K G E Err : Type} (view : K → SuperKeyFields K)
    (entryId : E → Std.I64)
    (load : D → super_key.SuperKeyType → utils.AndroidUserId →
      Result (core.result.Result (Option (G × E)) Err × D))
    (create : S → D → utils.AndroidUserId → super_key.SuperKeyType → keystore2_crypto.Password →
      Option K → Result (core.result.Result K Err × S × D)) : Prop :=
  ∀ s db user kt pw rw r s' db', create s db user kt pw rw = ok (r, s', db') →
    s' = s ∧ ∀ k, r = .Ok k → (view k).algorithm = kt.algorithm ∧
      (∃ id, (view k).id = .DatabaseId id ∧
        ∀ r2 db2, load db' kt user = ok (r2, db2) →
          ∀ opt, r2 = .Ok opt → ∃ g ke, opt = some (g, ke) ∧ entryId ke = id) ∧
      (view k).reencryptWith = rw

/-- Unproved assumption about keystore2 code: `SuperKeyManager::create_super_key` (record
`ks2-ext-super-key-superkeymanager-create-super-key`), the contract `CreateSuperKeyAssumption` at
the opaque function, pinning the stored entry on `db'` via `load_super_key`.
Intent: super_key.rs:776-777, 787-792, 795.
Domain: runs that return (Rust also calls it at super_key.rs:1145, in `initialize_user`, which
the translation keeps opaque, so no translated call); call sites: super_key.rs:815. -/
def CreateSuperKeyContract (view : SuperKeyArc → SuperKeyFields SuperKeyArc) : Prop :=
  CreateSuperKeyAssumption view database.KeyEntry.id database.KeystoreDB.load_super_key
    super_key.SuperKeyManager.create_super_key

/-- The drop of the key `rw` to re-encrypt with, which `get_or_create_super_key` owns and drops
unused when it returns before the extraction and the creation, returns: if `rw` is `Some(k)`,
`drops k` holds (`drops k`: the drop of this strong reference to the allocation behind `k`
returns). For `None` nothing is dropped, so it holds. The drop of a strong reference that is not
the last one only decrements the strong count (alloc/src/sync.rs, `Drop for Arc`), so it returns:
at the call super_key.rs:864-870 the caller keeps `aes` and passes a clone, so `drops` holds there
(the other call, super_key.rs:849-855, passes `None`). The drop of the last strong reference drops
the key and, with it, its own key to re-encrypt with (super_key.rs:169-179), one nested drop per key
of the chain (alloc/src/sync.rs:2239-2254); a long enough chain exhausts the thread's stack, on
which Rust aborts the process (std/src/sys/pal/unix/stack_overflow.rs:116-133). The translation
runs no destructor (idealisation I1), so a statement on such a path takes this premise. -/
def ReencryptDropReturns (drops : SuperKeyArc → Prop) (rw : Option SuperKeyArc) : Prop :=
  ∀ k, rw = some k → drops k

/-- The call `pw.derive_key_hkdf(&salt, AES_256_KEY_LENGTH)` of `encrypt_with_password`. -/
noncomputable def derivePasswordKey (pw : keystore2_crypto.Password)
    (salt : alloc.vec.Vec Std.U8) :
    Result (core.result.Result keystore2_crypto.zvec.ZVec keystore2_crypto.error.Error) :=
  keystore2_crypto.Password.derive_key_hkdf pw (alloc.vec.Vec.deref salt)
    keystore2_crypto.AES_256_KEY_LENGTH

/-- The salt, key derivation, sealing and metadata calls of `encrypt_with_password` return. -/
def PasswordEncryptionContract (root : anyhow.Error → ErrRoot) (ents : MetaEntries)
    (hkdf : KdfFn) (super_key : Slice Std.U8) (pw : keystore2_crypto.Password) : Prop :=
  keystore2_crypto.generate_salt ⦃ fun _ => True ⦄ ∧
  (∀ salt, keystore2_crypto.generate_salt = ok (.Ok salt) →
    CryptoCtxSpec root keystore2_crypto.zvec.ZVec ∧ AllocFmtFormatSpec ∧
    CoreFmtArgumentsFromStrNonconstSpec ∧ derivePasswordKey pw salt ⦃ fun _ => True ⦄) ∧
  (∀ salt dk, keystore2_crypto.generate_salt = ok (.Ok salt) →
    derivePasswordKey pw salt = ok (.Ok dk) →
    CryptoCtxSpec root ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) ×
      (alloc.vec.Vec Std.U8)) ∧
    MetaInsertSpec ents ∧ ExternalsMore.HasherSeeded ∧ BlobMetaDataNewSpec ents ∧
    DeriveKeyHkdfSpec hkdf ∧
    ∃ s, keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref dk = ok s ∧
      keystore2_crypto.aes_gcm_encrypt super_key s ⦃ fun _ => True ⦄)

/-- `(ct, m)` seals `super_key` with AES-GCM under the HKDF key of `pw`. -/
def PasswordEncryptionOf (ents : MetaEntries) (hkdf : KdfFn) (gcmOpen : GcmOpenFn)
    (super_key : Slice Std.U8) (pw : keystore2_crypto.Password) (ct : alloc.vec.Vec Std.U8)
    (m : database.BlobMetaData) : Prop :=
  ∃ salt dk s iv tag,
    keystore2_crypto.generate_salt = ok (.Ok salt) ∧ derivePasswordKey pw salt = ok (.Ok dk) ∧
    keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref dk = ok s ∧
    keystore2_crypto.aes_gcm_encrypt super_key s = ok (.Ok (ct, iv, tag)) ∧
    (ents m.data).Perm
      [(0#i64, database.BlobMetaEntry.EncryptedBy database.EncryptedBy.Password),
       (1#i64, database.BlobMetaEntry.Salt salt), (2#i64, database.BlobMetaEntry.Iv iv),
       (3#i64, database.BlobMetaEntry.AeadTag tag)] ∧
    salt.val.length = 16 ∧ iv.val.length = 12 ∧ tag.val.length = 16 ∧
    ct.val.length = super_key.length ∧ s.length = 32 ∧
    (∀ b, LegacyBlob.PasswordBytes pw b → s.val = hkdf b salt.val 32) ∧
    gcmOpen s.val iv.val ct.val tag.val = some super_key.val

/-- `generate_salt` fails, and `e` has its `keystore2_crypto` error as root cause. -/
def PasswordSaltFailed (root : anyhow.Error → ErrRoot) (e : anyhow.Error) : Prop :=
  ∃ x, keystore2_crypto.generate_salt = ok (.Err x) ∧ root e = ErrRoot.crypto x

/-- `derive_key_hkdf` fails, and `e` has its `keystore2_crypto` error as root cause. -/
def PasswordDerivationFailed (root : anyhow.Error → ErrRoot) (pw : keystore2_crypto.Password)
    (e : anyhow.Error) : Prop :=
  ∃ salt x, keystore2_crypto.generate_salt = ok (.Ok salt) ∧
    derivePasswordKey pw salt = ok (.Err x) ∧ root e = ErrRoot.crypto x

/-- `aes_gcm_encrypt` fails, and `e` has its `keystore2_crypto` error as root cause. -/
def PasswordGcmEncryptionFailed (root : anyhow.Error → ErrRoot) (super_key : Slice Std.U8)
    (pw : keystore2_crypto.Password) (e : anyhow.Error) : Prop :=
  ∃ salt dk s x, keystore2_crypto.generate_salt = ok (.Ok salt) ∧
    derivePasswordKey pw salt = ok (.Ok dk) ∧
    keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref dk = ok s ∧
    keystore2_crypto.aes_gcm_encrypt super_key s = ok (.Err x) ∧ root e = ErrRoot.crypto x

/-- `load_super_key` gives an entry, and `extract_super_key_from_key_entry` on it gives `k`. -/
def ExistingSuperKeyLoaded (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (db : database.KeystoreDB) (user : utils.AndroidUserId) (key_type : super_key.SuperKeyType)
    (password : keystore2_crypto.Password) (reencrypt_with : Option SuperKeyArc) (k : SuperKeyArc)
    (db1 : database.KeystoreDB) : Prop :=
  ∃ g ke, database.KeystoreDB.load_super_key db key_type user = ok (.Ok (some (g, ke)), db1) ∧
    super_key.SuperKeyManager.extract_super_key_from_key_entry key_type.algorithm ke password
      reencrypt_with = ok (.Ok k) ∧
    view k = ⟨key_type.algorithm, .DatabaseId ke.id, reencrypt_with⟩

/-- `load_super_key` gives no entry, and `create_super_key` gives `k` stored in `db1`. -/
def NewSuperKeyCreated (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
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

/-- `load_super_key` fails, and `e` has the root cause of its error. -/
def SuperKeyLoadFailed (root : anyhow.Error → ErrRoot) (db : database.KeystoreDB)
    (user : utils.AndroidUserId) (key_type : super_key.SuperKeyType) (e : anyhow.Error)
    (db1 : database.KeystoreDB) : Prop :=
  ∃ x, database.KeystoreDB.load_super_key db key_type user = ok (.Err x, db1) ∧ root e = root x

/-- Extracting the super key from the loaded entry fails, and `e` has the root cause of it. -/
def ExistingSuperKeyExtractFailed (root : anyhow.Error → ErrRoot) (db : database.KeystoreDB)
    (user : utils.AndroidUserId) (key_type : super_key.SuperKeyType)
    (password : keystore2_crypto.Password) (reencrypt_with : Option SuperKeyArc)
    (e : anyhow.Error) (db1 : database.KeystoreDB) : Prop :=
  ∃ g ke x, database.KeystoreDB.load_super_key db key_type user = ok (.Ok (some (g, ke)), db1) ∧
    super_key.SuperKeyManager.extract_super_key_from_key_entry key_type.algorithm ke password
      reencrypt_with = ok (.Err x) ∧
    root e = root x ∧ (¬ PasswordBlob ke → root e = valueCorrupted) ∧
    (PasswordBlob ke → ∃ c, root e = ErrRoot.crypto c)

/-- `load_super_key` gives no entry, `create_super_key` fails, and `e` has its root cause. -/
def NewSuperKeyCreateFailed (root : anyhow.Error → ErrRoot) (self : super_key.SuperKeyManager)
    (db : database.KeystoreDB) (user : utils.AndroidUserId) (key_type : super_key.SuperKeyType)
    (password : keystore2_crypto.Password) (reencrypt_with : Option SuperKeyArc)
    (e : anyhow.Error) (db1 : database.KeystoreDB) : Prop :=
  ∃ db0 self2 x, database.KeystoreDB.load_super_key db key_type user = ok (.Ok none, db0) ∧
    super_key.SuperKeyManager.create_super_key self db0 user key_type password reencrypt_with =
      ok (.Err x, self2, db1) ∧
    root e = root x

end Keystore2Verify.SuperKey
