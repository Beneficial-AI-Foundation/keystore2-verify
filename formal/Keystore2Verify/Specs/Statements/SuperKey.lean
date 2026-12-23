/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.SuperKey.WipeKeyOption
import Keystore2Verify.Proofs.SuperKey.SuperEncryptionAlgorithm
import Keystore2Verify.Proofs.SuperKey.SuperEncryptionType
import Keystore2Verify.Proofs.SuperKey.SuperKeyIdentifier
import Keystore2Verify.Proofs.SuperKey.FromMetadata
import Keystore2Verify.Proofs.SuperKey.AddToMetadata
import Keystore2Verify.Proofs.SuperKey.UserSuperKeys
import Keystore2Verify.Proofs.SuperKey.SkmState
import Keystore2Verify.Proofs.SuperKey.SuperKeyManagerDefault
import Keystore2Verify.Proofs.SuperKey.LevelAccessible
import Keystore2Verify.Proofs.SuperKey.GetCredentialEncryptedKeyByUserIdInternal
import Keystore2Verify.Proofs.SuperKey.PopulateCacheFromSuperKeyBlob
import Keystore2Verify.Proofs.SuperKey.EncryptWithPassword
import Keystore2Verify.Proofs.SuperKey.GetOrCreateSuperKey
import Keystore2Verify.Proofs.SuperKey.LogStatusOfUnlockedDeviceRequiredKeys

/-!
# Exported statements for `SuperKey`

The statements of `Proofs/SuperKey/`, restated with `recall`.
-/

namespace keystore2.super_key.WipeKeyOption.Insts.CoreCmpPartialEqWipeKeyOption
open Aeneas Aeneas.Std Result

recall eq_spec (self other : WipeKeyOption) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

/-- info: 'keystore2.super_key.WipeKeyOption.Insts.CoreCmpPartialEqWipeKeyOption.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.super_key.WipeKeyOption.Insts.CoreCmpPartialEqWipeKeyOption

namespace keystore2.super_key.SuperEncryptionAlgorithm.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : SuperEncryptionAlgorithm) :
    clone self ⦃ (result : SuperEncryptionAlgorithm) =>
      result = self ⦄

/-- info: 'keystore2.super_key.SuperEncryptionAlgorithm.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.super_key.SuperEncryptionAlgorithm.Insts.CoreCloneClone

namespace keystore2.super_key.SuperEncryptionAlgorithm.Insts
namespace CoreCmpPartialEqSuperEncryptionAlgorithm
open Aeneas Aeneas.Std Result

recall eq_spec (self other : SuperEncryptionAlgorithm) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

/-- info: 'keystore2.super_key.SuperEncryptionAlgorithm.Insts.CoreCmpPartialEqSuperEncryptionAlgorithm.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end CoreCmpPartialEqSuperEncryptionAlgorithm
end keystore2.super_key.SuperEncryptionAlgorithm.Insts

namespace keystore2.super_key.SuperEncryptionType.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : SuperEncryptionType) :
    clone self ⦃ (result : SuperEncryptionType) =>
      result = self ⦄

/-- info: 'keystore2.super_key.SuperEncryptionType.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.super_key.SuperEncryptionType.Insts.CoreCloneClone

namespace keystore2.super_key.SuperKeyIdentifier.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : SuperKeyIdentifier) :
    clone self ⦃ (result : SuperKeyIdentifier) =>
      result = self ⦄

/-- info: 'keystore2.super_key.SuperKeyIdentifier.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.super_key.SuperKeyIdentifier.Insts.CoreCloneClone

namespace keystore2.super_key.SuperKeyIdentifier
open Aeneas Aeneas.Std Result
open Keystore2Verify.SuperKey

recall from_metadata_spec (ents : MetaEntries) (hget : MetaGetSpec ents)
    (metadata : database.BlobMetaData) :
    from_metadata metadata ⦃ (result : Option SuperKeyIdentifier) =>
      (∀ k, (0#i64, database.BlobMetaEntry.EncryptedBy (database.EncryptedBy.KeyId k)) ∈
        ents metadata.data → result = some (.DatabaseId k)) ∧
      ((∀ k, (0#i64, database.BlobMetaEntry.EncryptedBy (database.EncryptedBy.KeyId k)) ∉
        ents metadata.data) →
        (∀ n, (6#i64, database.BlobMetaEntry.MaxBootLevel n) ∈ ents metadata.data →
          result = some (.BootLevel (IScalar.hcast .Usize n))) ∧
        ((∀ n, (6#i64, database.BlobMetaEntry.MaxBootLevel n) ∉ ents metadata.data) →
          result = none)) ⦄

/-- info: 'keystore2.super_key.SuperKeyIdentifier.from_metadata_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms from_metadata_spec

recall add_to_metadata_spec (ents : MetaEntries) (hins : MetaInsertSpec ents)
    (self : SuperKeyIdentifier) (metadata : database.BlobMetaData) :
    add_to_metadata self metadata ⦃ (result : database.BlobMetaData) =>
      (∀ id, self = .DatabaseId id → MetaEntriesAre ents metadata result
        [(0#i64, database.BlobMetaEntry.EncryptedBy (database.EncryptedBy.KeyId id))]) ∧
      (∀ level, self = .BootLevel level → MetaEntriesAre ents metadata result
        [(6#i64, database.BlobMetaEntry.MaxBootLevel (UScalar.hcast .I32 level))]) ⦄

/-- info: 'keystore2.super_key.SuperKeyIdentifier.add_to_metadata_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.insert,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms add_to_metadata_spec

end keystore2.super_key.SuperKeyIdentifier

namespace keystore2.super_key.UserSuperKeys.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey

recall default_spec (harc : OptionDefaultSpec SuperKeyArc)
    (hbio : OptionDefaultSpec BiometricUnlock) :
    «default» ⦃ (result : UserSuperKeys) =>
      result = { credential_encrypted := none, unlocked_device_required_symmetric := none,
                 unlocked_device_required_private := none, biometric_unlock := none } ⦄

/-- info: 'keystore2.super_key.UserSuperKeys.Insts.CoreDefaultDefault.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 SuperKey,
 alloc.sync.Arc,
 core.option.Option.Insts.CoreDefaultDefault.default] -/
#guard_msgs (whitespace := lax) in
#print axioms default_spec

end keystore2.super_key.UserSuperKeys.Insts.CoreDefaultDefault

namespace keystore2.super_key.SkmState.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey
open std.sync.poison.mutex

recall default_spec (entsU : UserKeyEntries)
    (entsK : Entries Std.I64 (alloc.sync.Weak SuperKey alloc.alloc.Global))
    (hu : UserKeysEmptySpec entsU) (hk : KeyIndexEmptySpec entsK)
    (hm : OptionDefaultSpec (Mutex boot_level_keys.BootLevelKeyCache))
    (hseed : ExternalsMore.HasherSeeded) :
    «default» ⦃ (result : SkmState) =>
      entsU result.user_keys = [] ∧ entsK result.key_index = [] ∧
      result.boot_level_key_cache = none ⦄

/-- info: 'keystore2.super_key.SkmState.Insts.CoreDefaultDefault.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 SuperKey,
 alloc.sync.Arc,
 alloc.sync.Weak,
 keystore2_crypto.zvec.ZVec,
 alloc.collections.vec_deque.VecDeque,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 Mutex,
 core.option.Option.Insts.CoreDefaultDefault.default,
 std.hash.random.RandomState.Insts.CoreDefaultDefault.default,
 std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] -/
#guard_msgs (whitespace := lax) in
#print axioms default_spec

end keystore2.super_key.SkmState.Insts.CoreDefaultDefault

namespace keystore2.super_key.SuperKeyManager.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey
open std.sync.poison.mutex

recall default_spec (entsU : UserKeyEntries)
    (entsK : Entries Std.I64 (alloc.sync.Weak SuperKey alloc.alloc.Global))
    (hu : UserKeysEmptySpec entsU) (hk : KeyIndexEmptySpec entsK)
    (hm : OptionDefaultSpec (Mutex boot_level_keys.BootLevelKeyCache))
    (hseed : ExternalsMore.HasherSeeded) :
    «default» ⦃ (result : SuperKeyManager) =>
      entsU result.data.user_keys = [] ∧ entsK result.data.key_index = [] ∧
      result.data.boot_level_key_cache = none ⦄

/-- info: 'keystore2.super_key.SuperKeyManager.Insts.CoreDefaultDefault.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 SuperKey,
 alloc.sync.Arc,
 alloc.sync.Weak,
 keystore2_crypto.zvec.ZVec,
 alloc.collections.vec_deque.VecDeque,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 Mutex,
 core.option.Option.Insts.CoreDefaultDefault.default,
 std.hash.random.RandomState.Insts.CoreDefaultDefault.default,
 std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] -/
#guard_msgs (whitespace := lax) in
#print axioms default_spec

end keystore2.super_key.SuperKeyManager.Insts.CoreDefaultDefault

namespace keystore2.super_key.SuperKeyManager
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey
open std.sync.poison.mutex
open std.sync.poison.mutex.MutexGuard.Insts

recall level_accessible_spec
    (hasref : OptionAsRefSpec (Mutex boot_level_keys.BootLevelKeyCache))
    (view : ZVecQueue → List keystore2_crypto.zvec.ZVec)
    (self : SuperKeyManager) (boot_level : boot_level_keys.BootLevel)
    (hcache : ∀ m, self.data.boot_level_key_cache = some m →
      ∃ g c, Mutex.lock m = ok (.Ok g) ∧ CoreOpsDerefDeref.deref g = ok c ∧
        (c.current.val ≤ boot_level.val → ZVecQueueIsEmptySpec view)) :
    level_accessible self boot_level ⦃ (result : Bool) =>
      (self.data.boot_level_key_cache = none → result = false) ∧
      (∀ m g c, self.data.boot_level_key_cache = some m → Mutex.lock m = ok (.Ok g) →
        CoreOpsDerefDeref.deref g = ok c →
        (result = true ↔ c.current.val ≤ boot_level.val ∧ view c.cache ≠ [])) ⦄

/-- info: 'keystore2.super_key.SuperKeyManager.level_accessible_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 SuperKey,
 alloc.sync.Arc,
 alloc.sync.Weak,
 keystore2_crypto.zvec.ZVec,
 alloc.collections.vec_deque.VecDeque,
 core.option.Option.as_ref,
 std.hash.random.RandomState,
 std.sync.poison.PoisonError,
 alloc.collections.vec_deque.VecDeque.is_empty,
 std.collections.hash.map.HashMap,
 Mutex,
 MutexGuard,
 Mutex.lock,
 std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt,
 CoreOpsDerefDeref.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms level_accessible_spec

recall get_credential_encrypted_key_by_user_id_internal_spec
    (ents : UserKeyEntries) (hget : UserKeysGetSpec ents) (hand : CredentialAndThenSpec)
    (strong : SuperKeyArc → Nat) (self : SuperKeyManager) (user : utils.AndroidUserId)
    (hclone : ∀ e, (user, e) ∈ ents self.data.user_keys →
      OptionAsRefSpec SuperKeyArc ∧ OptionClonedArcSpec strong ∧
      ∀ k, e.credential_encrypted = some k → (strong k : Int) ≤ Std.Isize.max) :
    get_credential_encrypted_key_by_user_id_internal self user
      ⦃ (result : Option SuperKeyArc) =>
      (∀ e, (user, e) ∈ ents self.data.user_keys → result = e.credential_encrypted) ∧
      ((∀ e, (user, e) ∉ ents self.data.user_keys) → result = none) ⦄

/-- info: 'keystore2.super_key.SuperKeyManager.get_credential_encrypted_key_by_user_id_internal_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 SuperKey,
 alloc.sync.Arc,
 alloc.sync.Weak,
 keystore2_crypto.zvec.ZVec,
 std.path.PathBuf,
 std.time.SystemTime,
 I32.Insts.CoreHashHash.hash,
 alloc.collections.vec_deque.VecDeque,
 core.option.Option.and_then,
 core.option.Option.as_ref,
 core.option.OptionShared0T.cloned,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 Mutex,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms get_credential_encrypted_key_by_user_id_internal_spec

recall populate_cache_from_super_key_blob_spec (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (hc1 : ExternalsMore.AnyWalkedCtxSpec walks root SuperKeyArc)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (view : SuperKeyArc → SuperKeyFields SuperKeyArc) (material : SuperKeyArc → List Std.U8)
    (hkdf kdf : KdfFn) (gcmOpen : GcmOpenFn) (ops : ExtractOps)
    (hxc : ExtractSuperKeyContract view material walks root hkdf kdf gcmOpen ops)
    (strong : SuperKeyArc → Nat) (ukEnts : UserKeyEntries) (kiEnts : KeyIndexEntries)
    (weakTo : WeakToArc) (weak : SuperKeyManager → utils.AndroidUserId → SuperKeyArc → Nat)
    (drops : SuperKeyManager → utils.AndroidUserId → SuperKeyArc → Prop)
    (self : SuperKeyManager) (user : utils.AndroidUserId) (algorithm : SuperEncryptionAlgorithm)
    (entry : database.KeyEntry) (pw : keystore2_crypto.Password)
    (hext : extract_super_key_from_key_entry algorithm entry pw none ⦃ fun _ => True ⦄)
    (hinstall : ∀ k, extract_super_key_from_key_entry algorithm entry pw none = ok (.Ok k) →
      ExternalsMore.AnyWalkedCtxSpec walks root Unit ∧ ArcCloneSpec strong ∧
      InstallCredentialKeyContract view walks root ukEnts kiEnts weakTo weak drops ∧
      (strong k : Int) ≤ Std.Isize.max ∧ (weak self user k : Int) ≤ Std.Isize.max ∧
      drops self user k) :
    populate_cache_from_super_key_blob self user algorithm entry pw ⦃
        ((res : core.result.Result SuperKeyArc anyhow.Error), (self1 : SuperKeyManager)) =>
      match res with
      | .Ok k =>
          extract_super_key_from_key_entry algorithm entry pw none = ok (.Ok k) ∧
          install_credential_encrypted_key_for_user self user k = ok (.Ok (), self1) ∧
          view k = ⟨algorithm, .DatabaseId entry.id, none⟩ ∧ PasswordBlob entry ∧
          self1.data.boot_level_key_cache = self.data.boot_level_key_cache ∧
          (∃ w, MapUpdate kiEnts self.data.key_index self1.data.key_index entry.id w ∧
            weakTo w k) ∧
          CredentialInstalled ukEnts UserSuperKeys.credential_encrypted userKeysRest
            (none, none, none) self.data.user_keys self1.data.user_keys user k
      | .Err e =>
          self1 = self ∧ ∃ x,
            extract_super_key_from_key_entry algorithm entry pw none = ok (.Err x) ∧
            root e = root x ⦄

/-- info: 'keystore2.super_key.SuperKeyManager.populate_cache_from_super_key_blob_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 SuperKey,
 alloc.fmt.format,
 alloc.sync.Arc,
 alloc.sync.Weak,
 keystore2_crypto.zvec.ZVec,
 extract_super_key_from_key_entry,
 install_credential_encrypted_key_for_user,
 I64.Insts.CoreHashHash.hash,
 alloc.collections.vec_deque.VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 std.collections.hash.map.HashMap,
 Mutex,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.sync.Arc.Insts.CoreCloneClone.clone,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms populate_cache_from_super_key_blob_spec

end keystore2.super_key.SuperKeyManager

namespace keystore2.super_key.SuperKeyManager.get_credential_encrypted_key_by_user_id_internal
namespace closure.Insts.CoreOpsFunctionFnOnceTupleShared0UserSuperKeysOptionArcSuperKey
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey

recall call_once_spec (hasref : OptionAsRefSpec SuperKeyArc) (strong : SuperKeyArc → Nat)
    (hcl : OptionClonedArcSpec strong) (e : UserSuperKeys)
    (hstrong : ∀ k, e.credential_encrypted = some k → (strong k : Int) ≤ Std.Isize.max) :
    call_once () e ⦃ (result : Option SuperKeyArc) =>
      result = e.credential_encrypted ⦄

/-- info: 'keystore2.super_key.SuperKeyManager.get_credential_encrypted_key_by_user_id_internal.closure.Insts.CoreOpsFunctionFnOnceTupleShared0UserSuperKeysOptionArcSuperKey.call_once_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 SuperKey,
 alloc.sync.Arc,
 core.option.Option.as_ref,
 core.option.OptionShared0T.cloned,
 alloc.sync.Arc.Insts.CoreCloneClone.clone] -/
#guard_msgs (whitespace := lax) in
#print axioms call_once_spec

end closure.Insts.CoreOpsFunctionFnOnceTupleShared0UserSuperKeysOptionArcSuperKey
end keystore2.super_key.SuperKeyManager.get_credential_encrypted_key_by_user_id_internal

namespace keystore2.super_key.SuperKeyManager
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey
open alloc.vec
open keystore2_crypto.zvec.ZVec.Insts

recall encrypt_with_password_spec (root : anyhow.Error → ErrRoot)
    (hc1 : CryptoStrCtxSpec root (alloc.vec.Vec Std.U8))
    (ents : MetaEntries) (hkdf : KdfFn) (gcmOpen : GcmOpenFn)
    (super_key : Slice Std.U8) (pw : keystore2_crypto.Password)
    (hcalls : PasswordEncryptionContract root ents hkdf super_key pw)
    (hsealed : ∀ salt dk s ct iv tag, keystore2_crypto.generate_salt = ok (.Ok salt) →
      derivePasswordKey pw salt = ok (.Ok dk) → CoreOpsDerefDerefSliceU8.deref dk = ok s →
      keystore2_crypto.aes_gcm_encrypt super_key s = ok (.Ok (ct, iv, tag)) →
      KeystoreCryptoGenerateSaltSpec ∧ EcCrypto.AesGcmEncryptSpec ∧ AesGcmSealSpec gcmOpen) :
    encrypt_with_password super_key pw ⦃ (result :
        core.result.Result (alloc.vec.Vec Std.U8 × database.BlobMetaData) anyhow.Error) =>
      match result with
      | .Ok (ct, m) => PasswordEncryptionOf ents hkdf gcmOpen super_key pw ct m
      | .Err e =>
          PasswordSaltFailed root e ∨ PasswordDerivationFailed root pw e ∨
          PasswordGcmEncryptionFailed root super_key pw e ⦄

/-- info: 'keystore2.super_key.SuperKeyManager.encrypt_with_password_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_crypto.aes_gcm_encrypt,
 keystore2_crypto.generate_salt,
 alloc.fmt.format,
 database.BlobMetaData.new,
 keystore2_crypto.Password.derive_key_hkdf,
 keystore2_crypto.zvec.ZVec,
 I64.Insts.CoreHashHash.hash,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.fmt.Arguments.from_str_nonconst,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 CoreOpsDerefDerefSliceU8.deref,
 std.collections.hash.map.HashMap.insert,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreDefaultDefault.default,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms encrypt_with_password_spec

end keystore2.super_key.SuperKeyManager

namespace keystore2.super_key.SuperKeyManager
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey

recall get_or_create_super_key_spec (root : anyhow.Error → ErrRoot)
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
          NewSuperKeyCreateFailed root self db user key_type password reencrypt_with e db1) ⦄

/-- info: 'keystore2.super_key.SuperKeyManager.get_or_create_super_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 SuperKey,
 alloc.sync.Arc,
 alloc.sync.Weak,
 database.KeystoreDB.load_super_key,
 keystore2_crypto.zvec.ZVec,
 create_super_key,
 extract_super_key_from_key_entry,
 I64.Insts.CoreHashHash.hash,
 alloc.collections.vec_deque.VecDeque,
 core.sync.atomic.Atomic,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms get_or_create_super_key_spec

recall log_status_of_unlocked_device_required_keys_spec
    (user : utils.AndroidUserId) (entry : UserSuperKeys) (hcmp : LogLevelPartialCmpSpec)
    (h_log : core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
        log.Level.Info log.STATIC_MAX_LEVEL = ok true →
      LogMaxLevelSpec ∧
      ∀ lf, log.max_level = ok lf →
        core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
          log.Level.Info lf = ok true →
        LogLocSpec ∧ LogPrivateApiLogSpec) :
    log_status_of_unlocked_device_required_keys user entry ⦃ (result : Unit) =>
      result = () ⦄

/-- info: 'keystore2.super_key.SuperKeyManager.log_status_of_unlocked_device_required_keys_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 log.Metadata,
 log.Record,
 log.max_level,
 SuperKey,
 alloc.sync.Arc,
 log.__private_api.loc,
 log.__private_api.log,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 core.panic.location.Location,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log] -/
#guard_msgs (whitespace := lax) in
#print axioms log_status_of_unlocked_device_required_keys_spec

end keystore2.super_key.SuperKeyManager

namespace Keystore2Verify.SuperKey

section GetOrCreateSuperKey
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.Globals

recall SuperKeyManager_get_or_create_super_key_load_fails
    (self : super_key.SuperKeyManager) (db : database.KeystoreDB)
    (user : utils.AndroidUserId) (key_type : super_key.SuperKeyType)
    (password : keystore2_crypto.Password) (reencrypt_with : Option SuperKeyArc)
    (dropsRw : SuperKeyArc → Prop) (hrw : ReencryptDropReturns dropsRw reencrypt_with) (er : Error)
    (hload : database.KeystoreDB.load_super_key db key_type user = fail er) :
    super_key.SuperKeyManager.get_or_create_super_key self db user key_type password
      reencrypt_with = fail er

/-- info: 'Keystore2Verify.SuperKey.SuperKeyManager_get_or_create_super_key_load_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 rusqlite.Connection,
 super_key.SuperKey,
 alloc.sync.Arc,
 alloc.sync.Weak,
 database.KeystoreDB.load_super_key,
 keystore2_crypto.zvec.ZVec,
 super_key.SuperKeyManager.create_super_key,
 super_key.SuperKeyManager.extract_super_key_from_key_entry,
 alloc.collections.vec_deque.VecDeque,
 core.sync.atomic.Atomic,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock] -/
#guard_msgs (whitespace := lax) in
#print axioms SuperKeyManager_get_or_create_super_key_load_fails

recall SuperKeyManager_get_or_create_super_key_create_fails
    (self : super_key.SuperKeyManager) (db db1 : database.KeystoreDB)
    (user : utils.AndroidUserId) (key_type : super_key.SuperKeyType)
    (password : keystore2_crypto.Password) (reencrypt_with : Option SuperKeyArc) (er : Error)
    (hload : database.KeystoreDB.load_super_key db key_type user = ok (.Ok none, db1))
    (hcreate : super_key.SuperKeyManager.create_super_key self db1 user key_type password
      reencrypt_with = fail er) :
    super_key.SuperKeyManager.get_or_create_super_key self db user key_type password
      reencrypt_with = fail er

/-- info: 'Keystore2Verify.SuperKey.SuperKeyManager_get_or_create_super_key_create_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 rusqlite.Connection,
 super_key.SuperKey,
 alloc.sync.Arc,
 alloc.sync.Weak,
 database.KeystoreDB.load_super_key,
 keystore2_crypto.zvec.ZVec,
 super_key.SuperKeyManager.create_super_key,
 super_key.SuperKeyManager.extract_super_key_from_key_entry,
 alloc.collections.vec_deque.VecDeque,
 core.sync.atomic.Atomic,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock] -/
#guard_msgs (whitespace := lax) in
#print axioms SuperKeyManager_get_or_create_super_key_create_fails

end GetOrCreateSuperKey

end Keystore2Verify.SuperKey
