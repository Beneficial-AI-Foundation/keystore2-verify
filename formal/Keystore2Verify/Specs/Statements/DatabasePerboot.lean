/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.DatabasePerboot.AuthTokenId
import Keystore2Verify.Proofs.DatabasePerboot.AuthTokenEntryWrap
import Keystore2Verify.Proofs.DatabasePerboot.PerbootDB

/-!
# Exported statements for `DatabasePerboot`

The statements of `Proofs/DatabasePerboot/`, restated with `recall`.
-/

namespace keystore2.database.perboot.AuthTokenId.Insts.CoreCmpPartialEqAuthTokenId
open Aeneas Aeneas.Std Result
open Keystore2Verify.DatabasePerboot

recall eq_spec (self other : AuthTokenId)
    (hEq : self.user_id = other.user_id → self.auth_id = other.auth_id →
      HardwareAuthenticatorTypeEqSpec) :
    eq self other ⦃ (result : Bool) =>
      (result = true ↔ self = other) ⦄

/-- info: 'keystore2.database.perboot.AuthTokenId.Insts.CoreCmpPartialEqAuthTokenId.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpPartialEqHardwareAuthenticatorType.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.database.perboot.AuthTokenId.Insts.CoreCmpPartialEqAuthTokenId

namespace keystore2.database.perboot.AuthTokenId.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.DatabasePerboot

recall cmp_spec (self other : AuthTokenId)
    (h : self.user_id = other.user_id → self.auth_id = other.auth_id →
      ExternalsMore.HardwareAuthenticatorTypeTraitsSpec) :
    cmp self other ⦃ (result : Ordering) =>
      result = (compare (idNum self.user_id) (idNum other.user_id)).then
        ((compare (idNum self.auth_id) (idNum other.auth_id)).then
          (compare (self.authenticator_type : Std.I32).val
            (other.authenticator_type : Std.I32).val)) ⦄

/-- info: 'keystore2.database.perboot.AuthTokenId.Insts.CoreCmpOrd.cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpOrd.cmp] -/
#guard_msgs (whitespace := lax) in
#print axioms cmp_spec

end keystore2.database.perboot.AuthTokenId.Insts.CoreCmpOrd

namespace keystore2.database.perboot.AuthTokenId.Insts.CoreCmpPartialOrdAuthTokenId
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : AuthTokenId)
    (h : CoreCmpOrd.cmp self other ⦃ fun _ => True ⦄) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      ∃ o, CoreCmpOrd.cmp self other = ok o ∧ result = some o ⦄

/-- info: 'keystore2.database.perboot.AuthTokenId.Insts.CoreCmpPartialOrdAuthTokenId.partial_cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpOrd.cmp] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_cmp_spec

end keystore2.database.perboot.AuthTokenId.Insts.CoreCmpPartialOrdAuthTokenId

namespace keystore2.database.perboot.AuthTokenId
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

recall from_auth_token_spec (tok : HardwareAuthToken.HardwareAuthToken) :
    from_auth_token tok ⦃ (result : AuthTokenId) =>
      result =
        { user_id := tok.userId, auth_id := tok.authenticatorId,
          authenticator_type := tok.authenticatorType } ⦄

/-- info: 'keystore2.database.perboot.AuthTokenId.from_auth_token_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms from_auth_token_spec

end keystore2.database.perboot.AuthTokenId

namespace keystore2.database.perboot.AuthTokenEntryWrap.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open Keystore2Verify.DatabasePerboot

recall clone_spec (self : AuthTokenEntryWrap) (hC : HardwareAuthTokenCloneSpec) :
    clone self ⦃ (result : AuthTokenEntryWrap) =>
      result = self ⦄

/-- info: 'keystore2.database.perboot.AuthTokenEntryWrap.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthToken.HardwareAuthToken.Insts.CoreCloneClone.clone] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.database.perboot.AuthTokenEntryWrap.Insts.CoreCloneClone

namespace keystore2.database.perboot.AuthTokenEntryWrap.Insts.CoreCmpPartialEqAuthTokenEntryWrap
open Aeneas Aeneas.Std Result
open Keystore2Verify.DatabasePerboot

recall eq_spec (self other : AuthTokenEntryWrap)
    (hEq : self.auth_token.userId = other.auth_token.userId →
      self.auth_token.authenticatorId = other.auth_token.authenticatorId →
      HardwareAuthenticatorTypeEqSpec) :
    eq self other ⦃ (result : Bool) =>
      (result = true ↔ idOf self.auth_token = idOf other.auth_token) ⦄

/-- info: 'keystore2.database.perboot.AuthTokenEntryWrap.Insts.CoreCmpPartialEqAuthTokenEntryWrap.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpPartialEqHardwareAuthenticatorType.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.database.perboot.AuthTokenEntryWrap.Insts.CoreCmpPartialEqAuthTokenEntryWrap

namespace keystore2.database.perboot.AuthTokenEntryWrap.Insts.CoreHashHash
open Aeneas Aeneas.Std Result
open Keystore2Verify.DatabasePerboot

recall hash_spec {H : Type} (corehashHasherInst : core.hash.Hasher H)
    (self : AuthTokenEntryWrap) (state : H)
    (h_id_hash : AuthTokenId.Insts.CoreHashHash.hash corehashHasherInst
      (idOf self.auth_token) state ⦃ fun _ => True ⦄) :
    hash corehashHasherInst self state ⦃ (result : H) =>
      AuthTokenId.Insts.CoreHashHash.hash corehashHasherInst
        (idOf self.auth_token) state = ok result ∧
      ∀ other : AuthTokenEntryWrap,
        idOf other.auth_token = idOf self.auth_token →
        hash corehashHasherInst other state = ok result ⦄

/-- info: 'keystore2.database.perboot.AuthTokenEntryWrap.Insts.CoreHashHash.hash_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreHashHash.hash] -/
#guard_msgs (whitespace := lax) in
#print axioms hash_spec

end keystore2.database.perboot.AuthTokenEntryWrap.Insts.CoreHashHash

namespace keystore2.database.perboot.PerbootDB.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open keystore2.std.sync.poison.rwlock
open Keystore2Verify Keystore2Verify.DatabasePerboot

recall default_spec
    (task : RwLock (Option (alloc.sync.Arc async_task.AsyncTask)) →
      Option (alloc.sync.Arc async_task.AsyncTask))
    (tokens : RwLock TokenSet → TokenSet) (elems : TokenSet → List AuthTokenEntryWrap)
    (hrw : ExternalsMore.RwLockDefaultSpec task tokens elems)
    (hseed : ExternalsMore.HasherSeeded) :
    «default» ⦃ (result : PerbootDB) =>
      ∃ rl, result = { auth_tokens := rl } ∧ elems (tokens rl) = [] ∧
        (∃ g, RwLock.read rl = ok (.Ok g)) ∧
        (∃ g, RwLock.write rl = ok (.Ok g)) ⦄

/-- info: 'keystore2.database.perboot.PerbootDB.Insts.CoreDefaultDefault.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 async_task.AsyncTaskState,
 alloc.sync.Arc,
 std.hash.random.RandomState,
 std.sync.poison.PoisonError,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 RwLock,
 RwLockReadGuard,
 RwLockWriteGuard,
 core.option.Option.Insts.CoreDefaultDefault.default,
 RwLock.read,
 RwLock.write,
 std.hash.random.RandomState.Insts.CoreDefaultDefault.default,
 std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
 RwLock.Insts.CoreDefaultDefault.default] -/
#guard_msgs (whitespace := lax) in
#print axioms default_spec

end keystore2.database.perboot.PerbootDB.Insts.CoreDefaultDefault

namespace keystore2.database.perboot.PerbootDB
open Aeneas Aeneas.Std Result
open keystore2.std.sync.poison.rwlock
open keystore2.std.collections.hash.set
open keystore2.std.hash.random.RandomState.Insts
open Keystore2Verify.DatabasePerboot
open Aeneas.Std.core.result.Result renaming Ok → ROk

recall insert_auth_token_entry_spec (self : PerbootDB) (entry : database.AuthTokenEntry)
    (held : RwLockWriteGuard TokenSet → TokenSet) (hdm : TokenSetWriteDerefMutSpec held)
    (view : TokenSet → AuthTokenId → Option AuthTokenEntryWrap)
    (replace : TokenReplaceSpec view)
    (g : RwLockWriteGuard TokenSet) (r : Option AuthTokenEntryWrap × TokenSet)
    (hw : RwLock.write self.auth_tokens = ok (ROk g))
    (hr : HashSet.replace AuthTokenEntryWrap.Insts.CoreCmpEq AuthTokenEntryWrap.Insts.CoreHashHash
      CoreHashBuildHasherDefaultHasher (held g) entry = ok r) :
    insert_auth_token_entry self entry ⦃ (result : Unit) =>
      r.1 = view (held g) (idOf entry.auth_token) ∧
      view r.2 (idOf entry.auth_token) = some entry ∧
      ∀ id, id ≠ idOf entry.auth_token → view r.2 id = view (held g) id ⦄

/-- info: 'keystore2.database.perboot.PerbootDB.insert_auth_token_entry_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.sync.poison.PoisonError,
 HashSet,
 RwLock,
 RwLockWriteGuard,
 HashSet.replace,
 RwLock.write,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 CoreHashBuildHasherDefaultHasher.build_hasher,
 std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt,
 RwLockWriteGuard.Insts.CoreOpsDerefDerefMut.deref_mut,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpPartialEqHardwareAuthenticatorType.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreHashHash.hash] -/
#guard_msgs (whitespace := lax) in
#print axioms insert_auth_token_entry_spec

recall auth_tokens_len_spec (self : PerbootDB)
    (held : RwLockReadGuard TokenSet → TokenSet) (elems : TokenSet → List AuthTokenEntryWrap)
    (hd : TokenSetReadDerefSpec held) (hl : TokenSetLenSpec elems)
    (g : RwLockReadGuard TokenSet) (hr : RwLock.read self.auth_tokens = ok (ROk g)) :
    auth_tokens_len self ⦃ (result : Usize) =>
      result.val = (elems (held g)).length ⦄

/-- info: 'keystore2.database.perboot.PerbootDB.auth_tokens_len_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.hash.random.RandomState,
 std.sync.poison.PoisonError,
 HashSet,
 RwLock,
 RwLockReadGuard,
 HashSet.len,
 RwLock.read,
 std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt,
 RwLockReadGuard.Insts.CoreOpsDerefDeref.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms auth_tokens_len_spec

recall new_spec
    (task : RwLock (Option (alloc.sync.Arc async_task.AsyncTask)) →
      Option (alloc.sync.Arc async_task.AsyncTask))
    (tokens : RwLock TokenSet → TokenSet) (elems : TokenSet → List AuthTokenEntryWrap)
    (hrw : Keystore2Verify.ExternalsMore.RwLockDefaultSpec task tokens elems)
    (hseed : Keystore2Verify.ExternalsMore.HasherSeeded) :
    new ⦃ (result : PerbootDB) =>
      ∃ rl, result = { auth_tokens := rl } ∧ elems (tokens rl) = [] ∧
        (∃ g, RwLock.read rl = ok (ROk g)) ∧
        (∃ g, RwLock.write rl = ok (ROk g)) ⦄

/-- info: 'keystore2.database.perboot.PerbootDB.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 async_task.AsyncTaskState,
 alloc.sync.Arc,
 std.hash.random.RandomState,
 std.sync.poison.PoisonError,
 HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 RwLock,
 RwLockReadGuard,
 RwLockWriteGuard,
 core.option.Option.Insts.CoreDefaultDefault.default,
 RwLock.read,
 RwLock.write,
 CoreDefaultDefault.default,
 HashSetTSGlobal.Insts.CoreDefaultDefault.default,
 RwLock.Insts.CoreDefaultDefault.default] -/
#guard_msgs (whitespace := lax) in
#print axioms new_spec

end keystore2.database.perboot.PerbootDB

namespace Keystore2Verify.DatabasePerboot

section AuthTokenEntryWrap
open Aeneas Aeneas.Std Result keystore2
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open database.perboot
open AuthTokenEntryWrap.Insts
open CoreCloneClone renaming clone → wrapClone
open CoreHashHash renaming hash → wrapHash
open CoreCmpPartialEqAuthTokenEntryWrap renaming eq → wrapEq
open AuthTokenId.Insts.CoreHashHash renaming hash → idHash
open HardwareAuthToken.HardwareAuthToken.Insts.CoreCloneClone renaming clone → hatClone
open HardwareAuthenticatorType.HardwareAuthenticatorType.Insts
open CoreCmpPartialEqHardwareAuthenticatorType renaming eq → hatyEq

recall auth_token_entry_wrap_hash {H : Type} (inst : core.hash.Hasher H)
    (self : AuthTokenEntryWrap) (state : H) :
    wrapHash inst self state
      = idHash inst (idOf self.auth_token) state

/-- info: 'Keystore2Verify.DatabasePerboot.auth_token_entry_wrap_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreHashHash.hash] -/
#guard_msgs (whitespace := lax) in
#print axioms auth_token_entry_wrap_hash

end AuthTokenEntryWrap

section PerbootDB
open Aeneas Aeneas.Std Result keystore2
open keystore2.std.sync.poison.rwlock
open keystore2.std.collections.hash.set
open database.perboot
open PerbootDB.Insts.CoreDefaultDefault renaming «default» → perbootDefault
open RwLock.Insts.CoreDefaultDefault renaming «default» → rwLockDefault
open RwLockWriteGuard.Insts.CoreOpsDerefDerefMut renaming deref_mut → guardDerefMut
open RwLockReadGuard.Insts.CoreOpsDerefDeref renaming deref → guardDeref
open keystore2.std.hash.random.RandomState.Insts
open keystore2.std.sync.poison
open std.hash.random
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr

recall perboot_db_new : PerbootDB.new = perbootDefault

/-- info: 'Keystore2Verify.DatabasePerboot.perboot_db_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RandomState,
 HashSet,
 RwLock,
 CoreDefaultDefault.default,
 HashSetTSGlobal.Insts.CoreDefaultDefault.default,
 RwLock.Insts.CoreDefaultDefault.default] -/
#guard_msgs (whitespace := lax) in
#print axioms perboot_db_new

end PerbootDB

end Keystore2Verify.DatabasePerboot
