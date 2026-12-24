/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Service.ListEntries
import Keystore2Verify.Proofs.Service.CountNumEntries
import Keystore2Verify.Proofs.Service.GetSupplementaryAttestationInfo

/-!
# Exported statements for `Service`

The statements of `Proofs/Service/`, restated with `recall`.
-/

namespace keystore2.service.KeystoreService.list_entries.closure.Insts
namespace CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecKeyDescriptorError
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Service
open keystore2.android_system_keystore2.aidl.android.system.keystore2
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut

recall call_once_spec
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbList : database.KeystoreDB → Domain.Domain → Std.I64 → Option Str →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (hlist : ListKeyEntriesContract walks root legacy dbList entries)
    (domain : Domain.Domain) (nspace : Std.I64)
    (db : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut db = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error)
    (kd' : database.KeystoreDB)
    (hcall : utils.list_key_entries kd domain nspace none = ok (r, kd')) :
    call_once (domain, nspace) db
      ⦃ (result : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error) =>
      result = r ∧
      (∀ v, result = .Ok v → IntendedPage (entries kd domain nspace) domain nspace none v.val) ∧
      (∀ e, PhaseErr (legacy kd domain nspace) (dbList kd domain nspace none) e → walks e →
        ∃ e', result = .Err e' ∧ walks e' ∧ root e' = root e) ∧
      (legacy kd domain nspace = some (.Ok ()) → dbList kd domain nspace none = some (.Ok ()) →
        ∃ v, result = .Ok v ∧
          IntendedPage (entries kd domain nspace) domain nspace none v.val) ⦄

/-- info: 'keystore2.service.KeystoreService.list_entries.closure.Insts.CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecKeyDescriptorError.call_once_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 utils.list_key_entries,
 alloc.sync.Arc,
 core.cell.RefCell,
 core.cell.RefMut,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut] -/
#guard_msgs (whitespace := lax) in
#print axioms call_once_spec

end CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecKeyDescriptorError
end keystore2.service.KeystoreService.list_entries.closure.Insts

namespace keystore2.service.KeystoreService.list_entries_batched.closure.Insts
namespace CoreOpsFunctionFnOnceTupleShared4RefCellKeystoreDBResultVecKeyDescriptorError
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Service
open keystore2.android_system_keystore2.aidl.android.system.keystore2
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut

recall call_once_spec
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbList : database.KeystoreDB → Domain.Domain → Std.I64 → Option Str →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (hlist : ListKeyEntriesContract walks root legacy dbList entries)
    (domain : Domain.Domain) (nspace : Std.I64) (start_past_alias : Option Str)
    (db : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut db = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error)
    (kd' : database.KeystoreDB)
    (hcall : utils.list_key_entries kd domain nspace start_past_alias = ok (r, kd')) :
    call_once (domain, nspace, start_past_alias) db
      ⦃ (result : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error) =>
      result = r ∧
      (∀ v, result = .Ok v →
        IntendedPage (entries kd domain nspace) domain nspace start_past_alias v.val) ∧
      (∀ e, PhaseErr (legacy kd domain nspace) (dbList kd domain nspace start_past_alias) e →
        walks e → ∃ e', result = .Err e' ∧ walks e' ∧ root e' = root e) ∧
      (legacy kd domain nspace = some (.Ok ()) →
        dbList kd domain nspace start_past_alias = some (.Ok ()) →
        ∃ v, result = .Ok v ∧
          IntendedPage (entries kd domain nspace) domain nspace start_past_alias v.val) ⦄

/-- info: 'keystore2.service.KeystoreService.list_entries_batched.closure.Insts.CoreOpsFunctionFnOnceTupleShared4RefCellKeystoreDBResultVecKeyDescriptorError.call_once_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 utils.list_key_entries,
 alloc.sync.Arc,
 core.cell.RefCell,
 core.cell.RefMut,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut] -/
#guard_msgs (whitespace := lax) in
#print axioms call_once_spec

end CoreOpsFunctionFnOnceTupleShared4RefCellKeystoreDBResultVecKeyDescriptorError
end keystore2.service.KeystoreService.list_entries_batched.closure.Insts

namespace keystore2.service.KeystoreService.count_num_entries.closure.Insts
namespace CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultI32Error
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Service
open keystore2.android_system_keystore2.aidl.android.system.keystore2
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut

recall call_once_spec
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbCount : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (hcount : CountKeyEntriesContract walks root legacy dbCount entries)
    (domain : Domain.Domain) (nspace : Std.I64)
    (db : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut db = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result Std.I32 anyhow.Error) (kd' : database.KeystoreDB)
    (hcall : utils.count_key_entries kd domain nspace = ok (r, kd')) :
    call_once (domain, nspace) db
      ⦃ (result : core.result.Result Std.I32 anyhow.Error) =>
      result = r ∧
      (∀ n, result = .Ok n → ((entries kd domain nspace).dedup.length : Int) ≤ Std.I32.max →
        n.val = (entries kd domain nspace).dedup.length) ∧
      (∀ e, PhaseErr (legacy kd domain nspace) (dbCount kd domain nspace) e → walks e →
        ∃ e', result = .Err e' ∧ walks e' ∧ root e' = root e) ∧
      (legacy kd domain nspace = some (.Ok ()) → dbCount kd domain nspace = some (.Ok ()) →
        ∃ n, result = .Ok n ∧
          (((entries kd domain nspace).dedup.length : Int) ≤ Std.I32.max →
            n.val = (entries kd domain nspace).dedup.length)) ⦄

/-- info: 'keystore2.service.KeystoreService.count_num_entries.closure.Insts.CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultI32Error.call_once_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 utils.count_key_entries,
 alloc.sync.Arc,
 core.cell.RefCell,
 core.cell.RefMut,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut] -/
#guard_msgs (whitespace := lax) in
#print axioms call_once_spec

end CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultI32Error
end keystore2.service.KeystoreService.count_num_entries.closure.Insts

namespace keystore2.service.KeystoreService
open Aeneas Aeneas.Std Result
open keystore2.android_system_keystore2.aidl.android.system.keystore2
open list_entries.closure.Insts
  renaming
    CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecKeyDescriptorError → listClosure
open list_entries_batched.closure.Insts
  renaming
    CoreOpsFunctionFnOnceTupleShared4RefCellKeystoreDBResultVecKeyDescriptorError → batchClosure
open count_num_entries.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultI32Error → countClosure
open Keystore2Verify.Externals Keystore2Verify.AttestationKeyUtils
open Keystore2Verify.ExternalsMore Keystore2Verify.Service
open Keystore2Verify.Permission (invalidArgumentError)
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open keystore2.std.sync.poison.rwlock

recall list_entries_spec (self : service.KeystoreService) (domain : Domain.Domain)
    («namespace» : Std.I64)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hcalls : ServiceLookupDispatchContract listClosure (fun k => (k.domain, k.nspace)) self domain
      «namespace» cell) :
    list_entries self domain «namespace»
      ⦃ (result : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error) =>
      ServiceLookupDispatchOutcome listClosure (fun k => (k.domain, k.nspace)) self domain
        «namespace» result ∧
      (∀ k lk c, LookupResolves uid getInfo listPerm walks root domain «namespace» k →
        globals.DB = ok lk → cell lk = some c →
        listClosure.call_once (k.domain, k.nspace) c = ok result) ∧
      (∀ rc, LookupRejects uid getInfo listPerm walks root domain «namespace» rc →
        ∃ e, result = .Err e ∧ root e = rc) ⦄

/-- info: 'keystore2.service.KeystoreService.list_entries_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 globals.DB,
 rusqlite.Connection,
 KeystoreService,
 utils.count_key_entries,
 utils.list_key_entries,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefMut,
 database.KeystoreDB.check_and_update_key_usage_count,
 database.KeystoreDB.get_app_uids_affected_by_sid,
 get_key_descriptor_for_lookup,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.cell.RefCell.borrow,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 std.thread.local.LocalKey,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 RwLock,
 std.thread.local.LocalKey.with,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms list_entries_spec

recall list_entries_batched_spec (self : service.KeystoreService) (domain : Domain.Domain)
    («namespace» : Std.I64) (start_past_alias : Option Str)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hcalls : ServiceLookupDispatchContract batchClosure
      (fun k => (k.domain, k.nspace, start_past_alias)) self domain «namespace» cell) :
    list_entries_batched self domain «namespace» start_past_alias
      ⦃ (result : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error) =>
      ServiceLookupDispatchOutcome batchClosure (fun k => (k.domain, k.nspace, start_past_alias))
        self domain «namespace» result ∧
      (∀ k lk c, LookupResolves uid getInfo listPerm walks root domain «namespace» k →
        globals.DB = ok lk → cell lk = some c →
        batchClosure.call_once (k.domain, k.nspace, start_past_alias) c = ok result) ∧
      (∀ rc, LookupRejects uid getInfo listPerm walks root domain «namespace» rc →
        ∃ e, result = .Err e ∧ root e = rc) ⦄

/-- info: 'keystore2.service.KeystoreService.list_entries_batched_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 globals.DB,
 rusqlite.Connection,
 KeystoreService,
 utils.count_key_entries,
 utils.list_key_entries,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefMut,
 database.KeystoreDB.check_and_update_key_usage_count,
 database.KeystoreDB.get_app_uids_affected_by_sid,
 get_key_descriptor_for_lookup,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.cell.RefCell.borrow,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 std.thread.local.LocalKey,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 RwLock,
 std.thread.local.LocalKey.with,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms list_entries_batched_spec

recall count_num_entries_spec (self : service.KeystoreService) (domain : Domain.Domain)
    («namespace» : Std.I64)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hcalls : ServiceLookupDispatchContract countClosure (fun k => (k.domain, k.nspace)) self
      domain «namespace» cell) :
    count_num_entries self domain «namespace»
      ⦃ (result : core.result.Result Std.I32 anyhow.Error) =>
      ServiceLookupDispatchOutcome countClosure (fun k => (k.domain, k.nspace)) self domain
        «namespace» result ∧
      (∀ k lk c, LookupResolves uid getInfo listPerm walks root domain «namespace» k →
        globals.DB = ok lk → cell lk = some c →
        countClosure.call_once (k.domain, k.nspace) c = ok result) ∧
      (∀ rc, LookupRejects uid getInfo listPerm walks root domain «namespace» rc →
        ∃ e, result = .Err e ∧ root e = rc) ⦄

/-- info: 'keystore2.service.KeystoreService.count_num_entries_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 globals.DB,
 rusqlite.Connection,
 KeystoreService,
 utils.count_key_entries,
 utils.list_key_entries,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefMut,
 database.KeystoreDB.check_and_update_key_usage_count,
 database.KeystoreDB.get_app_uids_affected_by_sid,
 get_key_descriptor_for_lookup,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.cell.RefCell.borrow,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 std.thread.local.LocalKey,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 RwLock,
 std.thread.local.LocalKey.with,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms count_num_entries_spec

recall get_supplementary_attestation_info_spec (root : anyhow.Error → ErrRoot)
    (self : service.KeystoreService) (tag : Tag.Tag)
    (hfmt : AllocFmtFormatSpec) (hks : KsCtxAssumption root (alloc.vec.Vec Std.U8))
    (h_info : tag = (-1879047468)#i32 → globals.ENCODED_MODULE_INFO ⦃ fun _ => True ⦄)
    (h_read : ∀ rl, tag = (-1879047468)#i32 → globals.ENCODED_MODULE_INFO = ok rl →
      RwLock.read rl ⦃ (r : core.result.Result (RwLockReadGuard (Option (alloc.vec.Vec Std.U8)))
        (std.sync.poison.PoisonError (RwLockReadGuard (Option (alloc.vec.Vec Std.U8))))) =>
        ∃ g, r = .Ok g ⦄)
    (h_deref : ∀ rl g, tag = (-1879047468)#i32 → globals.ENCODED_MODULE_INFO = ok rl →
      RwLock.read rl = ok (.Ok g) →
      RwLockReadGuard.Insts.CoreOpsDerefDeref.deref g ⦃ fun _ => True ⦄)
    (h_rest : ∀ rl g o, tag = (-1879047468)#i32 → globals.ENCODED_MODULE_INFO = ok rl →
      RwLock.read rl = ok (.Ok g) → RwLockReadGuard.Insts.CoreOpsDerefDeref.deref g = ok o →
      Keystore2Verify.ExternalsMore.OptionBytesCloneSpec ∧
      ResponseCode.ResponseCode.INFO_NOT_AVAILABLE ⦃ fun _ => True ⦄ ∧
      CoreFmtArgumentsFromStrNonconstSpec) :
    get_supplementary_attestation_info self tag
      ⦃ (result : core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) =>
      match result with
      | .Ok v => tag = (-1879047468)#i32 ∧ ∃ rl g, globals.ENCODED_MODULE_INFO = ok rl ∧
          RwLock.read rl = ok (.Ok g) ∧
          RwLockReadGuard.Insts.CoreOpsDerefDeref.deref g = ok (some v)
      | .Err e =>
          (tag ≠ (-1879047468)#i32 ∧ root e = ErrRoot.ks invalidArgumentError) ∨
          (tag = (-1879047468)#i32 ∧ ∃ rl g rc, globals.ENCODED_MODULE_INFO = ok rl ∧
            RwLock.read rl = ok (.Ok g) ∧
            RwLockReadGuard.Insts.CoreOpsDerefDeref.deref g = ok none ∧
            ResponseCode.ResponseCode.INFO_NOT_AVAILABLE = ok rc ∧
            root e = ErrRoot.ks (error.Error.Rc rc)) ⦄

/-- info: 'keystore2.service.KeystoreService.get_supplementary_attestation_info_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 KeystoreService,
 alloc.fmt.format,
 core.fmt.Arguments.from_str_nonconst,
 std.sync.poison.PoisonError,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 RwLock,
 RwLockReadGuard,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.result.Result.Insts.AnyhowContext.context,
 RwLock.new,
 RwLock.read,
 std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt,
 ResponseCode.ResponseCode.INFO_NOT_AVAILABLE,
 RwLockReadGuard.Insts.CoreOpsDerefDeref.deref,
 Tag.Tag.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms get_supplementary_attestation_info_spec

end keystore2.service.KeystoreService

namespace Keystore2Verify.Service

section ListEntries
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open android_system_keystore2.aidl.android.system.keystore2
open service.KeystoreService
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut
open service.KeystoreService.list_entries.closure.Insts
  renaming
    CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecKeyDescriptorError → listClosure
open service.KeystoreService.list_entries_batched.closure.Insts
  renaming
    CoreOpsFunctionFnOnceTupleShared4RefCellKeystoreDBResultVecKeyDescriptorError → batchClosure

recall list_entries_tls_panics (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (k : KeyDescriptor.KeyDescriptor)
    (hres : LookupResolves uid getInfo listPerm walks root domain ns k)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (hdb : globals.DB = ok lk) (hcell : cell lk = none) :
    list_entries self domain ns = fail Error.panic

/-- info: 'Keystore2Verify.Service.list_entries_tls_panics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 globals.DB,
 rusqlite.Connection,
 service.KeystoreService,
 utils.count_key_entries,
 utils.list_key_entries,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefMut,
 database.KeystoreDB.check_and_update_key_usage_count,
 database.KeystoreDB.get_app_uids_affected_by_sid,
 get_key_descriptor_for_lookup,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.cell.RefCell.borrow,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 std.thread.local.LocalKey,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 std.thread.local.LocalKey.with,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms list_entries_tls_panics

recall list_entries_closure_fails (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (k : KeyDescriptor.KeyDescriptor)
    (hres : LookupResolves uid getInfo listPerm walks root domain ns k)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (hdb : globals.DB = ok lk) (hcell : cell lk = some c) (er : Error)
    (hcl : listClosure.call_once (k.domain, k.nspace) c = fail er) :
    list_entries self domain ns = fail er

/-- info: 'Keystore2Verify.Service.list_entries_closure_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 globals.DB,
 rusqlite.Connection,
 service.KeystoreService,
 utils.count_key_entries,
 utils.list_key_entries,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefMut,
 database.KeystoreDB.check_and_update_key_usage_count,
 database.KeystoreDB.get_app_uids_affected_by_sid,
 get_key_descriptor_for_lookup,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.cell.RefCell.borrow,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 std.thread.local.LocalKey,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 std.thread.local.LocalKey.with,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms list_entries_closure_fails

recall list_entries_batched_tls_panics (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64) (start_past_alias : Option Str)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (k : KeyDescriptor.KeyDescriptor)
    (hres : LookupResolves uid getInfo listPerm walks root domain ns k)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (hdb : globals.DB = ok lk) (hcell : cell lk = none) :
    list_entries_batched self domain ns start_past_alias = fail Error.panic

/-- info: 'Keystore2Verify.Service.list_entries_batched_tls_panics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 globals.DB,
 rusqlite.Connection,
 service.KeystoreService,
 utils.count_key_entries,
 utils.list_key_entries,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefMut,
 database.KeystoreDB.check_and_update_key_usage_count,
 database.KeystoreDB.get_app_uids_affected_by_sid,
 get_key_descriptor_for_lookup,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.cell.RefCell.borrow,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 std.thread.local.LocalKey,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 std.thread.local.LocalKey.with,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms list_entries_batched_tls_panics

recall list_entries_batched_closure_fails (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64) (start_past_alias : Option Str)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (k : KeyDescriptor.KeyDescriptor)
    (hres : LookupResolves uid getInfo listPerm walks root domain ns k)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (hdb : globals.DB = ok lk) (hcell : cell lk = some c) (er : Error)
    (hcl : batchClosure.call_once (k.domain, k.nspace, start_past_alias) c = fail er) :
    list_entries_batched self domain ns start_past_alias = fail er

/-- info: 'Keystore2Verify.Service.list_entries_batched_closure_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 globals.DB,
 rusqlite.Connection,
 service.KeystoreService,
 utils.count_key_entries,
 utils.list_key_entries,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefMut,
 database.KeystoreDB.check_and_update_key_usage_count,
 database.KeystoreDB.get_app_uids_affected_by_sid,
 get_key_descriptor_for_lookup,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.cell.RefCell.borrow,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 std.thread.local.LocalKey,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 std.thread.local.LocalKey.with,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms list_entries_batched_closure_fails

recall list_entries_closure_page
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbList : database.KeystoreDB → Domain.Domain → Std.I64 → Option Str →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (hlist : ListKeyEntriesContract walks root legacy dbList entries)
    (d : Domain.Domain) (ns : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (v : alloc.vec.Vec KeyDescriptor.KeyDescriptor)
    (hcl : listClosure.call_once (d, ns) c = ok (.Ok v)) :
    IntendedPage (entries kd d ns) d ns none v.val

/-- info: 'Keystore2Verify.Service.list_entries_closure_page' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 utils.list_key_entries,
 alloc.sync.Arc,
 core.cell.RefCell,
 core.cell.RefMut,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut] -/
#guard_msgs (whitespace := lax) in
#print axioms list_entries_closure_page

recall list_entries_batched_closure_page
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbList : database.KeystoreDB → Domain.Domain → Std.I64 → Option Str →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (hlist : ListKeyEntriesContract walks root legacy dbList entries)
    (d : Domain.Domain) (ns : Std.I64) (cursor : Option Str)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (v : alloc.vec.Vec KeyDescriptor.KeyDescriptor)
    (hcl : batchClosure.call_once (d, ns, cursor) c = ok (.Ok v)) :
    IntendedPage (entries kd d ns) d ns cursor v.val

/-- info: 'Keystore2Verify.Service.list_entries_batched_closure_page' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 utils.list_key_entries,
 alloc.sync.Arc,
 core.cell.RefCell,
 core.cell.RefMut,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut] -/
#guard_msgs (whitespace := lax) in
#print axioms list_entries_batched_closure_page

end ListEntries

section CountNumEntries
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open android_system_keystore2.aidl.android.system.keystore2
open service.KeystoreService
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut
open service.KeystoreService.count_num_entries.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultI32Error → countClosure

recall count_num_entries_tls_panics (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (k : KeyDescriptor.KeyDescriptor)
    (hres : LookupResolves uid getInfo listPerm walks root domain ns k)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (hdb : globals.DB = ok lk) (hcell : cell lk = none) :
    count_num_entries self domain ns = fail Error.panic

/-- info: 'Keystore2Verify.Service.count_num_entries_tls_panics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 globals.DB,
 rusqlite.Connection,
 service.KeystoreService,
 utils.count_key_entries,
 utils.list_key_entries,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefMut,
 database.KeystoreDB.check_and_update_key_usage_count,
 database.KeystoreDB.get_app_uids_affected_by_sid,
 get_key_descriptor_for_lookup,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.cell.RefCell.borrow,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 std.thread.local.LocalKey,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 std.thread.local.LocalKey.with,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms count_num_entries_tls_panics

recall count_num_entries_closure_fails (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (k : KeyDescriptor.KeyDescriptor)
    (hres : LookupResolves uid getInfo listPerm walks root domain ns k)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (hdb : globals.DB = ok lk) (hcell : cell lk = some c) (er : Error)
    (hcl : countClosure.call_once (k.domain, k.nspace) c = fail er) :
    count_num_entries self domain ns = fail er

/-- info: 'Keystore2Verify.Service.count_num_entries_closure_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 globals.DB,
 rusqlite.Connection,
 service.KeystoreService,
 utils.count_key_entries,
 utils.list_key_entries,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefMut,
 database.KeystoreDB.check_and_update_key_usage_count,
 database.KeystoreDB.get_app_uids_affected_by_sid,
 get_key_descriptor_for_lookup,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.cell.RefCell.borrow,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 std.thread.local.LocalKey,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 std.thread.local.LocalKey.with,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms count_num_entries_closure_fails

recall count_num_entries_closure_count
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbCount : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (hcount : CountKeyEntriesContract walks root legacy dbCount entries)
    (d : Domain.Domain) (ns : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (n : Std.I32)
    (hcl : countClosure.call_once (d, ns) c = ok (.Ok n))
    (hmax : ((entries kd d ns).dedup.length : Int) ≤ Std.I32.max) :
    n.val = (entries kd d ns).dedup.length

/-- info: 'Keystore2Verify.Service.count_num_entries_closure_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 utils.count_key_entries,
 alloc.sync.Arc,
 core.cell.RefCell,
 core.cell.RefMut,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut] -/
#guard_msgs (whitespace := lax) in
#print axioms count_num_entries_closure_count

end CountNumEntries

section GetSupplementaryAttestationInfo
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.AttestationKeyUtils
open Keystore2Verify.Permission (invalidArgumentError)
open android_system_keystore2.aidl.android.system.keystore2
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open service.KeystoreService renaming get_supplementary_attestation_info → getSupp
open std.sync.poison.rwlock

recall get_supplementary_attestation_info_poisoned (self : service.KeystoreService)
    (rl : RwLock (Option (alloc.vec.Vec Std.U8))) (hrl : globals.ENCODED_MODULE_INFO = ok rl)
    (pe : std.sync.poison.PoisonError (RwLockReadGuard (Option (alloc.vec.Vec Std.U8))))
    (hread : RwLock.read rl = ok (.Err pe)) :
    getSupp self (-1879047468)#i32 = fail Error.panic

/-- info: 'Keystore2Verify.Service.get_supplementary_attestation_info_poisoned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 service.KeystoreService,
 alloc.fmt.format,
 core.fmt.Arguments.from_str_nonconst,
 std.sync.poison.PoisonError,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 RwLock,
 RwLockReadGuard,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.result.Result.Insts.AnyhowContext.context,
 RwLock.new,
 RwLock.read,
 std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt,
 ResponseCode.ResponseCode.INFO_NOT_AVAILABLE,
 RwLockReadGuard.Insts.CoreOpsDerefDeref.deref,
 Tag.Tag.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms get_supplementary_attestation_info_poisoned

end GetSupplementaryAttestationInfo

end Keystore2Verify.Service
