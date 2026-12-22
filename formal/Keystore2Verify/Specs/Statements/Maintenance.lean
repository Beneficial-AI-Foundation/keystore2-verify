/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Maintenance.GetAppUidsAffectedBySid
import Keystore2Verify.Specs.OpenIntent.Maintenance

/-!
# Exported statements for `Maintenance`

The statements of `Proofs/Maintenance/`, restated with `recall`.
-/

namespace keystore2.maintenance.Maintenance.get_app_uids_affected_by_sid.closure.Insts
namespace CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecAppUidError
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Maintenance
open Keystore2Verify.DatabaseKeystoreDb (KeystoreConn)
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut

recall call_once_spec
    (stock : rusqlite.Connection → Prop) (sqlOwn : database.KeystoreDB → Prop)
    (intact : database.KeystoreDB → Prop)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (candidates : database.KeystoreDB → utils.AndroidUserId →
      Option (List (Std.I64 × utils.AppUid)))
    (bound : database.KeystoreDB → Std.I64 → utils.SecureUserId → Option Bool)
    (storedBound : database.KeystoreDB → Std.I64 → utils.SecureUserId → Prop)
    (hq : GetAppUidsAffectedBySidContract stock sqlOwn intact walks root candidates bound
      storedBound)
    (user : utils.AndroidUserId) (sid : utils.SecureUserId)
    (db : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut db = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (hcall : database.KeystoreDB.get_app_uids_affected_by_sid kd user sid ⦃ fun _ => True ⦄)
    (hconn : KeystoreConn stock kd.conn)
    (hks : ∀ ks, candidates kd user = some ks →
      sqlOwn kd ∧ intact kd ∧ (ks.map Prod.fst).Nodup ∧ ks.length ≤ Std.Usize.max) :
    call_once (user, sid) db ⦃ (result :
        core.result.Result (alloc.vec.Vec utils.AppUid) anyhow.Error) =>
      match result with
      | .Ok uids => ∃ ks, candidates kd user = some ks ∧ uids.val.Nodup ∧
          (∀ u, u ∈ uids.val ↔ ∃ id, (id, u) ∈ ks ∧ bound kd id sid = some true) ∧
          ∀ live : Std.I64 → Prop,
            (∀ id u, (id, u) ∈ ks → bound kd id sid = some true → live id) →
            ∀ u ∈ uids.val, ∃ id, (id, u) ∈ ks ∧ live id ∧ storedBound kd id sid
      | .Err e => candidates kd user = none ∧ walks e ∧ root e = ErrRoot.other ⦄

/-- info: 'keystore2.maintenance.Maintenance.get_app_uids_affected_by_sid.closure.Insts.CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecAppUidError.call_once_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 alloc.sync.Arc,
 core.cell.RefCell,
 core.cell.RefMut,
 database.KeystoreDB.get_app_uids_affected_by_sid,
 database.KeystoreDB.new,
 std.path.Path,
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

end CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecAppUidError
end keystore2.maintenance.Maintenance.get_app_uids_affected_by_sid.closure.Insts

namespace keystore2.maintenance.Maintenance
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.SpecStyle
open get_app_uids_affected_by_sid.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecAppUidError → uidsClosure

recall get_app_uids_affected_by_sid_spec (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (user : utils.AndroidUserId) (sid : utils.SecureUserId)
    (hperm : utils.check_get_app_uids_affected_by_sid_permissions ⦃ StringCtxKeeps root ⦄)
    (hdb : utils.check_get_app_uids_affected_by_sid_permissions = ok (.Ok ()) →
      globals.DB ⦃ fun _ => True ⦄)
    (hwith : ∀ lk, utils.check_get_app_uids_affected_by_sid_permissions = ok (.Ok ()) →
      globals.DB = ok lk →
      std.thread.local.LocalKey.with uidsClosure lk (user, sid) ⦃ StringCtxKeeps root ⦄) :
    get_app_uids_affected_by_sid user sid ⦃ (result :
        core.result.Result (alloc.vec.Vec utils.AppUid) anyhow.Error) =>
      match result with
      | .Ok uids => ∃ lk,
          utils.check_get_app_uids_affected_by_sid_permissions = ok (.Ok ()) ∧
          globals.DB = ok lk ∧
          std.thread.local.LocalKey.with uidsClosure lk (user, sid) = ok (.Ok uids)
      | .Err e =>
          (∃ x, utils.check_get_app_uids_affected_by_sid_permissions = ok (.Err x) ∧
            WithStringContext Unit x e ∧ root e = root x) ∨
          (∃ lk x, utils.check_get_app_uids_affected_by_sid_permissions = ok (.Ok ()) ∧
            globals.DB = ok lk ∧
            std.thread.local.LocalKey.with uidsClosure lk (user, sid) = ok (.Err x) ∧
            WithStringContext (alloc.vec.Vec utils.AppUid) x e ∧ root e = root x) ⦄

/-- info: 'keystore2.maintenance.Maintenance.get_app_uids_affected_by_sid_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 globals.DB,
 rusqlite.Connection,
 utils.check_android_permission,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.cell.RefCell,
 core.cell.RefMut,
 database.KeystoreDB.get_app_uids_affected_by_sid,
 core.cell.RefCell.borrow_mut,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 std.hash.random.RandomState,
 std.thread.local.LocalKey,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 std.thread.local.LocalKey.with,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode.CANNOT_ATTEST_IDS] -/
#guard_msgs (whitespace := lax) in
#print axioms get_app_uids_affected_by_sid_spec

end keystore2.maintenance.Maintenance

namespace Keystore2Verify.Maintenance

section GetAppUidsAffectedBySid
open Aeneas Aeneas.Std Result keystore2
open std.thread.local.LocalKey renaming «with» → localLocalKeywith
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open maintenance.Maintenance renaming get_app_uids_affected_by_sid → getAppUids
open maintenance.Maintenance.get_app_uids_affected_by_sid.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecAppUidError → uidsClosure
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut

example : get_app_uids_affected_by_sid_ok_intent =
    (∀ (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (_hwith : DbWithSpec cell)
    (user : utils.AndroidUserId) (sid : utils.SecureUserId)
    (_hperm : utils.check_get_app_uids_affected_by_sid_permissions = ok (.Ok ()))
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (_hdb : globals.DB = ok lk) (_hcell : cell lk = some c)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (_hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (_hd : refMutDerefMut rm = ok (kd, f1, f2))
    (history : SidCallInterval)
    (_hread : sidCallHistory .service c kd user sid = history)
    (uids : alloc.vec.Vec utils.AppUid) (_hsuccess : getAppUids user sid = ok (.Ok uids)),
    uids.val.Nodup ∧ AffectedApp .service history user sid uids.val) := rfl

/-- info: 'Keystore2Verify.Maintenance.get_app_uids_affected_by_sid_ok_intent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 globals.DB,
 rusqlite.Connection,
 utils.check_android_permission,
 utils.count_key_entries,
 utils.list_key_entries,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefMut,
 database.KeystoreDB.check_and_update_key_usage_count,
 database.KeystoreDB.get_app_uids_affected_by_sid,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.cell.RefCell.borrow,
 core.cell.RefCell.borrow_mut,
 core.fmt.Arguments.from_str_nonconst,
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
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode.CANNOT_ATTEST_IDS] -/
#guard_msgs (whitespace := lax) in
#print axioms get_app_uids_affected_by_sid_ok_intent

recall get_app_uids_affected_by_sid_tls_panics (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : AnyWalkedCtxSpec walks root Unit)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (user : utils.AndroidUserId) (sid : utils.SecureUserId)
    (hperm : utils.check_get_app_uids_affected_by_sid_permissions = ok (.Ok ()))
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (hdb : globals.DB = ok lk) (hcell : cell lk = none) :
    getAppUids user sid = fail Error.panic

/-- info: 'Keystore2Verify.Maintenance.get_app_uids_affected_by_sid_tls_panics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 globals.DB,
 rusqlite.Connection,
 utils.check_android_permission,
 utils.count_key_entries,
 utils.list_key_entries,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefMut,
 database.KeystoreDB.check_and_update_key_usage_count,
 database.KeystoreDB.get_app_uids_affected_by_sid,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.cell.RefCell.borrow,
 core.cell.RefCell.borrow_mut,
 core.fmt.Arguments.from_str_nonconst,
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
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode.CANNOT_ATTEST_IDS] -/
#guard_msgs (whitespace := lax) in
#print axioms get_app_uids_affected_by_sid_tls_panics

recall get_app_uids_affected_by_sid_closure_fails (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : AnyWalkedCtxSpec walks root Unit)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (user : utils.AndroidUserId) (sid : utils.SecureUserId)
    (hperm : utils.check_get_app_uids_affected_by_sid_permissions = ok (.Ok ()))
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (hdb : globals.DB = ok lk) (hcell : cell lk = some c) (er : Error)
    (hcl : uidsClosure.call_once (user, sid) c = fail er) :
    getAppUids user sid = fail er

/-- info: 'Keystore2Verify.Maintenance.get_app_uids_affected_by_sid_closure_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 globals.DB,
 rusqlite.Connection,
 utils.check_android_permission,
 utils.count_key_entries,
 utils.list_key_entries,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefMut,
 database.KeystoreDB.check_and_update_key_usage_count,
 database.KeystoreDB.get_app_uids_affected_by_sid,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.cell.RefCell.borrow,
 core.cell.RefCell.borrow_mut,
 core.fmt.Arguments.from_str_nonconst,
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
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode.CANNOT_ATTEST_IDS] -/
#guard_msgs (whitespace := lax) in
#print axioms get_app_uids_affected_by_sid_closure_fails

example : get_app_uids_closure_ok_intent =
    (∀ (user : utils.AndroidUserId) (sid : utils.SecureUserId)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (_hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (_hd : refMutDerefMut rm = ok (kd, f1, f2))
    (history : SidCallInterval)
    (_hread : sidCallHistory .closure c kd user sid = history)
    (uids : alloc.vec.Vec utils.AppUid)
    (_hsuccess : uidsClosure.call_once (user, sid) c = ok (.Ok uids)),
    uids.val.Nodup ∧ AffectedApp .closure history user sid uids.val) := rfl

/-- info: 'Keystore2Verify.Maintenance.get_app_uids_closure_ok_intent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 rusqlite.Connection,
 alloc.sync.Arc,
 core.cell.RefCell,
 core.cell.RefMut,
 database.KeystoreDB.get_app_uids_affected_by_sid,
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
#print axioms get_app_uids_closure_ok_intent

end GetAppUidsAffectedBySid

end Keystore2Verify.Maintenance
