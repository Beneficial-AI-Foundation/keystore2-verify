/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Enforcements.AuthRequestOpAuth
import Keystore2Verify.Proofs.Enforcements.AuthRequestTimestamp
import Keystore2Verify.Proofs.Enforcements.AuthRequestGetAuthTokens
import Keystore2Verify.Proofs.Enforcements.TokenReceiverMapDefault
import Keystore2Verify.Proofs.Enforcements.TokenReceiverIsObsolete
import Keystore2Verify.Proofs.Enforcements.TimestampTokenRequest
import Keystore2Verify.Proofs.Enforcements.AuthInfoBeforeUpdate
import Keystore2Verify.Proofs.Enforcements.AuthInfoAfterFinish
import Keystore2Verify.Proofs.Enforcements.AuthInfoGetAuthTokens
import Keystore2Verify.Proofs.Enforcements.EnforcementsDefault
import Keystore2Verify.Proofs.Enforcements.InstallConfirmationTokenReceiver
import Keystore2Verify.Proofs.Enforcements.FindAuthToken
import Keystore2Verify.Proofs.Enforcements.IsGivenTimePassed
import Keystore2Verify.Proofs.Enforcements.SetDeviceLocked
import Keystore2Verify.Proofs.Enforcements.RegisterOpAuthReceiver
import Keystore2Verify.Proofs.Enforcements.SuperEncryptionRequired
import Keystore2Verify.Proofs.Enforcements.EnforcementsGetAuthTokens
import Keystore2Verify.Proofs.Enforcements.GetLastAuthTime
import Keystore2Verify.Specs.OpenIntent.Enforcements

/-!
# Exported statements for `Enforcements`

The statements of `Proofs/Enforcements/`, restated with `recall`.
-/

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2

section TimestampTokenRequest
open std.sync.mpsc
open Keystore2Verify.Externals

recall timestamp_token_request_sent (sendObs : TimestampSendObs)
    (hsendSpec : TimestampSendSpec sendObs)
    (challenge : utils.Challenge)
    (sender : Sender (TsResult))
    (r : TsResult)
    (hget : enforcements.get_timestamp_token challenge = ok r)
    (hopen : sendObs.receiverOpen sender r = true) :
    enforcements.timestamp_token_request challenge sender = ok () →
      sendObs.attempts sender r = [.queued r]

/-- info: 'Keystore2Verify.Enforcements.timestamp_token_request_sent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode,
 enforcements.get_timestamp_token,
 log.Metadata,
 log.Record,
 log.max_level,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 core.panic.location.Location,
 Sender,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 Sender.send,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log,
 SendError.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms timestamp_token_request_sent

recall timestamp_token_request_hung_up (sendObs : TimestampSendObs)
    (hsendSpec : TimestampSendSpec sendObs)
    (logged : Str → log.Level → Bool) (hdispatch : ExternalsMore.LogDispatchSpec logged)
    (challenge : utils.Challenge)
    (sender : Sender (TsResult))
    (r : TsResult)
    (hget : enforcements.get_timestamp_token challenge = ok r)
    (hclosed : sendObs.receiverOpen sender r = false) :
    enforcements.timestamp_token_request challenge sender = ok () →
      sendObs.attempts sender r = [.discarded r] ∧
      (ExternalsMore.LogLevelEnabled log.Level.Info →
        logged (toStr "keystore2::enforcements") log.Level.Info = true)

/-- info: 'Keystore2Verify.Enforcements.timestamp_token_request_hung_up' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode,
 enforcements.get_timestamp_token,
 log.Metadata,
 log.Record,
 log.max_level,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 core.panic.location.Location,
 Sender,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 Sender.send,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log,
 SendError.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms timestamp_token_request_hung_up

recall timestamp_token_request_clock_panics (challenge : utils.Challenge)
    (sender : Sender (TsResult))
    (hget : enforcements.get_timestamp_token challenge = fail Error.panic) :
    enforcements.timestamp_token_request challenge sender = fail Error.panic

/-- info: 'Keystore2Verify.Enforcements.timestamp_token_request_clock_panics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode,
 enforcements.get_timestamp_token,
 log.Metadata,
 log.Record,
 log.max_level,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 core.panic.location.Location,
 Sender,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 Sender.send,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log,
 SendError.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms timestamp_token_request_clock_panics

end TimestampTokenRequest

end Keystore2Verify.Enforcements

namespace keystore2.enforcements
open Aeneas Aeneas.Std Result
open std.sync.mpsc
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Enforcements

recall timestamp_token_request_spec (sendObs : TimestampSendObs)
    (hsendSpec : TimestampSendSpec sendObs)
    (challenge : utils.Challenge)
    (sender : Sender TsResult)
    (r : TsResult)
    (hget : get_timestamp_token challenge = ok r)
    (hsend : Sender.send sender r ⦃ fun _ => True ⦄)
    (hlogRet : sendObs.receiverOpen sender r = false →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::enforcements") log.Level.Info) :
    timestamp_token_request challenge sender ⦃ (result : Unit) =>
      result = () ∧
      (sendObs.receiverOpen sender r = true → sendObs.attempts sender r = [.queued r]) ∧
      (sendObs.receiverOpen sender r = false →
        sendObs.attempts sender r = [.discarded r] ∧
        (ExternalsMore.LogLevelEnabled log.Level.Info →
          ∀ logged : Str → log.Level → Bool, ExternalsMore.LogDispatchSpec logged →
            logged (toStr "keystore2::enforcements") log.Level.Info = true)) ⦄

/-- info: 'keystore2.enforcements.timestamp_token_request_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode,
 get_timestamp_token,
 log.Metadata,
 log.Record,
 log.max_level,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 core.panic.location.Location,
 Sender,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 Sender.send,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log,
 SendError.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms timestamp_token_request_spec

end keystore2.enforcements

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2

section AuthInfoBeforeUpdate
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open enforcements.DeferredAuthState

recall auth_info_before_update (self : enforcements.AuthInfo) :
    enforcements.AuthInfo.before_update self = enforcements.AuthInfo.get_auth_tokens self

/-- info: 'Keystore2Verify.Enforcements.auth_info_before_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 alloc.fmt.format,
 alloc.sync.Arc,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.fmt.Arguments.from_str_nonconst,
 std.sync.mpsc.Receiver,
 std.sync.poison.PoisonError,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 std.sync.mpsc.Receiver.recv,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.mutex.MutexGuard,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.result.Result.Insts.AnyhowContext.context,
 std.sync.poison.mutex.Mutex.lock,
 std.sync.mpsc.RecvError.Insts.CoreFmtDebug.fmt,
 std.sync.mpsc.RecvError.Insts.CoreFmtDisplay.fmt,
 std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt,
 std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDeref.deref,
 std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode.KEY_USER_NOT_AUTHENTICATED,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthToken.HardwareAuthToken.Insts.CoreCloneClone.clone,
 android_hardware_security_secureclock.aidl.android.hardware.security.secureclock.TimeStampToken.TimeStampToken.Insts.CoreCloneClone.clone] -/
#guard_msgs (whitespace := lax) in
#print axioms auth_info_before_update

end AuthInfoBeforeUpdate

section AuthInfoAfterFinish
open std.thread.local
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open enforcements.AuthInfo.after_finish.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared1RefCellKeystoreDBResultTupleError → afterFinishOnce
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut
open android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode

recall auth_info_after_finish_closure_fails
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (self : enforcements.AuthInfo) (key_id : Std.I64)
    (lk : LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB) (er : Error)
    (h : self.key_usage_limited = some key_id) (hdb : globals.DB = ok lk)
    (hcell : cell lk = some c)
    (hcl : afterFinishOnce.call_once key_id c = fail er) :
    enforcements.AuthInfo.after_finish self = fail er

/-- info: 'Keystore2Verify.Enforcements.auth_info_after_finish_closure_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 globals.DB,
 rusqlite.Connection,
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
 std.sync.mpsc.Receiver,
 LocalKey,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 LocalKey.with,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms auth_info_after_finish_closure_fails

recall auth_info_after_finish_tls_panics
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (self : enforcements.AuthInfo) (key_id : Std.I64)
    (lk : LocalKey (core.cell.RefCell database.KeystoreDB))
    (h : self.key_usage_limited = some key_id) (hdb : globals.DB = ok lk)
    (hcell : cell lk = none) :
    enforcements.AuthInfo.after_finish self = fail Error.panic

/-- info: 'Keystore2Verify.Enforcements.auth_info_after_finish_tls_panics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 globals.DB,
 rusqlite.Connection,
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
 std.sync.mpsc.Receiver,
 LocalKey,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 LocalKey.with,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms auth_info_after_finish_tls_panics

recall after_finish_closure_borrow_panics (key_id : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = fail Error.panic) :
    afterFinishOnce.call_once key_id c = fail Error.panic

/-- info: 'Keystore2Verify.Enforcements.after_finish_closure_borrow_panics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 rusqlite.Connection,
 alloc.sync.Arc,
 core.cell.RefCell,
 core.cell.RefMut,
 database.KeystoreDB.check_and_update_key_usage_count,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 std.hash.random.RandomState,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context] -/
#guard_msgs (whitespace := lax) in
#print axioms after_finish_closure_borrow_panics

example : usage_count_commit_accounted_intent =
    (∀ (run : UsageCountObservation database.KeystoreDB)
    (_hobs : run = usageCountObservation)
    (stock tables : rusqlite.Connection → Prop) (db db' : database.KeystoreDB) (key : Std.I64)
    (r : core.result.Result Unit anyhow.Error) (input : UsageCountCommit)
    (_domain : UsageStore stock tables db)
    (_observed : run.first db key = .committed input)
    (_ret : database.KeystoreDB.check_and_update_key_usage_count db key = ok (r, db')),
    r = .Ok () ∧ UsageCommitAccounted input db.gc.isSome (run.effects db' key)) := rfl

/-- info: 'Keystore2Verify.Enforcements.usage_count_commit_accounted_intent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 alloc.sync.Arc,
 database.KeystoreDB.check_and_update_key_usage_count,
 database.KeystoreDB.new,
 std.path.Path,
 core.sync.atomic.Atomic,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock] -/
#guard_msgs (whitespace := lax) in
#print axioms usage_count_commit_accounted_intent

example : after_finish_closure_used_intent =
    (∀ (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot) (_hctx : AnyWalkedStrCtxSpec walks root Unit)
    (run : UsageCountObservation database.KeystoreDB)
    (_hobs : run = usageCountObservation)
    (stock tables : rusqlite.Connection → Prop)
    (key_id : Std.I64) (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (_hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (_hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result Unit anyhow.Error) (kd' : database.KeystoreDB)
    (_hcall : database.KeystoreDB.check_and_update_key_usage_count kd key_id = ok (r, kd'))
    (input : UsageCountCommit) (_standard : UsageStore stock tables kd)
    (_hrun : run.first kd key_id = .committed input),
    afterFinishOnce.call_once key_id c ⦃ (result : core.result.Result Unit anyhow.Error) =>
      result = .Ok () ∧
      UsageCommitAccounted input kd.gc.isSome (run.effects kd' key_id) ⦄) := rfl

/-- info: 'Keystore2Verify.Enforcements.after_finish_closure_used_intent' depends on axioms: [propext,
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
 database.KeystoreDB.check_and_update_key_usage_count,
 database.KeystoreDB.new,
 std.path.Path,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 std.hash.random.RandomState,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context] -/
#guard_msgs (whitespace := lax) in
#print axioms after_finish_closure_used_intent

recall after_finish_closure_update_fails (key_id : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2)) (er : Error)
    (hcall : database.KeystoreDB.check_and_update_key_usage_count kd key_id = fail er) :
    afterFinishOnce.call_once key_id c = fail er

/-- info: 'Keystore2Verify.Enforcements.after_finish_closure_update_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 rusqlite.Connection,
 alloc.sync.Arc,
 core.cell.RefCell,
 core.cell.RefMut,
 database.KeystoreDB.check_and_update_key_usage_count,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 std.hash.random.RandomState,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context] -/
#guard_msgs (whitespace := lax) in
#print axioms after_finish_closure_update_fails

end AuthInfoAfterFinish

section FindAuthToken
open core.ops.function
open std.thread.local
open Keystore2Verify.ExternalsMore Keystore2Verify.DatabaseKeystoreDb
open enforcements.Enforcements.find_auth_token.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RefCellKeystoreDBOptionAuthTokenEntry → findOnce
open core.cell.Ref.Insts.CoreOpsDerefDeref renaming deref → refDeref
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open enforcements.Enforcements.get_auth_tokens.closure.Insts renaming
  CoreOpsFunctionFnTupleShared3AuthTokenEntryBool → byChallenge
open enforcements.Enforcements.get_auth_tokens.closure_1.Insts renaming
  CoreOpsFunctionFnTupleShared4AuthTokenEntryBool → byAge
open enforcements.Enforcements.get_last_auth_time.closure.Insts renaming
  CoreOpsFunctionFnTupleShared2AuthTokenEntryBool → lastAuthPredicate

recall find_auth_token_with {F : Type}
    (hfn : Fn F database.AuthTokenEntry Bool) (hp : AuthTokenPredicate hfn) (p : F)
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (hdb : globals.DB = ok lk) (hcell : cell lk = some c) :
    enforcements.Enforcements.find_auth_token hfn p = (findOnce hfn).call_once p c

/-- info: 'Keystore2Verify.Enforcements.find_auth_token_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 globals.DB,
 rusqlite.Connection,
 utils.count_key_entries,
 utils.list_key_entries,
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
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 LocalKey,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 LocalKey.with,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms find_auth_token_with

recall find_auth_token_tls_panics {F : Type}
    (hfn : Fn F database.AuthTokenEntry Bool) (hp : AuthTokenPredicate hfn) (p : F)
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : LocalKey (core.cell.RefCell database.KeystoreDB))
    (hdb : globals.DB = ok lk) (hcell : cell lk = none) :
    enforcements.Enforcements.find_auth_token hfn p = fail Error.panic

/-- info: 'Keystore2Verify.Enforcements.find_auth_token_tls_panics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 globals.DB,
 rusqlite.Connection,
 utils.count_key_entries,
 utils.list_key_entries,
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
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 LocalKey,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 LocalKey.with,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms find_auth_token_tls_panics

recall find_auth_token_closure_search {F : Type}
    (hfn : Fn F database.AuthTokenEntry Bool) (hp : AuthTokenPredicate hfn) (p : F)
    (c : core.cell.RefCell database.KeystoreDB) (r : core.cell.Ref database.KeystoreDB)
    (kd : database.KeystoreDB) (pd : database.perboot.PerbootDB)
    (tokens : database.perboot.PerbootDB → List database.AuthTokenEntry)
    (hb : core.cell.RefCell.borrow c = ok r) (hd : refDeref r = ok kd)
    (hpd : arcDeref alloc.alloc.Global kd.perboot = ok pd)
    (hfind : FindAuthTokenEntryContract tokens)
    (htot : ∀ x ∈ tokens pd, ∃ b, hfn.call p x = ok b) :
    ∃ o, (findOnce hfn).call_once p c = ok o ∧
      (o = none ↔ ∀ x ∈ tokens pd, hfn.call p x = ok false) ∧
      ∀ x, o = some x → x ∈ tokens pd ∧ hfn.call p x = ok true ∧
        ∀ y ∈ tokens pd, hfn.call p y = ok true →
          y.time_received.val ≤ x.time_received.val

/-- info: 'Keystore2Verify.Enforcements.find_auth_token_closure_search' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 async_task.AsyncTaskState,
 rusqlite.Connection,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefCell.borrow,
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms find_auth_token_closure_search

recall find_auth_token_closure_borrow_panics {F : Type}
    (hfn : Fn F database.AuthTokenEntry Bool) (p : F)
    (c : core.cell.RefCell database.KeystoreDB)
    (hb : core.cell.RefCell.borrow c = fail Error.panic) :
    (findOnce hfn).call_once p c = fail Error.panic

/-- info: 'Keystore2Verify.Enforcements.find_auth_token_closure_borrow_panics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 async_task.AsyncTaskState,
 rusqlite.Connection,
 alloc.sync.Arc,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefCell.borrow,
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms find_auth_token_closure_borrow_panics

recall get_auth_tokens_by_challenge_predicate (ch : utils.Challenge)
    (v : alloc.vec.Vec utils.SecureUserId) (t : AuthType) (x : database.AuthTokenEntry) :
    byChallenge.call (ch, v, t) x =
      if ch = x.auth_token.challenge then
        database.AuthTokenEntry.satisfies x (alloc.vec.Vec.deref v) t
      else ok false

/-- info: 'Keystore2Verify.Enforcements.get_auth_tokens_by_challenge_predicate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms get_auth_tokens_by_challenge_predicate

recall get_auth_tokens_by_age_predicate (now : database.BootTime) (max_age : Std.I64)
    (v : alloc.vec.Vec utils.SecureUserId) (t : AuthType) (x : database.AuthTokenEntry) :
    byAge.call (now, max_age, v, t) x =
      match I64.checked_sub now x.time_received with
      | some age =>
        if age < max_age then database.AuthTokenEntry.satisfies x (alloc.vec.Vec.deref v) t
        else ok false
      | none => ok false

/-- info: 'Keystore2Verify.Enforcements.get_auth_tokens_by_age_predicate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms get_auth_tokens_by_age_predicate

recall get_last_auth_time_predicate (sid : utils.SecureUserId) (t : AuthType)
    (x : database.AuthTokenEntry) :
    lastAuthPredicate.call (sid, t) x =
      database.AuthTokenEntry.satisfies x (Array.to_slice (Array.make 1#usize [sid])) t

/-- info: 'Keystore2Verify.Enforcements.get_last_auth_time_predicate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms get_last_auth_time_predicate

end FindAuthToken

section IsGivenTimePassed
open std.time
open core.time

recall is_given_time_passed_inclusive (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos) (hms : Database.DurationAsMillisSpec dnanos)
    (given_time : Std.I64) (st : SystemTime) (hnow : SystemTime.now = ok st) (h0 : 0 ≤ nanos st)
    (hfit : nanos st / 1000000 ≤ Std.I64.max) :
    enforcements.Enforcements.is_given_time_passed given_time true ⦃ (result : Bool) =>
      result = decide (nanos st / 1000000 ≥ given_time.val % 2 ^ 64) ⦄

/-- info: 'Keystore2Verify.Enforcements.is_given_time_passed_inclusive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Duration,
 SystemTime,
 SystemTimeError,
 Duration.as_millis,
 SystemTime.UNIX_EPOCH,
 SystemTime.duration_since,
 SystemTime.now] -/
#guard_msgs (whitespace := lax) in
#print axioms is_given_time_passed_inclusive

recall is_given_time_passed_exclusive (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos) (hms : Database.DurationAsMillisSpec dnanos)
    (given_time : Std.I64) (st : SystemTime) (hnow : SystemTime.now = ok st) (h0 : 0 ≤ nanos st)
    (hfit : nanos st / 1000000 ≤ Std.I64.max) :
    enforcements.Enforcements.is_given_time_passed given_time false ⦃ (result : Bool) =>
      result = decide (nanos st / 1000000 > given_time.val % 2 ^ 64) ⦄

/-- info: 'Keystore2Verify.Enforcements.is_given_time_passed_exclusive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Duration,
 SystemTime,
 SystemTimeError,
 Duration.as_millis,
 SystemTime.UNIX_EPOCH,
 SystemTime.duration_since,
 SystemTime.now] -/
#guard_msgs (whitespace := lax) in
#print axioms is_given_time_passed_exclusive

end IsGivenTimePassed

section EnforcementsGetAuthTokens
open Keystore2Verify.Externals
open enforcements.Enforcements.get_auth_tokens
open closure.Insts renaming CoreOpsFunctionFnTupleShared3AuthTokenEntryBool → byChallenge
open closure_1.Insts renaming CoreOpsFunctionFnTupleShared4AuthTokenEntryBool → byAge
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open HardwareAuthenticatorType.HardwareAuthenticatorType renaming ANY → authTypeAny
open android_security_authorization.aidl.android.security.authorization.ResponseCode.ResponseCode
  renaming NO_AUTH_TOKEN_FOUND → noAuthTokenFound

recall enforcements_get_auth_tokens_by_challenge_clock_panics
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (e : database.AuthTokenEntry)
    (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok (some e))
    (hts : enforcements.get_timestamp_token challenge = fail Error.panic) :
    enforcements.Enforcements.get_auth_tokens self challenge sid max_age = fail Error.panic

/-- info: 'Keystore2Verify.Enforcements.enforcements_get_auth_tokens_by_challenge_clock_panics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 enforcements.get_timestamp_token,
 globals.DB,
 rusqlite.Connection,
 utils.get_current_time_in_milliseconds,
 alloc.fmt.format,
 alloc.sync.Arc,
 alloc.sync.Weak,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefCell.borrow,
 core.fmt.Arguments.from_str_nonconst,
 core.fmt.Formatter.debug_tuple_field2_finish,
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 std.sync.mpsc.Receiver,
 std.thread.local.LocalKey,
 binder.ExceptionCode.Insts.CoreFmtDebug.fmt,
 core.sync.atomic.private.Align1,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 std.thread.local.LocalKey.with,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any,
 android_security_authorization.aidl.android.security.authorization.ResponseCode.ResponseCode.NO_AUTH_TOKEN_FOUND,
 HardwareAuthenticatorType.HardwareAuthenticatorType.ANY,
 android_security_authorization.aidl.android.security.authorization.ResponseCode.ResponseCode.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms enforcements_get_auth_tokens_by_challenge_clock_panics

recall enforcements_get_auth_tokens_by_age_clock_panics
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (now : database.BootTime) (e : database.AuthTokenEntry)
    (hmax : max_age ≠ 0#i64) (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok none)
    (hnow : database.BootTime.now = ok now)
    (hfind1 : enforcements.Enforcements.find_auth_token byAge (now, max_age, sidVec sid, any)
      = ok (some e))
    (hts : enforcements.get_timestamp_token challenge = fail Error.panic) :
    enforcements.Enforcements.get_auth_tokens self challenge sid max_age = fail Error.panic

/-- info: 'Keystore2Verify.Enforcements.enforcements_get_auth_tokens_by_age_clock_panics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 enforcements.get_timestamp_token,
 globals.DB,
 rusqlite.Connection,
 utils.get_current_time_in_milliseconds,
 alloc.fmt.format,
 alloc.sync.Arc,
 alloc.sync.Weak,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefCell.borrow,
 core.fmt.Arguments.from_str_nonconst,
 core.fmt.Formatter.debug_tuple_field2_finish,
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 std.sync.mpsc.Receiver,
 std.thread.local.LocalKey,
 binder.ExceptionCode.Insts.CoreFmtDebug.fmt,
 core.sync.atomic.private.Align1,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 std.thread.local.LocalKey.with,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any,
 android_security_authorization.aidl.android.security.authorization.ResponseCode.ResponseCode.NO_AUTH_TOKEN_FOUND,
 HardwareAuthenticatorType.HardwareAuthenticatorType.ANY,
 android_security_authorization.aidl.android.security.authorization.ResponseCode.ResponseCode.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms enforcements_get_auth_tokens_by_age_clock_panics

recall enforcements_get_auth_tokens_search_fails
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType) (er : Error)
    (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = fail er) :
    enforcements.Enforcements.get_auth_tokens self challenge sid max_age = fail er

/-- info: 'Keystore2Verify.Enforcements.enforcements_get_auth_tokens_search_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 enforcements.get_timestamp_token,
 globals.DB,
 rusqlite.Connection,
 utils.get_current_time_in_milliseconds,
 alloc.fmt.format,
 alloc.sync.Arc,
 alloc.sync.Weak,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefCell.borrow,
 core.fmt.Arguments.from_str_nonconst,
 core.fmt.Formatter.debug_tuple_field2_finish,
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 std.sync.mpsc.Receiver,
 std.thread.local.LocalKey,
 binder.ExceptionCode.Insts.CoreFmtDebug.fmt,
 core.sync.atomic.private.Align1,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 std.thread.local.LocalKey.with,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any,
 android_security_authorization.aidl.android.security.authorization.ResponseCode.ResponseCode.NO_AUTH_TOKEN_FOUND,
 HardwareAuthenticatorType.HardwareAuthenticatorType.ANY,
 android_security_authorization.aidl.android.security.authorization.ResponseCode.ResponseCode.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms enforcements_get_auth_tokens_search_fails

end EnforcementsGetAuthTokens

section GetLastAuthTime
open enforcements.Enforcements.get_last_auth_time.closure.Insts renaming
  CoreOpsFunctionFnTupleShared2AuthTokenEntryBool → lastAuthPredicate

recall get_last_auth_time_search_fails (self : enforcements.Enforcements)
    (sid : utils.SecureUserId) (auth_type : AuthType) (er : Error)
    (hfind : enforcements.Enforcements.find_auth_token lastAuthPredicate (sid, auth_type)
      = fail er) :
    enforcements.Enforcements.get_last_auth_time self sid auth_type = fail er

/-- info: 'Keystore2Verify.Enforcements.get_last_auth_time_search_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 globals.DB,
 rusqlite.Connection,
 alloc.sync.Arc,
 alloc.sync.Weak,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefCell.borrow,
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 std.sync.mpsc.Receiver,
 std.thread.local.LocalKey,
 core.sync.atomic.private.Align1,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 std.thread.local.LocalKey.with,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms get_last_auth_time_search_fails

recall get_last_auth_time_of_find (self : enforcements.Enforcements) (sid : utils.SecureUserId)
    (auth_type : AuthType) (o : Option database.AuthTokenEntry)
    (hfind : enforcements.Enforcements.find_auth_token lastAuthPredicate (sid, auth_type) = ok o) :
    enforcements.Enforcements.get_last_auth_time self sid auth_type
      ⦃ (result : Option database.BootTime) =>
        result = o.map (fun e => e.time_received) ⦄

/-- info: 'Keystore2Verify.Enforcements.get_last_auth_time_of_find' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 globals.DB,
 rusqlite.Connection,
 alloc.sync.Arc,
 alloc.sync.Weak,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefCell.borrow,
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 std.sync.mpsc.Receiver,
 std.thread.local.LocalKey,
 core.sync.atomic.private.Align1,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 std.thread.local.LocalKey.with,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms get_last_auth_time_of_find

end GetLastAuthTime

end Keystore2Verify.Enforcements

namespace keystore2.enforcements.AuthRequest
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open alloc.sync
open std.sync.poison.mutex

recall op_auth_spec
    (slot : Mutex (Option AuthToken) → Option AuthToken)
    (hslot : ExternalsMore.MutexNewSpec (Option AuthToken) slot)
    (target : alloc.sync.Arc AuthRequest → AuthRequest)
    (harc : ExternalsMore.ArcNewSpec AuthRequest target) :
    op_auth ⦃ (result : alloc.sync.Arc AuthRequest) =>
      (target result).state = AuthRequestState.OpAuth ∧
      slot (target result).hat = none ⦄

/-- info: 'keystore2.enforcements.AuthRequest.op_auth_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode,
 Arc,
 Arc.new,
 std.sync.mpsc.Receiver,
 std.sync.poison.PoisonError,
 Mutex,
 MutexGuard,
 Mutex.lock,
 Mutex.new] -/
#guard_msgs (whitespace := lax) in
#print axioms op_auth_spec

end keystore2.enforcements.AuthRequest

namespace keystore2.enforcements.AuthRequest
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open alloc.sync
open std.sync.poison.mutex

recall timestamp_spec (hat : AuthToken) (receiver : TsReceiver)
    (slot : Mutex (Option AuthToken) → Option AuthToken)
    (hslot : ExternalsMore.MutexNewSpec (Option AuthToken) slot)
    (held : Mutex TsReceiver → TsReceiver) (hheld : ExternalsMore.MutexNewSpec TsReceiver held)
    (target : alloc.sync.Arc AuthRequest → AuthRequest)
    (harc : ExternalsMore.ArcNewSpec AuthRequest target) :
    timestamp hat receiver ⦃ (result : alloc.sync.Arc AuthRequest) =>
      ∃ m, (target result).state = AuthRequestState.TimeStamp m ∧
        held m = receiver ∧ slot (target result).hat = some hat ⦄

/-- info: 'keystore2.enforcements.AuthRequest.timestamp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode,
 Arc,
 Arc.new,
 std.sync.mpsc.Receiver,
 std.sync.poison.PoisonError,
 Mutex,
 MutexGuard,
 Mutex.lock,
 Mutex.new] -/
#guard_msgs (whitespace := lax) in
#print axioms timestamp_spec

end keystore2.enforcements.AuthRequest

namespace keystore2.enforcements.AuthRequest
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Enforcements
open std.sync.poison
open std.sync.mpsc
open std.sync.poison.mutex
open MutexGuard.Insts
open CoreOpsDerefDerefMut renaming deref_mut → guardDerefMut
open CoreOpsDerefDeref renaming deref → guardDeref
open android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode
  renaming KEY_USER_NOT_AUTHENTICATED → keyUserNotAuthenticated

recall get_auth_tokens_spec (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxAssumption root AuthToken)
    (self : AuthRequest) (g : MutexGuard (Option AuthToken)) (o : Option AuthToken)
    (f : Option AuthToken → MutexGuard (Option AuthToken))
    (ec : KmErrorCode)
    (hlock : Mutex.lock self.hat = ok (.Ok g)) (hmut : guardDerefMut g = ok (o, f))
    (hec : keyUserNotAuthenticated = ok ec)
    (hrecv : ∀ hat recv, o = some hat → self.state = AuthRequestState.TimeStamp recv →
      RecvStrCtxAssumption root ∧
      ∃ g1 r v, Mutex.lock recv = ok (.Ok g1) ∧ guardDeref g1 = ok r ∧
        Receiver.recv r = ok v ∧ (∀ x, v = .Ok x → KsStringCtxAssumption root TimeStamp)) :
    get_auth_tokens self
      ⦃ (result : core.result.Result (AuthToken × Option TimeStamp) anyhow.Error) =>
      (o = none → ∃ e, result = .Err e ∧ root e = ErrRoot.ks (error.Error.Km ec)) ∧
      (∀ hat, o = some hat → self.state = AuthRequestState.OpAuth →
        result = .Ok (hat, none)) ∧
      (∀ hat recv g1 r, o = some hat → self.state = AuthRequestState.TimeStamp recv →
        Mutex.lock recv = ok (.Ok g1) → guardDeref g1 = ok r →
        (∀ tst, Receiver.recv r = ok (.Ok (.Ok tst)) → result = .Ok (hat, some tst)) ∧
        (∀ e, Receiver.recv r = ok (.Ok (.Err e)) →
          ∃ e', result = .Err e' ∧ root e' = ErrRoot.ks e) ∧
        (∀ re, Receiver.recv r = ok (.Err re) →
          ∃ e', result = .Err e' ∧ root e' = ErrRoot.other)) ⦄

/-- info: 'keystore2.enforcements.AuthRequest.get_auth_tokens_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 alloc.fmt.format,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.fmt.Arguments.from_str_nonconst,
 Receiver,
 PoisonError,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 Receiver.recv,
 Mutex,
 MutexGuard,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 Mutex.lock,
 RecvError.Insts.CoreFmtDebug.fmt,
 RecvError.Insts.CoreFmtDisplay.fmt,
 PoisonError.Insts.CoreFmtDebug.fmt,
 CoreOpsDerefDeref.deref,
 CoreOpsDerefDerefMut.deref_mut,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode.KEY_USER_NOT_AUTHENTICATED] -/
#guard_msgs (whitespace := lax) in
#print axioms get_auth_tokens_spec

end keystore2.enforcements.AuthRequest

namespace keystore2.enforcements.TokenReceiverMap.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open std.collections.hash.map
open std.hash.random
open std.sync.poison.mutex

recall default_spec
    (ents : ChallengeMap → List (utils.Challenge × TokenReceiver))
    (hnew : Globals.HashMapNewEmptySpec utils.Challenge TokenReceiver ents)
    (hseed : ExternalsMore.HasherSeeded)
    (held : Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (hheld : ExternalsMore.MutexNewSpec (ChallengeMap × Std.U8) held) :
    «default» ⦃ (result : TokenReceiverMap) =>
      ∃ m, result = { map_and_cleanup_counter := m } ∧
        ents (held m).1 = [] ∧ (held m).2 = 26#u8 ∧
        ∃ g, Mutex.lock m = ok (.Ok g) ⦄

/-- info: 'keystore2.enforcements.TokenReceiverMap.Insts.CoreDefaultDefault.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode,
 alloc.sync.Weak,
 RandomState,
 std.sync.mpsc.Receiver,
 std.sync.poison.PoisonError,
 HashMap,
 Mutex,
 MutexGuard,
 HashMapKVRandomStateGlobal.new,
 Mutex.lock,
 Mutex.new,
 RandomState.Insts.CoreDefaultDefault.default] -/
#guard_msgs (whitespace := lax) in
#print axioms default_spec

end keystore2.enforcements.TokenReceiverMap.Insts.CoreDefaultDefault

namespace keystore2.enforcements.TokenReceiver
open Aeneas Aeneas.Std Result
open alloc.sync
open alloc.alloc.Global.Insts renaming CoreAllocAllocatorClone → globalAllocClone

recall is_obsolete_spec (self : TokenReceiver)
    (o : Option (alloc.sync.Arc AuthRequest))
    (hup : Weak.upgrade globalAllocClone self.req = ok o) :
    is_obsolete self ⦃ (result : Bool) =>
      result = o.isNone ⦄

/-- info: 'keystore2.enforcements.TokenReceiver.is_obsolete_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode,
 Arc,
 Weak,
 Weak.upgrade,
 std.sync.mpsc.Receiver,
 std.sync.poison.mutex.Mutex] -/
#guard_msgs (whitespace := lax) in
#print axioms is_obsolete_spec

end keystore2.enforcements.TokenReceiver

namespace keystore2.enforcements.AuthInfo
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open Keystore2Verify.Enforcements Keystore2Verify.SpecStyle
open std.thread.local
open after_finish.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared1RefCellKeystoreDBResultTupleError → afterFinishOnce

recall after_finish_spec (root : anyhow.Error → ErrRoot)
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (self : AuthInfo)
    (hlimited : ∀ key_id, self.key_usage_limited = some key_id →
      DbWithSpec cell ∧ CoreFmtArgumentsFromStrNonconstSpec ∧ AllocFmtFormatSpec ∧
      ∃ lk c r, globals.DB = ok lk ∧ cell lk = some c ∧
        afterFinishOnce.call_once key_id c = ok r ∧ StringCtxKeeps root r) :
    after_finish self ⦃ (result : core.result.Result Unit anyhow.Error) =>
      (self.key_usage_limited = none → result = .Ok ()) ∧
      (∀ key_id lk c, self.key_usage_limited = some key_id → globals.DB = ok lk →
        cell lk = some c →
        (afterFinishOnce.call_once key_id c = ok (.Ok ()) → result = .Ok ()) ∧
        (∀ e, afterFinishOnce.call_once key_id c = ok (.Err e) →
          ∃ e', result = .Err e' ∧ root e' = root e)) ⦄

/-- info: 'keystore2.enforcements.AuthInfo.after_finish_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 globals.DB,
 rusqlite.Connection,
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
 std.sync.mpsc.Receiver,
 LocalKey,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 LocalKey.with,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms after_finish_spec

end keystore2.enforcements.AuthInfo

namespace keystore2.enforcements.AuthInfo.after_finish.closure.Insts
namespace CoreOpsFunctionFnOnceTupleShared1RefCellKeystoreDBResultTupleError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open Keystore2Verify.Enforcements
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut
open android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode

recall call_once_spec (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot) (hctx : AnyWalkedStrCtxSpec walks root Unit)
    (hkeep : AnyStrCtxKeepsWalkSpec walks Unit)
    (run : UsageCountObservation database.KeystoreDB) (stock tables : rusqlite.Connection → Prop)
    (hcu : CheckAndUpdateKeyUsageCountContract run stock tables walks root)
    (key_id : Std.I64) (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result Unit anyhow.Error) (kd' : database.KeystoreDB)
    (hcall : database.KeystoreDB.check_and_update_key_usage_count kd key_id = ok (r, kd'))
    (hrun : (run.first kd key_id).branch = .noLimit ∨ (run.first kd key_id).branch = .exhausted ∨
      ∃ c', (run.first kd key_id).branch = .failed c') :
    call_once key_id c ⦃ (result : core.result.Result Unit anyhow.Error) =>
      (((run.first kd key_id).branch = .noLimit ∨ (run.first kd key_id).branch = .exhausted) →
        ∃ e, result = .Err e ∧ walks e ∧ root e = ErrRoot.ks (error.Error.Km INVALID_KEY_BLOB)) ∧
      (∀ c', (run.first kd key_id).branch = .failed c' →
        ∃ e, result = .Err e ∧ walks e ∧ root e = c') ⦄

/-- info: 'keystore2.enforcements.AuthInfo.after_finish.closure.Insts.CoreOpsFunctionFnOnceTupleShared1RefCellKeystoreDBResultTupleError.call_once_spec' depends on axioms: [propext,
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
 database.KeystoreDB.check_and_update_key_usage_count,
 database.KeystoreDB.new,
 std.path.Path,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 std.hash.random.RandomState,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context] -/
#guard_msgs (whitespace := lax) in
#print axioms call_once_spec

end CoreOpsFunctionFnOnceTupleShared1RefCellKeystoreDBResultTupleError
end keystore2.enforcements.AuthInfo.after_finish.closure.Insts

namespace keystore2.enforcements.AuthInfo
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Enforcements
open Keystore2Verify.SpecStyle
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open enforcements.DeferredAuthState

recall get_auth_tokens_spec (root : anyhow.Error → ErrRoot) (self : AuthInfo)
    (htoken : ∀ hat tst, self.state = Token hat tst →
      AuthTokenCloneSpec ∧ OptionTimeStampCloneSpec)
    (hwait : ∀ req, self.state = Waiting req →
      ∃ ar r, arcDeref alloc.alloc.Global req = ok ar ∧ AuthRequest.get_auth_tokens ar = ok r ∧
        StrCtxKeeps root r ∧ (∀ v, r = .Ok v → AuthTokenCloneSpec ∧ OptionTimeStampCloneSpec))
    (hopreq : ∀ sids ty, self.state = OpAuthRequired sids ty →
      CoreFmtArgumentsFromStrNonconstSpec ∧ AllocFmtFormatSpec ∧
        KsStringCtxAssumption root (Option AuthToken × Option TimeStamp) ∧
        KeyUserNotAuthenticatedSpec)
    (htsreq : ∀ hat, self.state = TimeStampRequired hat →
      CoreFmtArgumentsFromStrNonconstSpec ∧ AllocFmtFormatSpec ∧
        KsStringCtxAssumption root (Option AuthToken × Option TimeStamp) ∧
        KeyUserNotAuthenticatedSpec) :
    get_auth_tokens self
      ⦃ (result : core.result.Result (Option AuthToken × Option TimeStamp) anyhow.Error ×
          AuthInfo) =>
      (self.state = NoAuthRequired → result = (.Ok (none, none), self)) ∧
      (∀ hat tst, self.state = Token hat tst → result = (.Ok (some hat, tst), self)) ∧
      (∀ req ar, self.state = Waiting req → arcDeref alloc.alloc.Global req = ok ar →
        (∀ hat tst, AuthRequest.get_auth_tokens ar = ok (.Ok (hat, tst)) →
          result = (.Ok (some hat, tst), { self with state := Token hat tst })) ∧
        (∀ e, AuthRequest.get_auth_tokens ar = ok (.Err e) →
          ∃ e', result = (.Err e', self) ∧ root e' = root e)) ∧
      (∀ sids ty, self.state = OpAuthRequired sids ty →
        ∃ e, result = (.Err e, self) ∧ root e = ErrRoot.ks (error.Error.Km (-26)#i32)) ∧
      (∀ hat, self.state = TimeStampRequired hat →
        ∃ e, result = (.Err e, self) ∧ root e = ErrRoot.ks (error.Error.Km (-26)#i32)) ⦄

/-- info: 'keystore2.enforcements.AuthInfo.get_auth_tokens_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 alloc.fmt.format,
 alloc.sync.Arc,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.fmt.Arguments.from_str_nonconst,
 std.sync.mpsc.Receiver,
 std.sync.poison.PoisonError,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 std.sync.mpsc.Receiver.recv,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.mutex.MutexGuard,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.result.Result.Insts.AnyhowContext.context,
 std.sync.poison.mutex.Mutex.lock,
 std.sync.mpsc.RecvError.Insts.CoreFmtDebug.fmt,
 std.sync.mpsc.RecvError.Insts.CoreFmtDisplay.fmt,
 std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt,
 std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDeref.deref,
 std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode.KEY_USER_NOT_AUTHENTICATED,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthToken.HardwareAuthToken.Insts.CoreCloneClone.clone,
 android_hardware_security_secureclock.aidl.android.hardware.security.secureclock.TimeStampToken.TimeStampToken.Insts.CoreCloneClone.clone] -/
#guard_msgs (whitespace := lax) in
#print axioms get_auth_tokens_spec

recall before_update_spec (root : anyhow.Error → ErrRoot) (self : AuthInfo)
    (htoken : ∀ hat tst, self.state = Token hat tst →
      AuthTokenCloneSpec ∧ OptionTimeStampCloneSpec)
    (hwait : ∀ req, self.state = Waiting req →
      ∃ ar r, arcDeref alloc.alloc.Global req = ok ar ∧ AuthRequest.get_auth_tokens ar = ok r ∧
        StrCtxKeeps root r ∧ (∀ v, r = .Ok v → AuthTokenCloneSpec ∧ OptionTimeStampCloneSpec))
    (hopreq : ∀ sids ty, self.state = OpAuthRequired sids ty →
      CoreFmtArgumentsFromStrNonconstSpec ∧ AllocFmtFormatSpec ∧
        KsStringCtxAssumption root (Option AuthToken × Option TimeStamp) ∧
        KeyUserNotAuthenticatedSpec)
    (htsreq : ∀ hat, self.state = TimeStampRequired hat →
      CoreFmtArgumentsFromStrNonconstSpec ∧ AllocFmtFormatSpec ∧
        KsStringCtxAssumption root (Option AuthToken × Option TimeStamp) ∧
        KeyUserNotAuthenticatedSpec) :
    before_update self
      ⦃ (result : core.result.Result (Option AuthToken × Option TimeStamp) anyhow.Error ×
          AuthInfo) =>
      (self.state = NoAuthRequired → result = (.Ok (none, none), self)) ∧
      (∀ hat tst, self.state = Token hat tst → result = (.Ok (some hat, tst), self)) ∧
      (∀ req ar, self.state = Waiting req → arcDeref alloc.alloc.Global req = ok ar →
        (∀ hat tst, AuthRequest.get_auth_tokens ar = ok (.Ok (hat, tst)) →
          result = (.Ok (some hat, tst), { self with state := Token hat tst })) ∧
        (∀ e, AuthRequest.get_auth_tokens ar = ok (.Err e) →
          ∃ e', result = (.Err e', self) ∧ root e' = root e)) ∧
      (∀ sids ty, self.state = OpAuthRequired sids ty →
        ∃ e, result = (.Err e, self) ∧ root e = ErrRoot.ks (error.Error.Km (-26)#i32)) ∧
      (∀ hat, self.state = TimeStampRequired hat →
        ∃ e, result = (.Err e, self) ∧ root e = ErrRoot.ks (error.Error.Km (-26)#i32)) ⦄

/-- info: 'keystore2.enforcements.AuthInfo.before_update_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 alloc.fmt.format,
 alloc.sync.Arc,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.fmt.Arguments.from_str_nonconst,
 std.sync.mpsc.Receiver,
 std.sync.poison.PoisonError,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 std.sync.mpsc.Receiver.recv,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.mutex.MutexGuard,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.CoreCloneClone.clone,
 core.result.Result.Insts.AnyhowContext.context,
 std.sync.poison.mutex.Mutex.lock,
 std.sync.mpsc.RecvError.Insts.CoreFmtDebug.fmt,
 std.sync.mpsc.RecvError.Insts.CoreFmtDisplay.fmt,
 std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt,
 std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDeref.deref,
 std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode.KEY_USER_NOT_AUTHENTICATED,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthToken.HardwareAuthToken.Insts.CoreCloneClone.clone,
 android_hardware_security_secureclock.aidl.android.hardware.security.secureclock.TimeStampToken.TimeStampToken.Insts.CoreCloneClone.clone] -/
#guard_msgs (whitespace := lax) in
#print axioms before_update_spec

end keystore2.enforcements.AuthInfo

namespace keystore2.enforcements.Enforcements.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open std.hash.random
open std.collections.hash.map
open std.sync.poison
open std.collections.hash.set

recall default_spec
    (unlocked : mutex.Mutex UserSet → UserSet) (users : UserSet → List utils.AndroidUserId)
    (store : mutex.Mutex ExternalsMore.AtomStoreMap → ExternalsMore.AtomStoreMap)
    (storeEnts : ExternalsMore.AtomStoreMap →
      List (android_security_metrics.aidl.android.security.metrics.AtomID.AtomID ×
        ExternalsMore.AtomCountMap))
    (hmutex : ExternalsMore.MutexDefaultSpec unlocked users store storeEnts)
    (task : rwlock.RwLock (Option (alloc.sync.Arc async_task.AsyncTask)) →
      Option (alloc.sync.Arc async_task.AsyncTask))
    (tokens : rwlock.RwLock ExternalsMore.AuthTokenSet → ExternalsMore.AuthTokenSet)
    (tokenElems : ExternalsMore.AuthTokenSet → List database.perboot.AuthTokenEntryWrap)
    (hrw : ExternalsMore.RwLockDefaultSpec task tokens tokenElems)
    (ents : ChallengeMap → List (utils.Challenge × TokenReceiver))
    (hnew : Globals.HashMapNewEmptySpec utils.Challenge TokenReceiver ents)
    (held : mutex.Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (hheld : ExternalsMore.MutexNewSpec (ChallengeMap × Std.U8) held)
    (target : alloc.sync.Arc (mutex.Mutex (Option ByteReceiver)) →
      mutex.Mutex (Option ByteReceiver))
    (slot : mutex.Mutex (Option ByteReceiver) → Option ByteReceiver)
    (harc : ExternalsMore.ArcDefaultSpec target slot)
    (hseed : ExternalsMore.HasherSeeded) :
    «default» ⦃ (result : Enforcements) =>
      ∃ m rl m2 a,
        result = { device_unlocked_set := m, lock_state_task := rl,
                   op_auth_map := { map_and_cleanup_counter := m2 },
                   confirmation_token_receiver := a } ∧
        users (unlocked m) = [] ∧
        (∃ g, mutex.Mutex.lock m = ok (.Ok g)) ∧
        task rl = none ∧
        (∃ g, rwlock.RwLock.read rl = ok (.Ok g)) ∧
        (∃ g, rwlock.RwLock.write rl = ok (.Ok g)) ∧
        ents (held m2).1 = [] ∧ (held m2).2 = 26#u8 ∧
        (∃ g, mutex.Mutex.lock m2 = ok (.Ok g)) ∧
        slot (target a) = none ∧
        (∃ g, mutex.Mutex.lock (target a) = ok (.Ok g)) ⦄

/-- info: 'keystore2.enforcements.Enforcements.Insts.CoreDefaultDefault.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 alloc.sync.Arc,
 alloc.sync.Weak,
 RandomState,
 std.sync.mpsc.Receiver,
 PoisonError,
 HashMap,
 HashSet,
 condvar.Condvar,
 mutex.Mutex,
 mutex.MutexGuard,
 rwlock.RwLock,
 rwlock.RwLockReadGuard,
 rwlock.RwLockWriteGuard,
 alloc.sync.Arc.Insts.CoreDefaultDefault.default,
 core.option.Option.Insts.CoreDefaultDefault.default,
 HashMapKVRandomStateGlobal.new,
 mutex.Mutex.lock,
 mutex.Mutex.new,
 rwlock.RwLock.read,
 rwlock.RwLock.write,
 RandomState.Insts.CoreDefaultDefault.default,
 HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
 HashSetTSGlobal.Insts.CoreDefaultDefault.default,
 mutex.Mutex.Insts.CoreDefaultDefault.default,
 rwlock.RwLock.Insts.CoreDefaultDefault.default] -/
#guard_msgs (whitespace := lax) in
#print axioms default_spec

end keystore2.enforcements.Enforcements.Insts.CoreDefaultDefault

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open std.sync.poison
open std.sync.poison.mutex
open MutexGuard.Insts
open CoreOpsDerefDerefMut renaming deref_mut → guardDerefMut

recall install_confirmation_token_receiver_spec (self : Enforcements)
    (confirmation_token_receiver : ByteReceiver)
    (m : Mutex (Option (ByteReceiver)))
    (g : MutexGuard (Option (ByteReceiver)))
    (x : Option (ByteReceiver) ×
      (Option (ByteReceiver) →
        MutexGuard (Option (ByteReceiver))))
    (hderef : arcDeref alloc.alloc.Global
      self.confirmation_token_receiver = ok m)
    (hlock : Mutex.lock m = ok (.Ok g)) (hmut : guardDerefMut g = ok x) :
    install_confirmation_token_receiver self confirmation_token_receiver
      ⦃ (result : Unit) =>
      result = () ⦄

/-- info: 'keystore2.enforcements.Enforcements.install_confirmation_token_receiver_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 alloc.sync.Arc,
 alloc.sync.Weak,
 std.hash.random.RandomState,
 std.sync.mpsc.Receiver,
 PoisonError,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 condvar.Condvar,
 Mutex,
 MutexGuard,
 rwlock.RwLock,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 Mutex.lock,
 PoisonError.Insts.CoreFmtDebug.fmt,
 CoreOpsDerefDerefMut.deref_mut] -/
#guard_msgs (whitespace := lax) in
#print axioms install_confirmation_token_receiver_spec

end keystore2.enforcements.Enforcements

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open std.time
open core.time

recall is_given_time_passed_spec (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos)
    (given_time : Std.I64) (is_given_time_inclusive : Bool) (st : SystemTime)
    (hnow : SystemTime.now = ok st)
    (hasm : ∀ ep d, SystemTime.UNIX_EPOCH = ok ep →
      SystemTime.duration_since st ep = ok (.Ok d) →
      ∃ ts, Duration.as_millis d = ok ts) :
    is_given_time_passed given_time is_given_time_inclusive ⦃ (result : Bool) =>
      if nanos st < 0 then
        result = false
      else
        (∀ ep d ts, SystemTime.UNIX_EPOCH = ok ep →
          SystemTime.duration_since st ep = ok (.Ok d) →
          Duration.as_millis d = ok ts →
          result = if is_given_time_inclusive then
            decide ((ts.val : Int) ≥ given_time.val % 2 ^ 128)
          else
            decide ((ts.val : Int) > given_time.val % 2 ^ 128)) ∧
        (Database.DurationAsMillisSpec dnanos →
          nanos st / 1000000 ≤ Std.U128.max →
          result = if is_given_time_inclusive then
            decide (nanos st / 1000000 ≥ given_time.val % 2 ^ 128)
          else
            decide (nanos st / 1000000 > given_time.val % 2 ^ 128)) ⦄

/-- info: 'keystore2.enforcements.Enforcements.is_given_time_passed_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Duration,
 SystemTime,
 SystemTimeError,
 Duration.as_millis,
 SystemTime.UNIX_EPOCH,
 SystemTime.duration_since,
 SystemTime.now] -/
#guard_msgs (whitespace := lax) in
#print axioms is_given_time_passed_spec

end keystore2.enforcements.Enforcements

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open std.sync.poison
open std.sync.poison.mutex
open MutexGuard.Insts
open CoreOpsDerefDerefMut renaming deref_mut → guardDerefMut

recall set_device_locked_spec (self : Enforcements) (user : utils.AndroidUserId)
    (device_locked_status : Bool)
    (g : MutexGuard UserSet) (f : UserSet → MutexGuard UserSet) (hs : UserSet)
    (hlock : Mutex.lock self.device_unlocked_set = ok (.Ok g))
    (hmut : guardDerefMut g = ok (hs, f))
    (hrem : device_locked_status = true → ∃ r, userSetRemove hs user = ok r)
    (hins : device_locked_status = false → ∃ r, userSetInsert hs user = ok r) :
    set_device_locked self user device_locked_status ⦃ (result : Unit) =>
      result = () ⦄

/-- info: 'keystore2.enforcements.Enforcements.set_device_locked_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 alloc.sync.Arc,
 alloc.sync.Weak,
 I32.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.sync.mpsc.Receiver,
 PoisonError,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 condvar.Condvar,
 Mutex,
 MutexGuard,
 rwlock.RwLock,
 std.collections.hash.set.HashSet.insert,
 std.collections.hash.set.HashSet.remove,
 Mutex.lock,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher,
 PoisonError.Insts.CoreFmtDebug.fmt,
 CoreOpsDerefDerefMut.deref_mut] -/
#guard_msgs (whitespace := lax) in
#print axioms set_device_locked_spec

end keystore2.enforcements.Enforcements

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open std.sync.poison
open std.sync.poison.mutex

recall register_op_auth_receiver_spec (obs : AddReceiverObs)
    (hadd : AddReceiverContract obs)
    (self : Enforcements) (challenge : utils.Challenge)
    (recv : TokenReceiver) (g : MutexGuard (ChallengeMap × Std.U8))
    (hlock : Mutex.lock self.op_auth_map.map_and_cleanup_counter = ok (.Ok g))
    (hcnt : (obs.before self.op_auth_map.map_and_cleanup_counter).counter ≠ 0#u8)
    (hreq : RequestCountsBounded (obs.before self.op_auth_map.map_and_cleanup_counter)
      (obs.strong self.op_auth_map challenge recv) recv)
    (hdrop : obs.dropsReq self.op_auth_map challenge recv) :
    register_op_auth_receiver self challenge recv ⦃ (result : Unit) =>
      result = () ∧
      AddReceiverTransition (obs.before self.op_auth_map.map_and_cleanup_counter)
        (obs.after self.op_auth_map challenge recv) challenge recv
        (obs.obsolete self.op_auth_map challenge recv) ⦄

/-- info: 'keystore2.enforcements.Enforcements.register_op_auth_receiver_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 alloc.sync.Arc,
 alloc.sync.Weak,
 TokenReceiverMap.add_receiver,
 std.hash.random.RandomState,
 std.sync.mpsc.Receiver,
 PoisonError,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 condvar.Condvar,
 Mutex,
 MutexGuard,
 rwlock.RwLock,
 Mutex.lock] -/
#guard_msgs (whitespace := lax) in
#print axioms register_op_auth_receiver_spec

end keystore2.enforcements.Enforcements

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open android_system_keystore2.aidl.android.system.keystore2
open IKeystoreSecurityLevel renaming
  KEY_FLAG_AUTH_BOUND_WITHOUT_CRYPTOGRAPHIC_LSKF_BINDING → lskfFlag
open Domain.Domain renaming APP → domainApp
open Domain.Domain.Insts.CoreCmpPartialEqDomain renaming eq → domainEq
open super_key

recall super_encryption_required_spec (domain : Domain.Domain)
    (key_parameters : Slice key_parameter.KeyParameter) (flags : Option Std.I32)
    (k : Std.I32) (a : Domain.Domain) (isApp : Bool)
    (hk : ∀ f, flags = some f → lskfFlag = ok k)
    (hdom : (∀ f, flags = some f → (f &&& k) = 0#i32) →
      (∃ kp ∈ key_parameters.val, DomainDependent kp.value) →
      domainApp = ok a ∧ domainEq domain a = ok isApp) :
    super_encryption_required domain key_parameters flags ⦃ (result : SuperEncryptionType) =>
      (∀ f, flags = some f → (f &&& k) ≠ 0#i32 → result = SuperEncryptionType.None) ∧
      ((∀ f, flags = some f → (f &&& k) = 0#i32) →
        result = superEncChoose isApp key_parameters.val (0, SuperEncryptionType.None)) ⦄

/-- info: 'keystore2.enforcements.Enforcements.super_encryption_required_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 IKeystoreSecurityLevel.KEY_FLAG_AUTH_BOUND_WITHOUT_CRYPTOGRAPHIC_LSKF_BINDING,
 Domain.Domain.APP,
 Domain.Domain.Insts.CoreCmpPartialEqDomain.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms super_encryption_required_spec

end keystore2.enforcements.Enforcements

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Enforcements
open get_auth_tokens
open closure.Insts renaming CoreOpsFunctionFnTupleShared3AuthTokenEntryBool → byChallenge
open closure_1.Insts renaming CoreOpsFunctionFnTupleShared4AuthTokenEntryBool → byAge
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open HardwareAuthenticatorType.HardwareAuthenticatorType renaming ANY → authTypeAny

recall get_auth_tokens_spec (root : anyhow.Error → ErrRoot)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (self : Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (auth_token_max_age_millis : Std.I64)
    (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (o : Option database.AuthTokenEntry)
    (hany : authTypeAny = ok any)
    (hfind : find_auth_token byChallenge (challenge, sidVec sid, any) = ok o)
    (hfound : ∀ e, o = some e → AuthTokenTimestampContract root challenge)
    (hnone : o = none →
      (auth_token_max_age_millis = 0#i64 → NoAuthTokenErrorContract root detail) ∧
      (auth_token_max_age_millis ≠ 0#i64 →
        ∃ now o', database.BootTime.now = ok now ∧
          find_auth_token byAge (now, auth_token_max_age_millis, sidVec sid, any) = ok o' ∧
          (o' = none → NoAuthTokenErrorContract root detail) ∧
          (∀ e, o' = some e → AuthTokenTimestampContract root challenge))) :
    get_auth_tokens self challenge sid auth_token_max_age_millis
      ⦃ (result : core.result.Result (AuthToken × TimeStamp) anyhow.Error) =>
      (∀ e, o = some e → AuthTokenWithTimestamp root challenge e result) ∧
      (o = none → auth_token_max_age_millis = 0#i64 → NoMatchingAuthToken root detail result) ∧
      (∀ now o', o = none → auth_token_max_age_millis ≠ 0#i64 →
        database.BootTime.now = ok now →
        find_auth_token byAge (now, auth_token_max_age_millis, sidVec sid, any) = ok o' →
        (o' = none → NoMatchingAuthToken root detail result) ∧
        (∀ e, o' = some e → AuthTokenWithTimestamp root challenge e result)) ⦄

/-- info: 'keystore2.enforcements.Enforcements.get_auth_tokens_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 get_timestamp_token,
 globals.DB,
 rusqlite.Connection,
 utils.get_current_time_in_milliseconds,
 alloc.fmt.format,
 alloc.string.FromUtf8Error,
 alloc.sync.Arc,
 alloc.sync.Weak,
 core.cell.Ref,
 core.cell.RefCell,
 std.path.PathBuf,
 std.time.SystemTime,
 core.cell.RefCell.borrow,
 core.fmt.Arguments.from_str_nonconst,
 core.fmt.Formatter.debug_tuple_field2_finish,
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 std.sync.mpsc.Receiver,
 std.thread.local.LocalKey,
 binder.ExceptionCode.Insts.CoreFmtDebug.fmt,
 core.sync.atomic.private.Align1,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 std.thread.local.LocalKey.with,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any,
 android_security_authorization.aidl.android.security.authorization.ResponseCode.ResponseCode.NO_AUTH_TOKEN_FOUND,
 HardwareAuthenticatorType.HardwareAuthenticatorType.ANY,
 android_security_authorization.aidl.android.security.authorization.ResponseCode.ResponseCode.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms get_auth_tokens_spec

end keystore2.enforcements.Enforcements

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open Keystore2Verify.ExternalsMore Keystore2Verify.DatabaseKeystoreDb
open std.thread.local
open core.cell.Ref.Insts.CoreOpsDerefDeref renaming deref → refDeref
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open database.AuthTokenEntry.satisfies.closure.Insts renaming
  CoreOpsFunctionFnMutTupleShared0SecureUserIdBool → satisfiesFnMut

recall get_last_auth_time_spec (self : Enforcements) (sid : utils.SecureUserId)
    (auth_type : AuthType)
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (r : core.cell.Ref database.KeystoreDB)
    (kd : database.KeystoreDB)
    (pd : database.perboot.PerbootDB)
    (tokens : database.perboot.PerbootDB → List database.AuthTokenEntry)
    (hdb : globals.DB = ok lk)
    (hcell : cell lk = some c)
    (hb : core.cell.RefCell.borrow c = ok r)
    (hd : refDeref r = ok kd)
    (hpd : arcDeref alloc.alloc.Global kd.perboot = ok pd)
    (hfind : FindAuthTokenEntryContract tokens)
    (hany : Keystore2Verify.Database.IterAnySpec satisfiesFnMut) :
    get_last_auth_time self sid auth_type ⦃ (result : Option database.BootTime) =>
      (result = none ↔ ∀ x ∈ tokens pd,
        ¬ ((sid = x.auth_token.userId ∨ sid = x.auth_token.authenticatorId) ∧
          (auth_type &&& x.auth_token.authenticatorType) ≠ 0#i32)) ∧
      ∀ t, result = some t →
        ∃ x ∈ tokens pd,
          (sid = x.auth_token.userId ∨ sid = x.auth_token.authenticatorId) ∧
          (auth_type &&& x.auth_token.authenticatorType) ≠ 0#i32 ∧
          x.time_received = t ∧
          ∀ y ∈ tokens pd,
            (sid = y.auth_token.userId ∨ sid = y.auth_token.authenticatorId) →
            (auth_type &&& y.auth_token.authenticatorType) ≠ 0#i32 →
            y.time_received.val ≤ t.val ⦄

/-- info: 'keystore2.enforcements.Enforcements.get_last_auth_time_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 globals.DB,
 rusqlite.Connection,
 utils.count_key_entries,
 utils.list_key_entries,
 alloc.sync.Arc,
 alloc.sync.Weak,
 core.cell.Ref,
 core.cell.RefCell,
 core.cell.RefMut,
 database.KeystoreDB.check_and_update_key_usage_count,
 database.KeystoreDB.get_app_uids_affected_by_sid,
 std.path.PathBuf,
 std.time.SystemTime,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.cell.RefCell.borrow,
 core.cell.RefCell.borrow_mut,
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 std.sync.mpsc.Receiver,
 LocalKey,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 LocalKey.with,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms get_last_auth_time_spec

end keystore2.enforcements.Enforcements

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.ExternalsMore Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Enforcements
open core.ops.function std.thread.local
open core.cell.Ref.Insts.CoreOpsDerefDeref renaming deref → refDeref
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref

recall find_auth_token_spec {F : Type}
    (hfn : Fn F database.AuthTokenEntry Bool)
    (p : F)
    (hp : AuthTokenPredicate hfn)
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (r : core.cell.Ref database.KeystoreDB)
    (kd : database.KeystoreDB)
    (pd : database.perboot.PerbootDB)
    (tokens : database.perboot.PerbootDB → List database.AuthTokenEntry)
    (hdb : globals.DB = ok lk)
    (hcell : cell lk = some c)
    (hb : core.cell.RefCell.borrow c = ok r)
    (hd : refDeref r = ok kd)
    (hpd : arcDeref alloc.alloc.Global kd.perboot = ok pd)
    (hfind : FindAuthTokenEntryContract tokens)
    (htot : ∀ x ∈ tokens pd, ∃ b, hfn.call p x = ok b) :
    find_auth_token hfn p ⦃ (result : Option database.AuthTokenEntry) =>
      (result = none ↔ ∀ x ∈ tokens pd, hfn.call p x = ok false) ∧
      ∀ x, result = some x → x ∈ tokens pd ∧ hfn.call p x = ok true ∧
        ∀ y ∈ tokens pd, hfn.call p y = ok true →
          y.time_received.val ≤ x.time_received.val ⦄

/-- info: 'keystore2.enforcements.Enforcements.find_auth_token_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 globals.DB,
 rusqlite.Connection,
 utils.count_key_entries,
 utils.list_key_entries,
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
 core.sync.atomic.Atomic,
 database.perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 LocalKey,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 LocalKey.with,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
 core.result.Result.Insts.AnyhowContext.context,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms find_auth_token_spec

end keystore2.enforcements.Enforcements
