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

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2

section AuthRequestOpAuth
open alloc.sync
open std.sync.poison.mutex

recall auth_request_op_auth
    (slot : Mutex (Option AuthToken) → Option AuthToken)
    (hslot : ExternalsMore.MutexNewSpec (Option AuthToken) slot)
    (target : alloc.sync.Arc enforcements.AuthRequest → enforcements.AuthRequest)
    (harc : ExternalsMore.ArcNewSpec enforcements.AuthRequest target) :
    ∃ a, enforcements.AuthRequest.op_auth = ok a ∧
      (target a).state = enforcements.AuthRequestState.OpAuth ∧ slot (target a).hat = none

end AuthRequestOpAuth

section AuthRequestTimestamp
open alloc.sync
open std.sync.poison.mutex

recall auth_request_timestamp (hat : AuthToken) (receiver : TsReceiver)
    (slot : Mutex (Option AuthToken) → Option AuthToken)
    (hslot : ExternalsMore.MutexNewSpec (Option AuthToken) slot)
    (held : Mutex TsReceiver → TsReceiver) (hheld : ExternalsMore.MutexNewSpec TsReceiver held)
    (target : alloc.sync.Arc enforcements.AuthRequest → enforcements.AuthRequest)
    (harc : ExternalsMore.ArcNewSpec enforcements.AuthRequest target) :
    ∃ a m, enforcements.AuthRequest.timestamp hat receiver = ok a ∧
      (target a).state = enforcements.AuthRequestState.TimeStamp m ∧ held m = receiver ∧
      slot (target a).hat = some hat

end AuthRequestTimestamp

section AuthRequestGetAuthTokens
open std.sync.poison
open std.sync.mpsc
open Keystore2Verify.Externals
open std.sync.poison.mutex
open MutexGuard.Insts
open CoreOpsDerefDerefMut renaming deref_mut → guardDerefMut
open CoreOpsDerefDeref renaming deref → guardDeref
open android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode
  renaming KEY_USER_NOT_AUTHENTICATED → keyUserNotAuthenticated

recall auth_request_get_auth_tokens_slot_poisoned (self : enforcements.AuthRequest)
    (pe : PoisonError (MutexGuard (Option AuthToken)))
    (hlock : Mutex.lock self.hat = ok (.Err pe)) :
    enforcements.AuthRequest.get_auth_tokens self = fail Error.panic

recall auth_request_get_auth_tokens_no_token (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxAssumption root AuthToken)
    (self : enforcements.AuthRequest) (g : MutexGuard (Option AuthToken))
    (f : Option AuthToken → MutexGuard (Option AuthToken))
    (ec : KmErrorCode)
    (hlock : Mutex.lock self.hat = ok (.Ok g)) (hmut : guardDerefMut g = ok (none, f))
    (hec : keyUserNotAuthenticated = ok ec) :
    ∃ e, enforcements.AuthRequest.get_auth_tokens self = ok (.Err e) ∧
      root e = ErrRoot.ks (error.Error.Km ec)

recall auth_request_get_auth_tokens_op_auth (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxAssumption root AuthToken)
    (self : enforcements.AuthRequest) (hat : AuthToken) (g : MutexGuard (Option AuthToken))
    (f : Option AuthToken → MutexGuard (Option AuthToken))
    (ec : KmErrorCode)
    (hstate : self.state = enforcements.AuthRequestState.OpAuth)
    (hlock : Mutex.lock self.hat = ok (.Ok g)) (hmut : guardDerefMut g = ok (some hat, f))
    (hec : keyUserNotAuthenticated = ok ec) :
    enforcements.AuthRequest.get_auth_tokens self = ok (.Ok (hat, none))

recall auth_request_get_auth_tokens_timestamp_poisoned (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxAssumption root AuthToken)
    (self : enforcements.AuthRequest) (hat : AuthToken) (g : MutexGuard (Option AuthToken))
    (f : Option AuthToken → MutexGuard (Option AuthToken))
    (ec : KmErrorCode)
    (recv : Mutex (TsReceiver))
    (pe : PoisonError
      (MutexGuard (TsReceiver)))
    (hstate : self.state = enforcements.AuthRequestState.TimeStamp recv)
    (hlock : Mutex.lock self.hat = ok (.Ok g)) (hmut : guardDerefMut g = ok (some hat, f))
    (hec : keyUserNotAuthenticated = ok ec) (hlock1 : Mutex.lock recv = ok (.Err pe)) :
    enforcements.AuthRequest.get_auth_tokens self = fail Error.panic

recall auth_request_get_auth_tokens_timestamp_ok (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxAssumption root AuthToken) (hctx1 : RecvStrCtxAssumption root)
    (hctx2 : KsStringCtxAssumption root TimeStamp)
    (self : enforcements.AuthRequest) (hat : AuthToken) (g : MutexGuard (Option AuthToken))
    (f : Option AuthToken → MutexGuard (Option AuthToken))
    (ec : KmErrorCode)
    (recv : Mutex (TsReceiver))
    (g1 : MutexGuard (TsReceiver))
    (r : TsReceiver) (tst : TimeStamp)
    (hstate : self.state = enforcements.AuthRequestState.TimeStamp recv)
    (hlock : Mutex.lock self.hat = ok (.Ok g)) (hmut : guardDerefMut g = ok (some hat, f))
    (hec : keyUserNotAuthenticated = ok ec)
    (hlock1 : Mutex.lock recv = ok (.Ok g1)) (hderef : guardDeref g1 = ok r)
    (hrecv : Receiver.recv r = ok (.Ok (.Ok tst))) :
    enforcements.AuthRequest.get_auth_tokens self = ok (.Ok (hat, some tst))

recall auth_request_get_auth_tokens_timestamp_worker_err (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxAssumption root AuthToken) (hctx1 : RecvStrCtxAssumption root)
    (hctx2 : KsStringCtxAssumption root TimeStamp)
    (self : enforcements.AuthRequest) (hat : AuthToken) (g : MutexGuard (Option AuthToken))
    (f : Option AuthToken → MutexGuard (Option AuthToken))
    (ec : KmErrorCode)
    (recv : Mutex (TsReceiver))
    (g1 : MutexGuard (TsReceiver))
    (r : TsReceiver) (e : error.Error)
    (hstate : self.state = enforcements.AuthRequestState.TimeStamp recv)
    (hlock : Mutex.lock self.hat = ok (.Ok g)) (hmut : guardDerefMut g = ok (some hat, f))
    (hec : keyUserNotAuthenticated = ok ec)
    (hlock1 : Mutex.lock recv = ok (.Ok g1)) (hderef : guardDeref g1 = ok r)
    (hrecv : Receiver.recv r = ok (.Ok (.Err e))) :
    ∃ e', enforcements.AuthRequest.get_auth_tokens self = ok (.Err e') ∧
      root e' = ErrRoot.ks e

recall auth_request_get_auth_tokens_timestamp_disconnected (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxAssumption root AuthToken) (hctx1 : RecvStrCtxAssumption root)
    (self : enforcements.AuthRequest) (hat : AuthToken) (g : MutexGuard (Option AuthToken))
    (f : Option AuthToken → MutexGuard (Option AuthToken))
    (ec : KmErrorCode)
    (recv : Mutex (TsReceiver))
    (g1 : MutexGuard (TsReceiver))
    (r : TsReceiver)
    (re : RecvError)
    (hstate : self.state = enforcements.AuthRequestState.TimeStamp recv)
    (hlock : Mutex.lock self.hat = ok (.Ok g)) (hmut : guardDerefMut g = ok (some hat, f))
    (hec : keyUserNotAuthenticated = ok ec)
    (hlock1 : Mutex.lock recv = ok (.Ok g1)) (hderef : guardDeref g1 = ok r)
    (hrecv : Receiver.recv r = ok (.Err re)) :
    ∃ e', enforcements.AuthRequest.get_auth_tokens self = ok (.Err e') ∧
      root e' = ErrRoot.other

end AuthRequestGetAuthTokens

section TokenReceiverMapDefault
open std.collections.hash.map
open std.hash.random
open std.sync.poison.mutex
open enforcements.TokenReceiverMap.Insts.CoreDefaultDefault renaming
  default → tokenReceiverMapDefault

recall token_receiver_map_default
    (ents : ChallengeMap → List (utils.Challenge × enforcements.TokenReceiver))
    (hnew : Globals.HashMapNewEmptySpec utils.Challenge enforcements.TokenReceiver ents)
    (hseed : ExternalsMore.HasherSeeded)
    (held : Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (hheld : ExternalsMore.MutexNewSpec (ChallengeMap × Std.U8) held) :
    ∃ m, tokenReceiverMapDefault = ok { map_and_cleanup_counter := m } ∧
      ents (held m).1 = [] ∧ (held m).2 = 26#u8

end TokenReceiverMapDefault

section TokenReceiverIsObsolete
open alloc.sync
open alloc.alloc.Global.Insts renaming CoreAllocAllocatorClone → globalAllocClone

recall token_receiver_is_obsolete_gone (self : enforcements.TokenReceiver)
    (hup : Weak.upgrade globalAllocClone self.req
      = ok none) :
    enforcements.TokenReceiver.is_obsolete self = ok true

recall token_receiver_is_obsolete_alive (self : enforcements.TokenReceiver)
    (a : alloc.sync.Arc enforcements.AuthRequest)
    (hup : Weak.upgrade globalAllocClone self.req
      = ok (some a)) :
    enforcements.TokenReceiver.is_obsolete self = ok false

end TokenReceiverIsObsolete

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

recall timestamp_token_request_sent_returns (sendObs : TimestampSendObs)
    (hsendSpec : TimestampSendSpec sendObs)
    (challenge : utils.Challenge)
    (sender : Sender TsResult)
    (r : TsResult)
    (res : core.result.Result Unit (SendError TsResult))
    (hget : enforcements.get_timestamp_token challenge = ok r)
    (hsend : Sender.send sender r = ok res)
    (hopen : sendObs.receiverOpen sender r = true) :
    enforcements.timestamp_token_request challenge sender = ok () ∧
      sendObs.attempts sender r = [.queued r]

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

recall timestamp_token_request_hung_up_returns (sendObs : TimestampSendObs)
    (hsendSpec : TimestampSendSpec sendObs)
    (logged : Str → log.Level → Bool) (hdispatch : ExternalsMore.LogDispatchSpec logged)
    (hlogRet : ExternalsMore.LogCallReturnsSpec (toStr "keystore2::enforcements") log.Level.Info)
    (challenge : utils.Challenge)
    (sender : Sender TsResult)
    (r : TsResult)
    (res : core.result.Result Unit (SendError TsResult))
    (hget : enforcements.get_timestamp_token challenge = ok r)
    (hsend : Sender.send sender r = ok res)
    (hclosed : sendObs.receiverOpen sender r = false) :
    enforcements.timestamp_token_request challenge sender = ok () ∧
      sendObs.attempts sender r = [.discarded r] ∧
      (ExternalsMore.LogLevelEnabled log.Level.Info →
        logged (toStr "keystore2::enforcements") log.Level.Info = true)

recall timestamp_token_request_clock_panics (challenge : utils.Challenge)
    (sender : Sender (TsResult))
    (hget : enforcements.get_timestamp_token challenge = fail Error.panic) :
    enforcements.timestamp_token_request challenge sender = fail Error.panic

end TimestampTokenRequest

section AuthInfoBeforeUpdate
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open enforcements.DeferredAuthState

recall auth_info_before_update (self : enforcements.AuthInfo) :
    enforcements.AuthInfo.before_update self = enforcements.AuthInfo.get_auth_tokens self

recall auth_info_before_update_waiting_fails (self : enforcements.AuthInfo)
    (req : alloc.sync.Arc enforcements.AuthRequest) (ar : enforcements.AuthRequest) (er : Error)
    (h : self.state = Waiting req)
    (hderef : arcDeref alloc.alloc.Global req = ok ar)
    (hget : enforcements.AuthRequest.get_auth_tokens ar = fail er) :
    enforcements.AuthInfo.before_update self = fail er

end AuthInfoBeforeUpdate

section AuthInfoAfterFinish
open std.thread.local
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open enforcements.AuthInfo.after_finish.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared1RefCellKeystoreDBResultTupleError → afterFinishOnce
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut
open android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode

recall auth_info_after_finish_unlimited (self : enforcements.AuthInfo)
    (h : self.key_usage_limited = none) :
    enforcements.AuthInfo.after_finish self = ok (.Ok ())

recall auth_info_after_finish_updated (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AnyWalkedCtxLaw walks root Unit)
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (self : enforcements.AuthInfo) (key_id : Std.I64)
    (lk : LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (h : self.key_usage_limited = some key_id) (hdb : globals.DB = ok lk)
    (hcell : cell lk = some c)
    (hcl : afterFinishOnce.call_once key_id c = ok (.Ok ())) :
    enforcements.AuthInfo.after_finish self = ok (.Ok ())

recall auth_info_after_finish_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AnyWalkedCtxLaw walks root Unit)
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (self : enforcements.AuthInfo) (key_id : Std.I64)
    (lk : LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB) (e : anyhow.Error)
    (h : self.key_usage_limited = some key_id) (hdb : globals.DB = ok lk)
    (hcell : cell lk = some c)
    (hcl : afterFinishOnce.call_once key_id c = ok (.Err e)) (hwe : walks e) :
    ∃ e', enforcements.AuthInfo.after_finish self = ok (.Err e') ∧ root e' = root e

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

recall auth_info_after_finish_tls_panics
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (self : enforcements.AuthInfo) (key_id : Std.I64)
    (lk : LocalKey (core.cell.RefCell database.KeystoreDB))
    (h : self.key_usage_limited = some key_id) (hdb : globals.DB = ok lk)
    (hcell : cell lk = none) :
    enforcements.AuthInfo.after_finish self = fail Error.panic

recall after_finish_closure_borrow_panics (key_id : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = fail Error.panic) :
    afterFinishOnce.call_once key_id c = fail Error.panic

recall after_finish_closure_exhausted (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot) (hctx : AnyWalkedStrCtxLaw walks root Unit)
    (hkeep : AnyStrCtxKeepsWalkLaw walks Unit)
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
    (hrun : (run.first kd key_id).branch = .noLimit ∨ (run.first kd key_id).branch = .exhausted) :
    ∃ e, afterFinishOnce.call_once key_id c = ok (.Err e) ∧ walks e ∧
      root e = ErrRoot.ks (error.Error.Km INVALID_KEY_BLOB)

recall usage_count_commit_accounted (run : UsageCountObservation database.KeystoreDB)
    (hobs : run = usageCountObservation)
    (stock tables : rusqlite.Connection → Prop) (db db' : database.KeystoreDB) (key : Std.I64)
    (r : core.result.Result Unit anyhow.Error) (input : UsageCountCommit) (domain : UsageStore stock tables db)
    (observed : run.first db key = .committed input)
    (ret : database.KeystoreDB.check_and_update_key_usage_count db key = ok (r, db')) :
    r = .Ok () ∧ UsageCommitAccounted input db.gc.isSome (run.effects db' key)

recall after_finish_closure_used (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot) (hctx : AnyWalkedStrCtxLaw walks root Unit)
    (run : UsageCountObservation database.KeystoreDB)
    (hobs : run = usageCountObservation)
    (stock tables : rusqlite.Connection → Prop)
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
    (input : UsageCountCommit) (standard : UsageStore stock tables kd)
    (hrun : run.first kd key_id = .committed input) :
    afterFinishOnce.call_once key_id c = ok (.Ok ()) ∧
      UsageCommitAccounted input kd.gc.isSome (run.effects kd' key_id)

recall after_finish_closure_tx_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot) (hctx : AnyWalkedStrCtxLaw walks root Unit)
    (hkeep : AnyStrCtxKeepsWalkLaw walks Unit)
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
    (c' : ErrRoot) (hrun : (run.first kd key_id).branch = .failed c') :
    ∃ e, afterFinishOnce.call_once key_id c = ok (.Err e) ∧ walks e ∧ root e = c'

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

end AuthInfoAfterFinish

section AuthInfoGetAuthTokens
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open Keystore2Verify.Externals
open android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode
  renaming KEY_USER_NOT_AUTHENTICATED → keyUserNotAuthenticated
open enforcements.DeferredAuthState

recall auth_info_get_auth_tokens_no_auth (self : enforcements.AuthInfo)
    (h : self.state = NoAuthRequired) :
    enforcements.AuthInfo.get_auth_tokens self = ok (.Ok (none, none), self)

recall auth_info_get_auth_tokens_token (hc : AuthTokenCloneSpec)
    (hc1 : OptionTimeStampCloneSpec)
    (self : enforcements.AuthInfo) (hat : AuthToken) (tst : Option TimeStamp)
    (h : self.state = Token hat tst) :
    enforcements.AuthInfo.get_auth_tokens self = ok (.Ok (some hat, tst), self)

recall auth_info_get_auth_tokens_waiting_ok
    (hctx : ExternalsMore.AnyStrCtxPreservesOkSpec (AuthToken × Option TimeStamp))
    (hc : AuthTokenCloneSpec) (hc1 : OptionTimeStampCloneSpec)
    (self : enforcements.AuthInfo) (req : alloc.sync.Arc enforcements.AuthRequest)
    (ar : enforcements.AuthRequest) (hat : AuthToken) (tst : Option TimeStamp)
    (h : self.state = Waiting req)
    (hderef : arcDeref alloc.alloc.Global req = ok ar)
    (hget : enforcements.AuthRequest.get_auth_tokens ar = ok (.Ok (hat, tst))) :
    enforcements.AuthInfo.get_auth_tokens self
      = ok (.Ok (some hat, tst), { self with state := Token hat tst })

recall auth_info_get_auth_tokens_waiting_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hctx : ExternalsMore.AnyWalkedStrCtxLaw walks root (AuthToken × Option TimeStamp))
    (self : enforcements.AuthInfo) (req : alloc.sync.Arc enforcements.AuthRequest)
    (ar : enforcements.AuthRequest) (e : anyhow.Error) (hwe : walks e)
    (h : self.state = Waiting req)
    (hderef : arcDeref alloc.alloc.Global req = ok ar)
    (hget : enforcements.AuthRequest.get_auth_tokens ar = ok (.Err e)) :
    ∃ e', enforcements.AuthInfo.get_auth_tokens self = ok (.Err e', self) ∧
      root e' = root e

recall auth_info_get_auth_tokens_op_auth_required (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxAssumption root (Option AuthToken × Option TimeStamp))
    (self : enforcements.AuthInfo) (sids : alloc.vec.Vec utils.SecureUserId)
    (ty : AuthType)
    (hK : KeyUserNotAuthenticatedSpec)
    (h : self.state = OpAuthRequired sids ty) :
    ∃ e, enforcements.AuthInfo.get_auth_tokens self = ok (.Err e, self) ∧
      root e = ErrRoot.ks (error.Error.Km (-26)#i32)

recall auth_info_get_auth_tokens_timestamp_required (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxAssumption root (Option AuthToken × Option TimeStamp))
    (self : enforcements.AuthInfo) (hat : AuthToken)
    (hK : KeyUserNotAuthenticatedSpec)
    (h : self.state = TimeStampRequired hat) :
    ∃ e, enforcements.AuthInfo.get_auth_tokens self = ok (.Err e, self) ∧
      root e = ErrRoot.ks (error.Error.Km (-26)#i32)

recall auth_info_get_auth_tokens_waiting_fails (self : enforcements.AuthInfo)
    (req : alloc.sync.Arc enforcements.AuthRequest) (ar : enforcements.AuthRequest) (er : Error)
    (h : self.state = Waiting req)
    (hderef : arcDeref alloc.alloc.Global req = ok ar)
    (hget : enforcements.AuthRequest.get_auth_tokens ar = fail er) :
    enforcements.AuthInfo.get_auth_tokens self = fail er

end AuthInfoGetAuthTokens

section EnforcementsDefault
open std.hash.random
open std.collections.hash.map
open std.sync.poison
open std.collections.hash.set
open mutex.Mutex.Insts renaming CoreDefaultDefault → mutexDefaultInst
open mutex.Mutex.Insts.CoreDefaultDefault renaming default → mutexDefault
open rwlock.RwLock.Insts.CoreDefaultDefault renaming default → rwLockDefault
open core.option.Option.Insts renaming CoreDefaultDefault → optionDefaultInst
open alloc.sync.Arc.Insts.CoreDefaultDefault renaming default → arcDefault
open HashSetTSGlobal.Insts renaming CoreDefaultDefault → hashSetDefaultInst
open RandomState.Insts renaming CoreDefaultDefault → randomStateDefaultInst
open enforcements.TokenReceiverMap.Insts.CoreDefaultDefault renaming
  default → tokenReceiverMapDefault
open enforcements.Enforcements.Insts.CoreDefaultDefault renaming default → enforcementsDefault

recall enforcements_default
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
    (ents : ChallengeMap → List (utils.Challenge × enforcements.TokenReceiver))
    (hnew : Globals.HashMapNewEmptySpec utils.Challenge enforcements.TokenReceiver ents)
    (held : mutex.Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (hheld : ExternalsMore.MutexNewSpec (ChallengeMap × Std.U8) held)
    (target : alloc.sync.Arc (mutex.Mutex (Option ByteReceiver)) →
      mutex.Mutex (Option ByteReceiver))
    (slot : mutex.Mutex (Option ByteReceiver) → Option ByteReceiver)
    (harc : ExternalsMore.ArcDefaultSpec target slot)
    (hseed : ExternalsMore.HasherSeeded) :
    ∃ m rl m2 a, enforcementsDefault
      = ok { device_unlocked_set := m, lock_state_task := rl,
             op_auth_map := { map_and_cleanup_counter := m2 },
             confirmation_token_receiver := a } ∧
      users (unlocked m) = [] ∧ task rl = none ∧ ents (held m2).1 = [] ∧ (held m2).2 = 26#u8 ∧
      slot (target a) = none

end EnforcementsDefault

section InstallConfirmationTokenReceiver
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open std.sync.poison
open std.sync.poison.mutex
open MutexGuard.Insts
open CoreOpsDerefDerefMut renaming deref_mut → guardDerefMut

recall install_confirmation_token_receiver_ok (self : enforcements.Enforcements)
    (receiver : ByteReceiver)
    (m : Mutex (Option (ByteReceiver)))
    (g : MutexGuard (Option (ByteReceiver)))
    (x : Option (ByteReceiver) ×
      (Option (ByteReceiver) →
        MutexGuard (Option (ByteReceiver))))
    (hderef : arcDeref alloc.alloc.Global
      self.confirmation_token_receiver = ok m)
    (hlock : Mutex.lock m = ok (.Ok g)) (hmut : guardDerefMut g = ok x) :
    enforcements.Enforcements.install_confirmation_token_receiver self receiver = ok ()

recall install_confirmation_token_receiver_poisoned (self : enforcements.Enforcements)
    (receiver : ByteReceiver)
    (m : Mutex (Option (ByteReceiver)))
    (pe : PoisonError
      (MutexGuard (Option (ByteReceiver))))
    (hderef : arcDeref alloc.alloc.Global
      self.confirmation_token_receiver = ok m)
    (hlock : Mutex.lock m = ok (.Err pe)) :
    enforcements.Enforcements.install_confirmation_token_receiver self receiver
      = fail Error.panic

end InstallConfirmationTokenReceiver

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

recall find_auth_token_tls_panics {F : Type}
    (hfn : Fn F database.AuthTokenEntry Bool) (hp : AuthTokenPredicate hfn) (p : F)
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : LocalKey (core.cell.RefCell database.KeystoreDB))
    (hdb : globals.DB = ok lk) (hcell : cell lk = none) :
    enforcements.Enforcements.find_auth_token hfn p = fail Error.panic

recall find_auth_token_closure_search {F : Type}
    (hfn : Fn F database.AuthTokenEntry Bool) (hp : AuthTokenPredicate hfn) (p : F)
    (c : core.cell.RefCell database.KeystoreDB) (r : core.cell.Ref database.KeystoreDB)
    (kd : database.KeystoreDB) (pd : database.perboot.PerbootDB)
    (tokens : database.perboot.PerbootDB → List database.AuthTokenEntry)
    (hb : core.cell.RefCell.borrow c = ok r) (hd : refDeref r = ok kd)
    (hpd : arcDeref alloc.alloc.Global kd.perboot = ok pd)
    (hfind : FindAuthTokenEntryContract tokens)
    (o : Option database.AuthTokenEntry) (hres : (findOnce hfn).call_once p c = ok o) :
    (o = none ↔ ∀ x ∈ tokens pd, hfn.call p x = ok false) ∧
    ∀ x, o = some x → x ∈ tokens pd ∧ hfn.call p x = ok true ∧
      ∀ y ∈ tokens pd, hfn.call p y = ok true →
        y.time_received.val ≤ x.time_received.val

recall find_auth_token_closure_poisoned {F : Type}
    (hfn : Fn F database.AuthTokenEntry Bool) (hp : AuthTokenPredicate hfn) (p : F)
    (c : core.cell.RefCell database.KeystoreDB) (r : core.cell.Ref database.KeystoreDB)
    (kd : database.KeystoreDB) (pd : database.perboot.PerbootDB)
    (tokens : database.perboot.PerbootDB → List database.AuthTokenEntry)
    (perr : std.sync.poison.PoisonError (std.sync.poison.rwlock.RwLockReadGuard
      (std.collections.hash.set.HashSet database.perboot.AuthTokenEntryWrap
        std.hash.random.RandomState alloc.alloc.Global)))
    (hb : core.cell.RefCell.borrow c = ok r) (hd : refDeref r = ok kd)
    (hpd : arcDeref alloc.alloc.Global kd.perboot = ok pd)
    (hfind : FindAuthTokenEntryContract tokens)
    (hrd : std.sync.poison.rwlock.RwLock.read pd.auth_tokens = ok (.Err perr)) :
    (findOnce hfn).call_once p c = fail Error.panic

recall find_auth_token_closure_borrow_panics {F : Type}
    (hfn : Fn F database.AuthTokenEntry Bool) (p : F)
    (c : core.cell.RefCell database.KeystoreDB)
    (hb : core.cell.RefCell.borrow c = fail Error.panic) :
    (findOnce hfn).call_once p c = fail Error.panic

recall get_auth_tokens_by_challenge_predicate (ch : utils.Challenge)
    (v : alloc.vec.Vec utils.SecureUserId) (t : AuthType) (x : database.AuthTokenEntry) :
    byChallenge.call (ch, v, t) x =
      if ch = x.auth_token.challenge then
        database.AuthTokenEntry.satisfies x (alloc.vec.Vec.deref v) t
      else ok false

recall get_auth_tokens_by_age_predicate (now : database.BootTime) (max_age : Std.I64)
    (v : alloc.vec.Vec utils.SecureUserId) (t : AuthType) (x : database.AuthTokenEntry) :
    byAge.call (now, max_age, v, t) x =
      match I64.checked_sub now x.time_received with
      | some age =>
        if age < max_age then database.AuthTokenEntry.satisfies x (alloc.vec.Vec.deref v) t
        else ok false
      | none => ok false

recall get_last_auth_time_predicate (sid : utils.SecureUserId) (t : AuthType)
    (x : database.AuthTokenEntry) :
    lastAuthPredicate.call (sid, t) x =
      database.AuthTokenEntry.satisfies x (Array.to_slice (Array.make 1#usize [sid])) t

end FindAuthToken

section IsGivenTimePassed
open std.time
open core.time

recall is_given_time_passed_inclusive (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos) (hms : Database.DurationAsMillisSpec dnanos)
    (given_time : Std.I64) (st : SystemTime) (hnow : SystemTime.now = ok st) (h0 : 0 ≤ nanos st)
    (hmsfit : nanos st / 1000000 ≤ Std.U128.max) :
    enforcements.Enforcements.is_given_time_passed given_time true
      = ok (decide (nanos st / 1000000 ≥ given_time.val))

recall is_given_time_passed_exclusive (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos) (hms : Database.DurationAsMillisSpec dnanos)
    (given_time : Std.I64) (st : SystemTime) (hnow : SystemTime.now = ok st) (h0 : 0 ≤ nanos st)
    (hmsfit : nanos st / 1000000 ≤ Std.U128.max) :
    enforcements.Enforcements.is_given_time_passed given_time false
      = ok (decide (nanos st / 1000000 > given_time.val))

recall is_given_time_passed_before_epoch (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos)
    (given_time : Std.I64) (inclusive : Bool) (st : SystemTime) (hnow : SystemTime.now = ok st)
    (hneg : nanos st < 0)
    (hlate : if inclusive then nanos st / 1000000 < given_time.val
      else nanos st / 1000000 ≤ given_time.val) :
    enforcements.Enforcements.is_given_time_passed given_time inclusive = ok false

recall is_given_time_passed_before_epoch_earlier (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos)
    (given_time : Std.I64) (inclusive : Bool) (st : SystemTime) (hnow : SystemTime.now = ok st)
    (hneg : nanos st < 0)
    (hearly : if inclusive then given_time.val ≤ nanos st / 1000000
      else given_time.val < nanos st / 1000000) :
    enforcements.Enforcements.is_given_time_passed given_time inclusive = ok true

end IsGivenTimePassed

section SetDeviceLocked
open std.sync.poison
open std.sync.poison.mutex
open MutexGuard.Insts
open CoreOpsDerefDerefMut renaming deref_mut → guardDerefMut

recall set_device_locked_poisoned (self : enforcements.Enforcements)
    (user : utils.AndroidUserId) (status : Bool)
    (pe : PoisonError (MutexGuard UserSet))
    (hlock : Mutex.lock self.device_unlocked_set = ok (.Err pe)) :
    enforcements.Enforcements.set_device_locked self user status = fail Error.panic

recall set_device_locked_locked (self : enforcements.Enforcements) (user : utils.AndroidUserId)
    (g : MutexGuard UserSet) (f : UserSet → MutexGuard UserSet) (hs : UserSet)
    (r : Bool × UserSet)
    (hlock : Mutex.lock self.device_unlocked_set = ok (.Ok g))
    (hmut : guardDerefMut g = ok (hs, f)) (hrem : userSetRemove hs user = ok r) :
    enforcements.Enforcements.set_device_locked self user true = ok ()

recall set_device_locked_unlocked (self : enforcements.Enforcements) (user : utils.AndroidUserId)
    (g : MutexGuard UserSet) (f : UserSet → MutexGuard UserSet) (hs : UserSet)
    (r : Bool × UserSet)
    (hlock : Mutex.lock self.device_unlocked_set = ok (.Ok g))
    (hmut : guardDerefMut g = ok (hs, f)) (hins : userSetInsert hs user = ok r) :
    enforcements.Enforcements.set_device_locked self user false = ok ()

end SetDeviceLocked

section RegisterOpAuthReceiver
open std.sync.poison
open std.sync.poison.mutex

recall register_op_auth_receiver_ok (obs : AddReceiverObs)
    (hadd : AddReceiverContract obs)
    (self : enforcements.Enforcements) (challenge : utils.Challenge)
    (recv : enforcements.TokenReceiver) (g : MutexGuard (ChallengeMap × Std.U8))
    (hlock : Mutex.lock self.op_auth_map.map_and_cleanup_counter = ok (.Ok g))
    (hcnt : (obs.before self.op_auth_map.map_and_cleanup_counter).counter ≠ 0#u8)
    (hreq : RequestCountsBounded (obs.before self.op_auth_map.map_and_cleanup_counter)
      (obs.strong self.op_auth_map challenge recv) recv)
    (hdrop : obs.dropsReq self.op_auth_map challenge recv) :
    enforcements.Enforcements.register_op_auth_receiver self challenge recv = ok () ∧
      AddReceiverTransition (obs.before self.op_auth_map.map_and_cleanup_counter)
        (obs.after self.op_auth_map challenge recv) challenge recv
        (obs.obsolete self.op_auth_map challenge recv)

recall register_op_auth_receiver_poisoned (obs : AddReceiverObs)
    (hadd : AddReceiverContract obs)
    (self : enforcements.Enforcements) (challenge : utils.Challenge)
    (recv : enforcements.TokenReceiver) (pe : PoisonError (MutexGuard (ChallengeMap × Std.U8)))
    (hlock : Mutex.lock self.op_auth_map.map_and_cleanup_counter = ok (.Err pe)) :
    enforcements.Enforcements.register_op_auth_receiver self challenge recv = fail Error.panic

recall register_op_auth_receiver_lock_fails (obs : AddReceiverObs)
    (hadd : AddReceiverContract obs)
    (self : enforcements.Enforcements) (challenge : utils.Challenge)
    (recv : enforcements.TokenReceiver) (er : Error)
    (hlock : Mutex.lock self.op_auth_map.map_and_cleanup_counter = fail er) :
    enforcements.Enforcements.register_op_auth_receiver self challenge recv = fail er

end RegisterOpAuthReceiver

section SuperEncryptionRequired
open android_system_keystore2.aidl.android.system.keystore2
open IKeystoreSecurityLevel renaming
  KEY_FLAG_AUTH_BOUND_WITHOUT_CRYPTOGRAPHIC_LSKF_BINDING → lskfFlag
open Domain.Domain renaming APP → domainApp
open Domain.Domain.Insts.CoreCmpPartialEqDomain renaming eq → domainEq

recall super_encryption_required_flag_set (domain : Domain.Domain)
    (key_parameters : Slice key_parameter.KeyParameter) (f k : Std.I32)
    (hk : lskfFlag = ok k) (hbit : (f &&& k) ≠ 0#i32) :
    enforcements.Enforcements.super_encryption_required domain key_parameters (some f)
      = ok super_key.SuperEncryptionType.None

recall super_encryption_required_no_flags_domain_free (domain : Domain.Domain)
    (key_parameters : Slice key_parameter.KeyParameter)
    (hfree : ∀ kp ∈ key_parameters.val, ¬ DomainDependent kp.value) :
    enforcements.Enforcements.super_encryption_required domain key_parameters none
      = ok (superEncChoose false key_parameters.val (0, super_key.SuperEncryptionType.None))

recall super_encryption_required_no_flags (domain : Domain.Domain)
    (key_parameters : Slice key_parameter.KeyParameter) (a : Domain.Domain) (isApp : Bool)
    (hdom : (∃ kp ∈ key_parameters.val, DomainDependent kp.value) →
      domainApp = ok a ∧ domainEq domain a = ok isApp) :
    enforcements.Enforcements.super_encryption_required domain key_parameters none
      = ok (superEncChoose isApp key_parameters.val (0, super_key.SuperEncryptionType.None))

recall super_encryption_required_flag_clear (domain : Domain.Domain)
    (key_parameters : Slice key_parameter.KeyParameter) (f k : Std.I32)
    (a : Domain.Domain) (isApp : Bool)
    (hk : lskfFlag = ok k) (hbit : (f &&& k) = 0#i32)
    (hdom : (∃ kp ∈ key_parameters.val, DomainDependent kp.value) →
      domainApp = ok a ∧ domainEq domain a = ok isApp) :
    enforcements.Enforcements.super_encryption_required domain key_parameters (some f)
      = ok (superEncChoose isApp key_parameters.val (0, super_key.SuperEncryptionType.None))

end SuperEncryptionRequired

section EnforcementsGetAuthTokens
open Keystore2Verify.Externals
open enforcements.Enforcements.get_auth_tokens
open closure.Insts renaming CoreOpsFunctionFnTupleShared3AuthTokenEntryBool → byChallenge
open closure_1.Insts renaming CoreOpsFunctionFnTupleShared4AuthTokenEntryBool → byAge
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open HardwareAuthenticatorType.HardwareAuthenticatorType renaming ANY → authTypeAny
open android_security_authorization.aidl.android.security.authorization.ResponseCode.ResponseCode
  renaming NO_AUTH_TOKEN_FOUND → noAuthTokenFound

recall enforcements_get_auth_tokens_by_challenge (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxAssumption root TimeStamp)
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (e : database.AuthTokenEntry) (tst : TimeStamp)
    (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok (some e))
    (hts : enforcements.get_timestamp_token challenge = ok (.Ok tst)) :
    enforcements.Enforcements.get_auth_tokens self challenge sid max_age
      = ok (.Ok (e.auth_token, tst))

recall enforcements_get_auth_tokens_by_challenge_clock_err (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxAssumption root TimeStamp)
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (e : database.AuthTokenEntry) (te : error.Error)
    (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok (some e))
    (hts : enforcements.get_timestamp_token challenge = ok (.Err te)) :
    ∃ e', enforcements.Enforcements.get_auth_tokens self challenge sid max_age = ok (.Err e') ∧
      root e' = ErrRoot.ks te

recall enforcements_get_auth_tokens_age_zero (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AuthzStringCtxAssumption root (AuthToken × TimeStamp))
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdet : AuthzDetailCtxAssumption detail (AuthToken × TimeStamp)) (hnat : NoAuthTokenFoundSpec)
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok none) :
    ∃ e, enforcements.Enforcements.get_auth_tokens self challenge sid 0#i64 = ok (.Err e) ∧
      root e = ErrRoot.other ∧
      detail e = .authz (authorization.Error.Rc 1#i32)

recall enforcements_get_auth_tokens_not_found (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AuthzStringCtxAssumption root (AuthToken × TimeStamp))
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdet : AuthzDetailCtxAssumption detail (AuthToken × TimeStamp)) (hnat : NoAuthTokenFoundSpec)
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (now : database.BootTime)
    (hmax : max_age ≠ 0#i64) (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok none)
    (hnow : database.BootTime.now = ok now)
    (hfind1 : enforcements.Enforcements.find_auth_token byAge (now, max_age, sidVec sid, any)
      = ok none) :
    ∃ e, enforcements.Enforcements.get_auth_tokens self challenge sid max_age = ok (.Err e) ∧
      root e = ErrRoot.other ∧
      detail e = .authz (authorization.Error.Rc 1#i32)

recall enforcements_get_auth_tokens_by_age (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxAssumption root TimeStamp)
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (now : database.BootTime) (e : database.AuthTokenEntry) (tst : TimeStamp)
    (hmax : max_age ≠ 0#i64) (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok none)
    (hnow : database.BootTime.now = ok now)
    (hfind1 : enforcements.Enforcements.find_auth_token byAge (now, max_age, sidVec sid, any)
      = ok (some e))
    (hts : enforcements.get_timestamp_token challenge = ok (.Ok tst)) :
    enforcements.Enforcements.get_auth_tokens self challenge sid max_age
      = ok (.Ok (e.auth_token, tst))

recall enforcements_get_auth_tokens_by_age_clock_err (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxAssumption root TimeStamp)
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (now : database.BootTime) (e : database.AuthTokenEntry) (te : error.Error)
    (hmax : max_age ≠ 0#i64) (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok none)
    (hnow : database.BootTime.now = ok now)
    (hfind1 : enforcements.Enforcements.find_auth_token byAge (now, max_age, sidVec sid, any)
      = ok (some e))
    (hts : enforcements.get_timestamp_token challenge = ok (.Err te)) :
    ∃ e', enforcements.Enforcements.get_auth_tokens self challenge sid max_age = ok (.Err e') ∧
      root e' = ErrRoot.ks te

recall enforcements_get_auth_tokens_by_challenge_clock_panics
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (e : database.AuthTokenEntry)
    (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok (some e))
    (hts : enforcements.get_timestamp_token challenge = fail Error.panic) :
    enforcements.Enforcements.get_auth_tokens self challenge sid max_age = fail Error.panic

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

recall enforcements_get_auth_tokens_search_fails
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType) (er : Error)
    (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = fail er) :
    enforcements.Enforcements.get_auth_tokens self challenge sid max_age = fail er

recall enforcements_get_auth_tokens_age_search_fails
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (now : database.BootTime) (er : Error)
    (hmax : max_age ≠ 0#i64) (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok none)
    (hnow : database.BootTime.now = ok now)
    (hfind1 : enforcements.Enforcements.find_auth_token byAge (now, max_age, sidVec sid, any)
      = fail er) :
    enforcements.Enforcements.get_auth_tokens self challenge sid max_age = fail er

recall enforcements_get_auth_tokens_now_fails
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType) (er : Error)
    (hmax : max_age ≠ 0#i64) (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok none)
    (hnow : database.BootTime.now = fail er) :
    enforcements.Enforcements.get_auth_tokens self challenge sid max_age = fail er

end EnforcementsGetAuthTokens

section GetLastAuthTime
open enforcements.Enforcements.get_last_auth_time.closure.Insts renaming
  CoreOpsFunctionFnTupleShared2AuthTokenEntryBool → lastAuthPredicate

recall get_last_auth_time_none (self : enforcements.Enforcements) (sid : utils.SecureUserId)
    (auth_type : AuthType)
    (hfind : enforcements.Enforcements.find_auth_token lastAuthPredicate (sid, auth_type)
      = ok none) :
    enforcements.Enforcements.get_last_auth_time self sid auth_type = ok none

recall get_last_auth_time_some (self : enforcements.Enforcements) (sid : utils.SecureUserId)
    (auth_type : AuthType)
    (e : database.AuthTokenEntry)
    (hfind : enforcements.Enforcements.find_auth_token lastAuthPredicate (sid, auth_type)
      = ok (some e)) :
    enforcements.Enforcements.get_last_auth_time self sid auth_type
      = ok (some e.time_received)

recall get_last_auth_time_search_fails (self : enforcements.Enforcements)
    (sid : utils.SecureUserId) (auth_type : AuthType) (er : Error)
    (hfind : enforcements.Enforcements.find_auth_token lastAuthPredicate (sid, auth_type)
      = fail er) :
    enforcements.Enforcements.get_last_auth_time self sid auth_type = fail er

end GetLastAuthTime

end Keystore2Verify.Enforcements
