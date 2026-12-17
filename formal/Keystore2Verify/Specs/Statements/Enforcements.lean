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

recall timestamp_token_request_clock_panics (challenge : utils.Challenge)
    (sender : Sender (TsResult))
    (hget : enforcements.get_timestamp_token challenge = fail Error.panic) :
    enforcements.timestamp_token_request challenge sender = fail Error.panic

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

end keystore2.enforcements

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2

section AuthInfoBeforeUpdate
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open enforcements.DeferredAuthState

recall auth_info_before_update (self : enforcements.AuthInfo) :
    enforcements.AuthInfo.before_update self = enforcements.AuthInfo.get_auth_tokens self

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

recall usage_count_commit_accounted (run : UsageCountObservation database.KeystoreDB)
    (hobs : run = usageCountObservation)
    (stock tables : rusqlite.Connection → Prop) (db db' : database.KeystoreDB) (key : Std.I64)
    (r : core.result.Result Unit anyhow.Error) (input : UsageCountCommit) (domain : UsageStore stock tables db)
    (observed : run.first db key = .committed input)
    (ret : database.KeystoreDB.check_and_update_key_usage_count db key = ok (r, db')) :
    r = .Ok () ∧ UsageCommitAccounted input db.gc.isSome (run.effects db' key)

recall after_finish_closure_used (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot) (hctx : AnyWalkedStrCtxSpec walks root Unit)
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
    afterFinishOnce.call_once key_id c ⦃ (result : core.result.Result Unit anyhow.Error) =>
      result = .Ok () ∧
      UsageCommitAccounted input kd.gc.isSome (run.effects kd' key_id) ⦄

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
    (htot : ∀ x ∈ tokens pd, ∃ b, hfn.call p x = ok b) :
    ∃ o, (findOnce hfn).call_once p c = ok o ∧
      (o = none ↔ ∀ x ∈ tokens pd, hfn.call p x = ok false) ∧
      ∀ x, o = some x → x ∈ tokens pd ∧ hfn.call p x = ok true ∧
        ∀ y ∈ tokens pd, hfn.call p y = ok true →
          y.time_received.val ≤ x.time_received.val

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
    (hfit : nanos st / 1000000 ≤ Std.I64.max) :
    enforcements.Enforcements.is_given_time_passed given_time true ⦃ (result : Bool) =>
      result = decide (nanos st / 1000000 ≥ given_time.val % 2 ^ 64) ⦄

recall is_given_time_passed_exclusive (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos) (hms : Database.DurationAsMillisSpec dnanos)
    (given_time : Std.I64) (st : SystemTime) (hnow : SystemTime.now = ok st) (h0 : 0 ≤ nanos st)
    (hfit : nanos st / 1000000 ≤ Std.I64.max) :
    enforcements.Enforcements.is_given_time_passed given_time false ⦃ (result : Bool) =>
      result = decide (nanos st / 1000000 > given_time.val % 2 ^ 64) ⦄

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

end EnforcementsGetAuthTokens

section GetLastAuthTime
open enforcements.Enforcements.get_last_auth_time.closure.Insts renaming
  CoreOpsFunctionFnTupleShared2AuthTokenEntryBool → lastAuthPredicate

recall get_last_auth_time_search_fails (self : enforcements.Enforcements)
    (sid : utils.SecureUserId) (auth_type : AuthType) (er : Error)
    (hfind : enforcements.Enforcements.find_auth_token lastAuthPredicate (sid, auth_type)
      = fail er) :
    enforcements.Enforcements.get_last_auth_time self sid auth_type = fail er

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
        ents (held m).1 = [] ∧ (held m).2 = 26#u8 ⦄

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

end keystore2.enforcements.AuthInfo

namespace keystore2.enforcements.AuthInfo.after_finish.closure.Insts.CoreOpsFunctionFnOnceTupleShared1RefCellKeystoreDBResultTupleError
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

end keystore2.enforcements.AuthInfo.after_finish.closure.Insts.CoreOpsFunctionFnOnceTupleShared1RefCellKeystoreDBResultTupleError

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
        users (unlocked m) = [] ∧ task rl = none ∧ ents (held m2).1 = [] ∧
        (held m2).2 = 26#u8 ∧ slot (target a) = none ⦄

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
    (hnow : SystemTime.now = ok st) (hneg : nanos st < 0) :
    is_given_time_passed given_time is_given_time_inclusive ⦃ (result : Bool) =>
      result = false ⦄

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

end keystore2.enforcements.Enforcements

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open get_last_auth_time.closure.Insts renaming
  CoreOpsFunctionFnTupleShared2AuthTokenEntryBool → lastAuthPredicate

recall get_last_auth_time_spec (self : Enforcements) (sid : utils.SecureUserId)
    (auth_type : AuthType) (o : Option database.AuthTokenEntry)
    (hfind : find_auth_token lastAuthPredicate (sid, auth_type) = ok o) :
    get_last_auth_time self sid auth_type ⦃ (result : Option database.BootTime) =>
      result = o.map (fun e => e.time_received) ⦄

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

end keystore2.enforcements.Enforcements
