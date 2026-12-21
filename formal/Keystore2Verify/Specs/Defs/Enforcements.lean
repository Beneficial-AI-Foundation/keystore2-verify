/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Specs.Defs.Permission
import Keystore2Verify.Specs.Defs.Globals

/-!
# Definitions for the statements about `enforcements.rs`

The `context` assumptions at the call sites of the file, the assumptions about two external
functions (`clone` of an auth token, shared with other spec files, and of an optional timestamp
token), and the pure model of
`super_encryption_required`. Nothing here is an axiom.
-/

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open alloc.string.String.Insts renaming CoreFmtDisplay → StringDisplay
open error.Error.Insts renaming CoreErrorError → KsErrorError
open anyhow.context.ext.StdError renaming Blanket → StdBlanket
open Keystore2Verify.Externals
open std.sync.mpsc
open std.sync.mpsc.RecvError.Insts renaming CoreErrorError → RecvErrorError
open authorization.Error.Insts renaming CoreErrorError → AuthzErrorError
open core.option.Option.Insts.CoreCloneClone renaming clone → optionClone
open alloc.slice.Slice renaming into_vec → sliceIntoVec
open std.hash.random
open core.borrow.Borrow renaming Blanket → borrowBlanket
open std.collections.hash.set
open utils.AndroidUserId
open std.hash.random.RandomState.Insts renaming CoreHashBuildHasherDefaultHasher → buildHasher

/-! ## Short names for the types of the file -/

open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open android_hardware_security_secureclock.aidl.android.hardware.security.secureclock
open android_security_authorization.aidl.android.security.authorization
open HardwareAuthToken.HardwareAuthToken.Insts.CoreCloneClone renaming clone → authTokenClone
open TimeStampToken.TimeStampToken.Insts renaming CoreCloneClone → timeStampCloneInst

/-- The AIDL `HardwareAuthToken`. -/
abbrev AuthToken : Type := HardwareAuthToken.HardwareAuthToken

/-- The AIDL `TimeStampToken`. -/
abbrev TimeStamp : Type := TimeStampToken.TimeStampToken

/-- The AIDL `ErrorCode`. -/
abbrev KmErrorCode : Type := ErrorCode.ErrorCode

/-- The AIDL `HardwareAuthenticatorType`. -/
abbrev AuthType : Type := HardwareAuthenticatorType.HardwareAuthenticatorType

/-- The AIDL `ResponseCode` of the authorization service. -/
abbrev AuthzResponseCode : Type := ResponseCode.ResponseCode

/-- What a timestamp worker sends: a timestamp token or an error. -/
abbrev TsResult : Type := core.result.Result TimeStamp error.Error

/-- The receiving end of the channel of a timestamp worker. -/
abbrev TsReceiver : Type := Receiver TsResult

/-- The receiving end of the channel of confirmation tokens. -/
abbrev ByteReceiver : Type := Receiver (alloc.vec.Vec Std.U8)

/-! ## Context assumptions

Each assumption is the `context` assumption of `Externals.lean` at one kind of call: the error type
of the `Err` input, the type `T` of the `Ok` input and the type of the message. -/

open core.result.Result.Insts.AnyhowContext in
/-- A call `Err(keystore2_error).context(format!(..))` on a result that holds a `T`. The root cause
of the new error is the keystore2 error.
Domain: every keystore2 error (no variant of `error::Error` has a source, error.rs, so the context
error's cause chain ends at it), every `String` context, every `T`;
call sites: all translated uses (not restricted). -/
abbrev KsStringCtxAssumption (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ResultContextAssumption (fun x => ErrRoot.ks x) root
    (context (T := T) (StdBlanket KsErrorError) StringDisplay)

open core.result.Result.Insts.AnyhowContext in
/-- A call `Err(authorization_error).context(format!(..))` on a result that holds a `T`. The class
of the root cause is `other`: `ErrRoot` (in `Externals.lean`) has no constructor for
`authorization::Error`, and none can be added here, so the class stays `other`.
Domain: every `authorization::Error` (no variant has a source, authorization.rs) and every `String`
context, every `T`;
call sites: all translated uses (not restricted). -/
abbrev AuthzStringCtxAssumption (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ResultContextAssumption (fun _ => ErrRoot.other) root
    (context (T := T) (StdBlanket AuthzErrorError) StringDisplay)

open core.result.Result.Insts.AnyhowContext in
/-- The same call as `AuthzStringCtxAssumption`, seen through the finer observation `detail`: the
root cause of the new error is the `authorization::Error` of the input.
Record `ks2-ext-core-result-result-insts-anyhowcontext-context`. Source: `anyhow` 1.0.102,
`src/context.rs` (the context wraps the error, whose `source` chain is kept).
Domain: every `authorization::Error` input and `String` context (the translated uses are
enforcements.rs:822 and 825, in `Enforcements::get_auth_tokens`);
call sites: all translated uses (not restricted). -/
abbrev AuthzDetailCtxAssumption (detail : anyhow.Error → ExternalsMore.ErrDetail) (T : Type) :
    Prop :=
  ExternalsMore.ResultContextObsAssumption ExternalsMore.ErrDetail.authz detail
    (context (T := T) (StdBlanket AuthzErrorError) StringDisplay)

open android_security_authorization.aidl.android.security.authorization.ResponseCode.ResponseCode in
/-- Assumption about an external constant: `ResponseCode::NO_AUTH_TOKEN_FOUND` of the
`android.security.authorization` AIDL enum is 1.
Source: keystore2/aidl/android/security/authorization/ResponseCode.aidl:26.
Domain: the constant; call sites: enforcements.rs:821, 825. -/
def NoAuthTokenFoundSpec : Prop := ExternalsMore.AidlConstAssumption NO_AUTH_TOKEN_FOUND 1#i32

open core.result.Result.Insts.AnyhowContext in
open ErrorCode.ErrorCode in
/-- Assumption about an external constant: `ErrorCode::KEY_USER_NOT_AUTHENTICATED` of the KeyMint
AIDL enum `ErrorCode` is -26. It is `ExternalsMore.AidlConstAssumption` at the extracted symbol.
Source: ErrorCode.aidl (fvs-harness/aidl/android_hardware_security_keymint/src/lib.rs:140).
Domain: the constant; call sites: enforcements.rs:94, 354. -/
def KeyUserNotAuthenticatedSpec : Prop :=
  ExternalsMore.AidlConstAssumption KEY_USER_NOT_AUTHENTICATED (-26)#i32

open core.result.Result.Insts.AnyhowContext in
/-- The call `recv.recv().context("..")` on a result that holds a `Result<TimeStampToken, Error>`
or a `RecvError`. The class of the root cause of the new error is `other`: `ErrRoot` has no
constructor for `RecvError`.
Domain: every `RecvError` (a unit struct with no source) and every `&str` context;
call sites: all translated uses (not restricted). -/
abbrev RecvStrCtxAssumption (root : anyhow.Error → ErrRoot) : Prop :=
  ResultContextAssumption (fun _ => ErrRoot.other) root
    (context (T := TsResult)
      (StdBlanket RecvErrorError)
      (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay))

/-! ## Assumptions about external functions -/

/-- The clone of a `HardwareAuthToken` never panics and returns an equal token: the shared
assumption about this external function, `ExternalsMore.HardwareAuthTokenCloneSpec`.
Domain: every auth token;
call sites: all translated uses (not restricted). -/
abbrev AuthTokenCloneSpec : Prop := ExternalsMore.HardwareAuthTokenCloneSpec

/-- `Option<TimeStampToken>::clone` returns an equal value and does not panic: the shared
assumption about this external function, `ExternalsMore.OptionTimeStampCloneSpec`.
Domain: every optional timestamp token; call sites: enforcements.rs:352. -/
abbrev OptionTimeStampCloneSpec : Prop := ExternalsMore.OptionTimeStampCloneSpec

/-! ## Calls that several statements name -/

/-- The vector `vec![sid]` that `get_auth_tokens` builds once and gives to both searches. -/
def sidVec (sid : utils.SecureUserId) : alloc.vec.Vec utils.SecureUserId :=
  sliceIntoVec (Std.Array.to_slice (Array.make 1#usize [sid]))

/-- The type of the set of unlocked users that `set_device_locked` changes. -/
abbrev UserSet : Type := HashSet utils.AndroidUserId RandomState alloc.alloc.Global

/-- The type of the map of outstanding challenges of a `TokenReceiverMap`. -/
abbrev ChallengeMap : Type :=
  std.collections.hash.map.HashMap utils.Challenge enforcements.TokenReceiver RandomState
    alloc.alloc.Global

/-- The call `set.remove(&user)` of `set_device_locked`. The Lean function returns the new set, and
the generated code drops it. -/
noncomputable def userSetRemove (hs : UserSet) (user : utils.AndroidUserId) :
    Result (Bool × UserSet) :=
  HashSet.remove Insts.CoreCmpEq Insts.CoreHashHash buildHasher
    (borrowBlanket utils.AndroidUserId) Insts.CoreHashHash Insts.CoreCmpEq hs user

/-- The call `set.insert(user)` of `set_device_locked`. The Lean function returns the new set, and
the generated code drops it. -/
noncomputable def userSetInsert (hs : UserSet) (user : utils.AndroidUserId) :
    Result (Bool × UserSet) :=
  HashSet.insert Insts.CoreCmpEq Insts.CoreHashHash buildHasher hs user

/-! ## The choice of `super_encryption_required`

Each parameter gives a candidate: a priority and a type. `MaxBootLevel` has priority 3,
`UnlockedDeviceRequired` priority 2 and `UserSecureID` priority 1; the last two count only when
the domain is `APP` (`isApp`). Every other parameter has priority 0 and type `None`. The best
candidate so far is replaced only by a candidate of strictly greater priority, so the first of
the highest priority wins. -/

/-- The candidate of one parameter value: its priority and its type. -/
def superEncCandidate (isApp : Bool) : key_parameter.KeyParameterValue →
    Nat × super_key.SuperEncryptionType
  | .MaxBootLevel level => (3, .BootLevel (IScalar.hcast .Usize level))
  | .UnlockedDeviceRequired =>
    if isApp then (2, .UnlockedDeviceRequired) else (0, .None)
  | .UserSecureID _ =>
    if isApp then (1, .CredentialEncrypted) else (0, .None)
  | _ => (0, .None)

/-- The type chosen from the parameters, given the best candidate so far. -/
def superEncChoose (isApp : Bool) :
    List key_parameter.KeyParameter → Nat × super_key.SuperEncryptionType →
    super_key.SuperEncryptionType
  | [], (_, t) => t
  | kp :: rest, (p, t) =>
    if (superEncCandidate isApp kp.value).1 > p then
      superEncChoose isApp rest (superEncCandidate isApp kp.value)
    else superEncChoose isApp rest (p, t)

/-- The parameter value is one that depends on the domain. -/
def DomainDependent : key_parameter.KeyParameterValue → Prop
  | .UnlockedDeviceRequired => True
  | .UserSecureID _ => True
  | _ => False

/-! ## Contracts for keystore2 functions that the translation keeps opaque -/

/-- State of a `TokenReceiverMap` inside its mutex: the lookup map from `Challenge` to its stored
`TokenReceiver` (if any) and the cleanup counter (enforcements.rs:159, 189-200). -/
structure ReceiverMapState where
  /-- Receiver stored for a challenge, if any. -/
  lookup : utils.Challenge → Option enforcements.TokenReceiver
  /-- Remaining insertions before the next obsolete-entry cleanup pass. -/
  counter : Std.U8

/-- Post-state transition of `TokenReceiverMap::add_receiver` on a taken lock with nonzero counter
(enforcements.rs:192-199):
* `challenge ↦ recv` is inserted (replacing any previous receiver at `challenge`);
* `counter` is decremented by one;
* if the decremented counter is nonzero (`pre.counter ≠ 1`), `post.counter = pre.counter - 1` and
  every entry of the post-insert map is preserved;
* if the decremented counter reaches zero (`pre.counter = 1`), cleanup runs
  `map.retain(|_, v| !v.is_obsolete())` (where `obsolete k` observes `v.is_obsolete()`, i.e.
  `v.req.upgrade().is_none()`, at the single visit of key `k` during `retain`), removes obsolete
  entries, keeps all live entries (including `recv` when live), and resets `post.counter` to `26`
  (`CLEANUP_PERIOD + 1`). -/
def AddReceiverTransition (pre post : ReceiverMapState) (challenge : utils.Challenge)
    (recv : enforcements.TokenReceiver) (obsolete : utils.Challenge → Bool) : Prop :=
  let inserted : utils.Challenge → Option enforcements.TokenReceiver :=
    fun k => if k = challenge then some recv else pre.lookup k
  if pre.counter = 1#u8 then
    post.counter = 26#u8 ∧
    ∀ k, post.lookup k = match inserted k with
      | none => none
      | some v => if obsolete k then none else some v
  else
    post.counter.val = pre.counter.val - 1 ∧
    ∀ k, post.lookup k = inserted k

/-- Observations of `TokenReceiverMap::add_receiver` (enforcements.rs:189-200):
* `before` observes the map entries and cleanup counter held in the mutex when the call locks it;
* `after m c r` observes the resulting map entries and cleanup counter when `add_receiver m c r`
  commits its update under the mutex before unlocking;
* `obsolete m c r k` observes whether entry `k`'s `is_obsolete()` (`req.upgrade().is_none()`)
  returns `true` during a cleanup call (`before.counter = 1`);
* `strong m c r w` is the largest strong reference count of the `AuthRequest` behind `w` at any
  time during the call `add_receiver m c r`;
* `dropsReq m c r` holds when every `AuthRequest` whose last strong reference cleanup releases
  drops and returns without panicking. -/
structure AddReceiverObs where
  /-- Map entries and cleanup counter observed under the mutex when `add_receiver` locks it. -/
  before : std.sync.poison.mutex.Mutex (ChallengeMap × Std.U8) → ReceiverMapState
  /-- Map entries and cleanup counter committed under the mutex before `add_receiver` unlocks. -/
  after : enforcements.TokenReceiverMap → utils.Challenge → enforcements.TokenReceiver →
    ReceiverMapState
  /-- Whether entry `k`'s `is_obsolete()` returns `true` during a cleanup pass. -/
  obsolete : enforcements.TokenReceiverMap → utils.Challenge → enforcements.TokenReceiver →
    utils.Challenge → Bool
  /-- Peak strong reference count of the `AuthRequest` behind weak pointer `w` during the call. -/
  strong : enforcements.TokenReceiverMap → utils.Challenge → enforcements.TokenReceiver →
    alloc.sync.Weak enforcements.AuthRequest alloc.alloc.Global → Nat
  /-- Whether every `AuthRequest` released during cleanup drops and returns without panicking. -/
  dropsReq : enforcements.TokenReceiverMap → utils.Challenge → enforcements.TokenReceiver → Prop

/-- The requests of the receiver `r` and of the receivers stored in the map state `st` have at most
`isize::MAX` strong references at every time of a call, with `peak w` the largest number of strong
references that the request behind `w` has at any time during the call (0 when the request is gone
for the whole call). These are the weak references that the cleanup of `add_receiver` upgrades
(`is_obsolete`, enforcements.rs:212-214). `Weak::upgrade` panics with "Arc counter overflow" on
every count that it loads above `isize::MAX` (`MAX_REFCOUNT` and `checked_increment`,
alloc/src/sync.rs:56-64, 3436-3466; `try_update`, core/src/sync/atomic.rs:3797-3811). -/
def RequestCountsBounded (st : ReceiverMapState)
    (peak : alloc.sync.Weak enforcements.AuthRequest alloc.alloc.Global → Nat)
    (r : enforcements.TokenReceiver) : Prop :=
  ∀ v, (v = r ∨ ∃ k, st.lookup k = some v) → (peak v.req : Int) ≤ Std.Isize.max

/-- Unproved assumption about keystore2 code: `TokenReceiverMap::add_receiver`
(enforcements.rs:189-200), over `obs : AddReceiverObs` and the function `add`:
* when the lock is poisoned, the call panics (`unwrap`, enforcements.rs:190);
* when the lock fails with `er` (a panic of `Mutex::lock`), the call fails with `er`;
* when the lock is taken, the counter is not zero, `RequestCountsBounded` holds, and `obs.dropsReq`
  holds, the call returns `()` and transitions the mutex-protected state from
  `obs.before m.map_and_cleanup_counter` to `obs.after m c r` according to `AddReceiverTransition`
  (insertion or replacement at `c`, counter decrement, and on reaching zero: removal of obsolete
  entries, retention of all live entries, and counter reset to 26).
In keystore2 the counter starts at 26 (`CLEANUP_PERIOD + 1`, enforcements.rs:164) and resets to 26
when it reaches zero (enforcements.rs:194-198), so the nonzero premise leaves out only `u8`
underflow of a zero counter. Allocation failure on `insert`/`shrink_to_fit` is idealisation I5.
dropped effect: cleanup upgrades each stored weak reference and drops the `Arc` at once
(`is_obsolete`, enforcements.rs:212-214); dropping the last strong reference of a timestamp request
disconnects its channel (enforcements.rs:54-81, idealisation I1), which for a rendezvous channel
can panic on a poisoned internal lock (`dropsReq` excludes that panic).
Intent: the doc comment of the map, enforcements.rs:151-157; the caller
`register_op_auth_receiver`, enforcements.rs:735-741 (doc comment).
Domain: every map whose counter is not zero, every challenge and receiver, runs on a lock that is
taken, poisoned or fails, requests with at most `isize::MAX` strong references at every time during
the call, runs in which the drops of the requests that the cleanup releases return; call sites:
enforcements.rs:740. -/
def AddReceiverAssumption (obs : AddReceiverObs)
    (add : enforcements.TokenReceiverMap → utils.Challenge → enforcements.TokenReceiver →
      Result Unit) : Prop :=
  ∀ m c r,
    (∀ pe, std.sync.poison.mutex.Mutex.lock m.map_and_cleanup_counter = ok (.Err pe) →
      add m c r = fail .panic) ∧
    (∀ er, std.sync.poison.mutex.Mutex.lock m.map_and_cleanup_counter = fail er →
      add m c r = fail er) ∧
    (∀ g, std.sync.poison.mutex.Mutex.lock m.map_and_cleanup_counter = ok (.Ok g) →
      (obs.before m.map_and_cleanup_counter).counter ≠ 0#u8 →
      RequestCountsBounded (obs.before m.map_and_cleanup_counter) (obs.strong m c r) r →
      obs.dropsReq m c r →
      add m c r = ok () ∧
        AddReceiverTransition (obs.before m.map_and_cleanup_counter) (obs.after m c r) c r
          (obs.obsolete m c r))

/-- Unproved assumption about keystore2 code: `TokenReceiverMap::add_receiver` (record
`ks2-ext-enforcements-tokenreceivermap-add-receiver`), the contract `AddReceiverAssumption` at the
opaque function.
dropped effect: the drop of the last strong reference of a request in the cleanup, which can
disconnect the channel of a timestamp request (see `AddReceiverAssumption`; idealisation I1). That
drop can panic, so a taken lock gives `()` and the transition only in runs in which it returns
(`obs.dropsReq`).
Intent: enforcements.rs:151-157, 735-741.
Domain: every map whose counter is not zero, runs on a lock that is taken, poisoned or fails,
requests with at most `isize::MAX` strong references at every time during the call, runs in which
the drops of the requests that the cleanup releases return; call sites: enforcements.rs:740. -/
def AddReceiverContract (obs : AddReceiverObs) : Prop :=
  AddReceiverAssumption obs enforcements.TokenReceiverMap.add_receiver

/-- Outcome of one `Sender::send` attempt on the timestamp-worker channel (enforcements.rs:243):
`queued val` when the receiver is present and `val` (either a `TimeStampToken` or the secure-clock
error) is queued onto the channel; `discarded val` when `Sender::send` reports disconnection and
`val` is returned in `SendError` and dropped. -/
inductive TimestampDelivery where
  | queued (val : TsResult)
  | discarded (val : TsResult)

/-- Observation of the timestamp-worker channel at one `Sender::send` call (enforcements.rs:243):
`receiverOpen sender r` records whether the channel's receiver is still present at the send, and
`attempts sender r` lists the delivery attempts made on `sender` for `r`. -/
structure TimestampSendObs where
  /-- Whether the channel receiver is still open at this `Sender::send` call. -/
  receiverOpen : Sender TsResult → TsResult → Bool
  /-- Delivery attempts performed on `sender` for payload `r`. -/
  attempts : Sender TsResult → TsResult → List TimestampDelivery

/-- Assumption about `std::sync::mpsc::Sender::send` for the timestamp-worker channel
(enforcements.rs:243): every returning send makes exactly one attempt carrying the exact input
`r : TsResult` (token or secure-clock error). When the receiver is open, `send` returns `Ok ()`
and queues `r` onto the channel (`[.queued r]`); when the receiver has hung up, `send` returns
`Err r` (preserving the exact `SendError` payload `r`, Extraction/Keystore2.lean:2204) and marks
`r` discarded (`[.discarded r]`). Callers obtain the returning `send` call by inverting the
returning worker invocation rather than assuming `send = ok ...` independently.
Domain: returning `Sender::send` calls on the timestamp-worker channel; call sites:
enforcements.rs:243. -/
def TimestampSendAssumption (obs : TimestampSendObs)
    (send : Sender TsResult → TsResult →
      Result (core.result.Result Unit (SendError TsResult))) : Prop :=
  ∀ sender r res, send sender r = ok res →
    (obs.receiverOpen sender r = true → res = .Ok () ∧ obs.attempts sender r = [.queued r]) ∧
    (obs.receiverOpen sender r = false → res = .Err r ∧ obs.attempts sender r = [.discarded r])

/-- Closed instance of `TimestampSendAssumption` at `std::sync::mpsc::Sender::send` for
`TsResult` (record `ks2-ext-std-sync-mpsc-sender-send`).
Domain: returning `Sender::send` calls on the timestamp-worker channel; call sites:
enforcements.rs:243. -/
def TimestampSendSpec (obs : TimestampSendObs) : Prop :=
  TimestampSendAssumption obs (Sender.send (T := TsResult))

/-- The selected result of the first usage-limit attempt (database.rs:2306-2335). -/
inductive UsageCountBranch where
  | noLimit | exhausted | remaining | lastUse
  | failed (root : ErrRoot)
  | retry | other

/-- One stored SQLite `data` cell of a `USAGE_COUNT_LIMIT` parameter row
(database.rs:1125-1133, 2320-2326): `int n` for an INTEGER storage-class cell carrying the
64-bit signed value `n`, `null` for SQL `NULL`, and `other` for any other storage class
(REAL, TEXT, BLOB). -/
inductive SqlUsageCell where
  | int (n : Int)
  | null
  | other
deriving DecidableEq, Inhabited

/-- Signed 32-bit two's-complement value stored in SQLite for a KeyMint `UINT` (`u32`)
(key_parameter.rs:912-915, Tag.aidl:60-62). -/
def signedOfU32 (u : Std.U32) : Int :=
  if u.val < 2 ^ 31 then (u.val : Int) else (u.val : Int) - 2 ^ 32

/-- Actual SQLite `UPDATE ... SET data = data - 1 WHERE ... AND data > 0` effect on a single
row (database.rs:2320-2326): every positive INTEGER decreases by one, every non-positive
INTEGER stays unchanged, `NULL` stays `NULL`, and other storage classes are unconstrained. -/
def SqlUsageSignedStep : SqlUsageCell → SqlUsageCell → Prop
  | .int n, .int m => m = if n > 0 then n - 1 else n
  | .null, .null => True
  | .other, _ => True
  | _, _ => False

/-- Intended unsigned decrement on a single stored SQLite `data` cell: any 32-bit INTEGER cell
carrying a nonzero `u32` bit pattern `u` decrements its unsigned allowance by one and stores
the resulting 32-bit signed bit pattern (`signedOfU32 (u - 1)`), while `0` and `NULL` remain
unchanged. -/
def SqlUsageUnsignedStep : SqlUsageCell → SqlUsageCell → Prop
  | .int n, .int m =>
      (∀ u : Std.U32, signedOfU32 u = n → u.val ≠ 0 →
        m = signedOfU32 (Std.U32.ofNatCore (u.val - 1) (by scalar_tac))) ∧
      (n = 0 → m = 0)
  | .null, .null => True
  | .other, _ => True
  | _, _ => False

/-- The nonzero KeyMint UINT count selected by the transaction. When all matching parameter
rows decode as counts, `rows` lists them in stable row-ID order. `deleted` is the number of
keyentry rows removed on last use (database.rs:2462-2464). `sqlRows` lists every matching row's
SQLite storage cell in row-ID order, coherent with `selected` and `rows`, including in mixed-type
groups. -/
structure UsageCountCommit where
  /-- Nonzero KeyMint `UINT` usage count selected by the transaction. -/
  selected : Std.U32
  nonzero : selected.val ≠ 0
  /-- Decoded counts of all matching parameter rows in row-ID order, if every row decodes. -/
  rows : Option (List Std.U32)
  member : ∀ values, rows = some values → selected ∈ values
  /-- Number of `keyentry` rows removed when the key reaches its last use. -/
  deleted : Nat
  /-- All matching rows in row-ID order, one cell per row even when storage classes are mixed. -/
  sqlRows : List SqlUsageCell
  selectedInSql : .int (signedOfU32 selected) ∈ sqlRows
  rowsCoherent : ∀ values, rows = some values →
    sqlRows = values.map fun v => .int (signedOfU32 v)

/-- Outcome of the first transaction attempt of `check_and_update_key_usage_count`. -/
inductive UsageCountAttempt where
  | noLimit | exhausted
  | committed (input : UsageCountCommit)
  | failed (root : ErrRoot)
  | retry | other

/-- Maps a detailed `UsageCountAttempt` to its coarse `UsageCountBranch` classification. -/
def UsageCountAttempt.branch : UsageCountAttempt → UsageCountBranch
  | .noLimit => .noLimit
  | .exhausted => .exhausted
  | .committed input => if input.selected.val = 1 then .lastUse else .remaining
  | .failed c => .failed c
  | .retry => .retry
  | .other => .other

/-- For this key, `remaining` observes the count on the selected row after commit. `rows`
observes all matching counts when they decode. The flags record keyentry removal, orphaning
of its blobs, and invocation of the collector's notification method in this commit. `sqlRows`
lists every matching row's SQLite storage cell in row-ID order after commit. -/
structure UsageCountEffects where
  /-- Remaining usage count on the selected row after commit, or `none` if removed. -/
  remaining : Option Nat
  /-- Decoded counts of all matching rows after commit, if all decode. -/
  rows : Option (List Nat)
  /-- Whether the key's `keyentry` row was removed during this commit. -/
  keyRemoved : Bool
  /-- Whether the key's blobs were marked orphaned during this commit. -/
  markedBlobsOrphaned : Bool
  /-- Whether the garbage collector was notified during this commit. -/
  notifiedGc : Bool
  /-- All matching rows after commit, in row-ID order. -/
  sqlRows : List SqlUsageCell
deriving Inhabited

/-- Removal, blob-orphaning, and GC-notification facts shared by both the implementation contract
and the intended unsigned-accounting specification, independently of the SQL update rule. -/
def UsageCommitRemoval (input : UsageCountCommit) (hasGc : Bool) (out : UsageCountEffects) : Prop :=
  if input.selected.val = 1 then
    out.remaining = none ∧ out.rows = some [] ∧ out.keyRemoved = decide (0 < input.deleted) ∧
      out.markedBlobsOrphaned = true ∧ out.notifiedGc = (decide (0 < input.deleted) && hasGc) ∧
      out.sqlRows = []
  else out.keyRemoved = false ∧ out.markedBlobsOrphaned = false ∧ out.notifiedGc = false

/-- Actual Rust implementation effect after a successful transaction on the keystore schema:
shared removal/notification facts plus the signed SQLite
`UPDATE ... SET data = data - 1 WHERE data > 0` step on every matching row, including INTEGER rows
in mixed-type groups. -/
def UsageCommitLifecycle (input : UsageCountCommit) (hasGc : Bool) (out : UsageCountEffects) :
    Prop :=
  UsageCommitRemoval input hasGc out ∧
    (input.selected.val ≠ 1 → List.Forall₂ SqlUsageSignedStep input.sqlRows out.sqlRows)

/-- Intended unsigned usage-count accounting: shares removal and notification facts without
imposing the signed SQL update, and requires a coherent unsigned decrement of the allowance
(both in the logical `remaining`/`rows` observations and in the stored `sqlRows` bit patterns).
Intent: Tag.aidl:61, database.rs:2299-2302, enforcements.rs:316-319. -/
def UsageCommitAccounted (input : UsageCountCommit) (hasGc : Bool) (out : UsageCountEffects) :
    Prop :=
  UsageCommitRemoval input hasGc out ∧
    (input.selected.val ≠ 1 →
      out.remaining = some (input.selected.val - 1) ∧
      List.Forall₂ SqlUsageUnsignedStep input.sqlRows out.sqlRows ∧
      ∀ values, input.rows = some values →
        out.rows = some (values.map fun v => v.val - 1) ∧
        out.sqlRows = values.map fun v =>
          .int (signedOfU32 (Std.U32.ofNatCore (v.val - 1) (by scalar_tac))))

/-- The first attempt is read from the initial database. Effects are read independently from the
returned database at commit. -/
structure UsageCountObservation (DB : Type) where
  /-- First transaction attempt observed on the pre-call database for a key ID. -/
  first : DB → Std.I64 → UsageCountAttempt
  /-- Post-commit row and lifecycle effects observed on the returned database for a key ID. -/
  effects : DB → Std.I64 → UsageCountEffects

/-- The faithful database observation of `KeystoreDB::check_and_update_key_usage_count` on
`database.KeystoreDB` (reading the pre-call transaction attempt from the input database and the
post-call row and lifecycle effects from the returned database independently of whether the SQL
update is signed or unsigned, idealisation I3). -/
noncomputable opaque usageCountObservation : UsageCountObservation database.KeystoreDB :=
  Classical.choice ⟨⟨fun _ _ => .noLimit, fun _ _ => default⟩⟩

/-- `tables` observes the standard intact keystore tables with their ordinary SQL semantics.
`stock` observes the connection configuration described by `KeystoreConn`. -/
def UsageStore (stock tables : rusqlite.Connection → Prop) (db : database.KeystoreDB) : Prop :=
  DatabaseKeystoreDb.KeystoreConn stock db.conn ∧ tables db.conn

open ErrorCode.ErrorCode in
/-- Unproved assumption about keystore2 code: `KeystoreDB::check_and_update_key_usage_count`.
A returning final attempt reports success or the walked error of its transaction. A commit
on the keystore schema also determines key removal and the notification decision.
Intent: database.rs:2299-2336, 1609-1615 and database/tests.rs:736, 759.
Domain: returning final attempts, with ordinary keystore tables for the commit effects;
call sites: enforcements.rs:326. -/
def CheckAndUpdateKeyUsageCountAssumption {DB Err : Type}
    (run : UsageCountObservation DB) (standard : DB → Prop) (hasGc : DB → Bool)
    (walks : Err → Prop) (root : Err → ErrRoot)
    (f : DB → Std.I64 → Result ((core.result.Result Unit Err) × DB)) : Prop :=
  ∀ db key_id r db', f db key_id = ok (r, db') →
    (((run.first db key_id).branch = .noLimit ∨ (run.first db key_id).branch = .exhausted) →
      ∃ e, r = .Err e ∧ walks e ∧ root e = ErrRoot.ks (error.Error.Km INVALID_KEY_BLOB)) ∧
    (((run.first db key_id).branch = .remaining ∨ (run.first db key_id).branch = .lastUse) →
      r = .Ok ()) ∧
    (∀ c, (run.first db key_id).branch = .failed c → ∃ e, r = .Err e ∧ walks e ∧ root e = c) ∧
    (∀ input, standard db → run.first db key_id = .committed input →
      UsageCommitLifecycle input (hasGc db) (run.effects db' key_id))

/-- Unproved assumption about keystore2 code: `KeystoreDB::check_and_update_key_usage_count`
(record `ks2-ext-database-keystoredb-check-and-update-key-usage-count`).
Intent: database.rs:2299-2336, 1609-1615 and database/tests.rs:736, 759.
Domain: returning final attempts and stable error walks, with ordinary keystore tables for
the commit effects; call sites: enforcements.rs:326. -/
def CheckAndUpdateKeyUsageCountContract (run : UsageCountObservation database.KeystoreDB)
    (stock tables : rusqlite.Connection → Prop) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot) : Prop :=
  CheckAndUpdateKeyUsageCountAssumption run (UsageStore stock tables) (fun db => db.gc.isSome)
    walks root database.KeystoreDB.check_and_update_key_usage_count

/-! ## A `context` call that keeps a cause chain that can be walked -/

/-- The shape of an assumption about a `context` call on a `Result` that holds an error, over the
observations `walksE` and `walks` of the errors whose cause chain can be walked: an `Err x` whose
cause chain can be walked becomes an `Err e` whose cause chain can be walked. It is stated
together with `ExternalsMore.WalkedContextAssumption` at the same call, which gives the root cause
of `e`. Source: anyhow 1.0.102 (see `AnyStrCtxKeepsWalkSpec`).
Domain: errors whose cause chain can be walked, at the closed instance `AnyStrCtxKeepsWalkSpec`;
call sites: enforcements.rs:327. -/
def CtxKeepsWalkAssumption {T E Err C : Type} (walksE : E → Prop) (walks : Err → Prop)
    (context : core.result.Result T E → C → Result (core.result.Result T Err)) : Prop :=
  ∀ x c e, walksE x → context (.Err x) c = ok (.Err e) → walks e

open core.result.Result.Insts.AnyhowContext in
/-- Assumption about an external function: a call `r.context(s)` with a `&str` message on a result
that holds an `anyhow::Error` and a `T` keeps a cause chain that can be walked
(`CtxKeepsWalkAssumption` at the extracted `context`; record
`ks2-ext-core-result-result-insts-anyhowcontext-context`). Source: anyhow 1.0.102: the context of an
`anyhow::Error` is `Error::context` (`src/context.rs` 32-39), which wraps the error in a
`ContextError` (`src/error.rs` 357-364) whose `source` is the wrapped error (`src/context.rs`
152-158), so the cause chain of the new error is the context followed by the cause chain of the
old one, and its walk returns when that of the old one does. The site is the call in the closure
of `AuthInfo::after_finish`, where statements take it with `ExternalsMore.AnyWalkedStrCtxSpec`.
Domain: `anyhow::Error` inputs whose cause chain can be walked, a `&str` context, every `T`;
call sites: enforcements.rs:327. -/
abbrev AnyStrCtxKeepsWalkSpec (walks : anyhow.Error → Prop) (T : Type) : Prop :=
  CtxKeepsWalkAssumption walks walks
    (context (T := T) anyhow.Error.Insts.AnyhowContextExtStdError
      (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay))

/-- For a found token: the `context` call returns and `get_timestamp_token` returns. -/
def AuthTokenTimestampContract (root : anyhow.Error → ErrRoot) (challenge : utils.Challenge) :
    Prop :=
  KsStringCtxAssumption root TimeStamp ∧ ∃ r, enforcements.get_timestamp_token challenge = ok r

/-- For no token: the contexts and the constant of the `NO_AUTH_TOKEN_FOUND` error return. -/
def NoAuthTokenErrorContract (root : anyhow.Error → ErrRoot)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) : Prop :=
  AuthzStringCtxAssumption root (AuthToken × TimeStamp) ∧
    AuthzDetailCtxAssumption detail (AuthToken × TimeStamp) ∧ NoAuthTokenFoundSpec

/-- `result` pairs the token of `e` with the timestamp token, or has the root of its error. -/
def AuthTokenWithTimestamp (root : anyhow.Error → ErrRoot) (challenge : utils.Challenge)
    (e : database.AuthTokenEntry)
    (result : core.result.Result (AuthToken × TimeStamp) anyhow.Error) : Prop :=
  (∀ tst, enforcements.get_timestamp_token challenge = ok (.Ok tst) →
    result = .Ok (e.auth_token, tst)) ∧
  (∀ te, enforcements.get_timestamp_token challenge = ok (.Err te) →
    ∃ e', result = .Err e' ∧ root e' = ErrRoot.ks te)

/-- `result` is the error `NO_AUTH_TOKEN_FOUND` (`authorization` code 1, class `other`). -/
def NoMatchingAuthToken (root : anyhow.Error → ErrRoot)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (result : core.result.Result (AuthToken × TimeStamp) anyhow.Error) : Prop :=
  ∃ e, result = .Err e ∧ root e = ErrRoot.other ∧ detail e = .authz (authorization.Error.Rc 1#i32)

end Keystore2Verify.Enforcements
