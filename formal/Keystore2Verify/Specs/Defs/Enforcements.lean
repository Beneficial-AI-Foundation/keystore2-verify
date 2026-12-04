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
  ResultContextLaw (fun x => ErrRoot.ks x) root
    (context (T := T) (StdBlanket KsErrorError) StringDisplay)

open core.result.Result.Insts.AnyhowContext in
/-- A call `Err(authorization_error).context(format!(..))` on a result that holds a `T`. The class
of the root cause is `other`: `ErrRoot` (in `Externals.lean`) has no constructor for
`authorization::Error`, and none can be added here, so the class stays `other`.
Domain: every `authorization::Error` (no variant has a source, authorization.rs) and every `String`
context, every `T`;
call sites: all translated uses (not restricted). -/
abbrev AuthzStringCtxAssumption (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ResultContextLaw (fun _ => ErrRoot.other) root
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
/-- Assumption about an external constant: `ResponseCode::NO_AUTH_TOKEN_FOUND` of
`android.security.authorization` (record
`ks2-ext-android-security-authorization-aidl-android-security-authorization-responsecode-responsecode-no-auth-token-found`)
is 1. Source: keystore2/aidl/android/security/authorization/ResponseCode.aidl:26.
Domain: the constant; call sites: enforcements.rs:821, 825. -/
def NoAuthTokenFoundSpec : Prop := ExternalsMore.AidlConstAssumption NO_AUTH_TOKEN_FOUND 1#i32

open core.result.Result.Insts.AnyhowContext in
open ErrorCode.ErrorCode in
/-- Assumption about an external constant: `ErrorCode::KEY_USER_NOT_AUTHENTICATED` of KeyMint
(record
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-errorcode-errorcode-key-user-not-authenticated`)
is -26. It is `ExternalsMore.AidlConstAssumption` at the extracted symbol. Source: ErrorCode.aidl
(fvs-harness/aidl/android_hardware_security_keymint/src/lib.rs:140).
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
  ResultContextLaw (fun _ => ErrRoot.other) root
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

/-- The requests of the receiver `r` and of the receivers stored in the map `mp` have at most
`isize::MAX` strong references at every time of a call, with the observations `stored`
(`stored mp v`: the receiver `v` is a value of the map `mp`) and `peak` (`peak w`: the largest
number of strong references that the request behind the weak reference `w` has at any time during
the call, 0 when the request is gone for the whole call). These are the weak references that the
cleanup of `add_receiver` upgrades (`is_obsolete`, enforcements.rs:212-214). `Weak::upgrade` loads
the count and retries its compare-exchange while another thread changes the count, and panics with
"Arc counter overflow" on every count that it loads above `isize::MAX` (`MAX_REFCOUNT` and
`checked_increment`, alloc/src/sync.rs:56-64, 3436-3466; the retry loop of `try_update`,
core/src/sync/atomic.rs:3797-3811). So the bound is on every count during the call, not on one
read: another thread can clone the `Arc` between the load and the compare-exchange. -/
def RequestCountsBounded (stored : ChallengeMap → enforcements.TokenReceiver → Prop)
    (peak : alloc.sync.Weak enforcements.AuthRequest alloc.alloc.Global → Nat)
    (mp : ChallengeMap) (r : enforcements.TokenReceiver) : Prop :=
  ∀ v, (v = r ∨ stored mp v) → (peak v.req : Int) ≤ Std.Isize.max

/-- Unproved assumption about keystore2 code: `TokenReceiverMap::add_receiver`
(enforcements.rs:189-200), over the observation `held` of the map and the cleanup counter in the
mutex of the map when the call locks it (one read, idealisation I3), the observation `stored` of
`RequestCountsBounded`, the observation `strong` of the call (`strong m c r w`: the largest number
of strong references that the request behind `w` has at any time during the call `add m c r`, the
`peak` of `RequestCountsBounded`), the observation `dropsReq` of the call (`dropsReq m c r`: every
request whose last strong reference the cleanup of the call `add m c r` releases is dropped and
that drop returns) and the function `add`:
* when the lock is poisoned, the call panics (`unwrap`, enforcements.rs:190);
* when the lock fails with `er` (a panic of `Mutex::lock`), the call fails with `er`;
* when the lock is taken, the counter is not zero, the requests of the new receiver and of the
  stored ones have at most `isize::MAX` strong references at every time during the call, and the
  drops of the requests that the cleanup releases return (`dropsReq m c r`), the call returns
  `()`.
In keystore2 the counter is never zero there: it starts at 26 (`CLEANUP_PERIOD + 1`,
enforcements.rs:164) and is set back to 26 when it reaches zero (enforcements.rs:194-198), so the
premise only leaves out the `u8` underflow of a zero counter. The cleanup upgrades the weak
reference of each receiver in the map; a request whose strong count is above `isize::MAX` at a
load of the upgrade (which safe Rust reaches only by leaking clones with `mem::forget`) makes that
upgrade panic, also when another thread clones the `Arc` while the upgrade runs. That run, in which
a concurrent clone overflows the count, is not stated: it is a resource limit, which the model
treats as it treats allocation failure (idealisation I5); keystore2 leaks no clone of a request.
Inserting into the map, removing the obsolete receivers and shrinking the map can allocate
(idealisation I5); dropping a replaced or obsolete receiver frees a weak reference and a vector and
runs no code that can panic.
dropped effect: the cleanup upgrades the weak reference of each stored receiver and drops the
upgraded `Arc` at once (`is_obsolete`, enforcements.rs:212-214); when the operation that held the
other strong reference of a request drops it in between, this drop is the last one and drops the
request: for a timestamp request it drops the receiver of its channel, which disconnects the
channel (enforcements.rs:54-81; `Drop` of `std::sync::mpsc::Receiver`). The translation runs no
destructor (idealisation I1). Such a drop need not return: the disconnect of a rendezvous channel
(`sync_channel(0)`, whose receiver has the same Rust type) unwraps the channel's internal lock and
panics when that lock is poisoned (std/src/sync/mpmc/zero.rs:283-295), and the call unwinds. So
the clause for a taken lock is stated only for runs in which these drops return (`dropsReq`); the
timestamp requests that keystore2 builds use an unbounded `mpsc::channel()`
(enforcements.rs:256-275).
dropped write: the new state is not stated: the receiver inserted at the challenge (replacing an
older one), the counter decremented, and every 26th call the obsolete receivers removed and the
counter reset are writes through the mutex guard that the translation discards (idealisation I2).
Intent: the doc comment of the map, enforcements.rs:151-157; the caller
`register_op_auth_receiver`, enforcements.rs:735-741 (doc comment).
Domain: every map whose counter is not zero, every challenge and receiver, runs on a lock that is
taken, poisoned or fails, requests with at most `isize::MAX` strong references at every time during
the call, runs in which the drops of the requests that the cleanup releases return; call sites:
enforcements.rs:740. -/
def AddReceiverAssumption
    (held : std.sync.poison.mutex.Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (stored : ChallengeMap → enforcements.TokenReceiver → Prop)
    (strong : enforcements.TokenReceiverMap → utils.Challenge → enforcements.TokenReceiver →
      alloc.sync.Weak enforcements.AuthRequest alloc.alloc.Global → Nat)
    (dropsReq : enforcements.TokenReceiverMap → utils.Challenge → enforcements.TokenReceiver →
      Prop)
    (add : enforcements.TokenReceiverMap → utils.Challenge → enforcements.TokenReceiver →
      Result Unit) : Prop :=
  ∀ m c r,
    (∀ pe, std.sync.poison.mutex.Mutex.lock m.map_and_cleanup_counter = ok (.Err pe) →
      add m c r = fail .panic) ∧
    (∀ er, std.sync.poison.mutex.Mutex.lock m.map_and_cleanup_counter = fail er →
      add m c r = fail er) ∧
    (∀ g, std.sync.poison.mutex.Mutex.lock m.map_and_cleanup_counter = ok (.Ok g) →
      (held m.map_and_cleanup_counter).2 ≠ 0#u8 →
      RequestCountsBounded stored (strong m c r) (held m.map_and_cleanup_counter).1 r →
      dropsReq m c r →
      add m c r = ok ())

/-- Unproved assumption about keystore2 code: `TokenReceiverMap::add_receiver` (record
`ks2-ext-enforcements-tokenreceivermap-add-receiver`), the contract `AddReceiverAssumption` at the
opaque function.
dropped effect: the drop of the last strong reference of a request in the cleanup, which can
disconnect the channel of a timestamp request (see `AddReceiverAssumption`; idealisation I1). That
drop can panic, so a taken lock gives `()` only in runs in which it returns (`dropsReq`).
dropped write: the new map and counter (idealisation I2).
Intent: enforcements.rs:151-157, 735-741.
Domain: every map whose counter is not zero, runs on a lock that is taken, poisoned or fails,
requests with at most `isize::MAX` strong references at every time during the call, runs in which
the drops of the requests that the cleanup releases return; call sites: enforcements.rs:740. -/
def AddReceiverContract
    (held : std.sync.poison.mutex.Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (stored : ChallengeMap → enforcements.TokenReceiver → Prop)
    (strong : enforcements.TokenReceiverMap → utils.Challenge → enforcements.TokenReceiver →
      alloc.sync.Weak enforcements.AuthRequest alloc.alloc.Global → Nat)
    (dropsReq : enforcements.TokenReceiverMap → utils.Challenge → enforcements.TokenReceiver →
      Prop) : Prop :=
  AddReceiverAssumption held stored strong dropsReq enforcements.TokenReceiverMap.add_receiver

/-- The selected result of the first usage-limit attempt (database.rs:2306-2335). -/
inductive UsageCountBranch where
  | noLimit | exhausted | remaining | lastUse
  | failed (root : ErrRoot)
  | retry | other

/-- The nonzero KeyMint UINT count selected by the transaction. When all matching parameter
rows decode as counts, `rows` lists them in stable row-ID order. `deleted` is the number of keyentry
rows removed on last use (database.rs:2462-2464). -/
structure UsageCountCommit where
  selected : Std.U32
  nonzero : selected.val ≠ 0
  rows : Option (List Std.U32)
  member : ∀ values, rows = some values → selected ∈ values
  deleted : Nat
  /-- All matching rows in row-ID order, sampled only when every value has SQLite INTEGER storage class. -/
  sqlRows : Option (List Int)

inductive UsageCountAttempt where
  | noLimit | exhausted
  | committed (input : UsageCountCommit)
  | failed (root : ErrRoot)
  | retry | other

def UsageCountAttempt.branch : UsageCountAttempt → UsageCountBranch
  | .noLimit => .noLimit
  | .exhausted => .exhausted
  | .committed input => if input.selected.val = 1 then .lastUse else .remaining
  | .failed c => .failed c
  | .retry => .retry
  | .other => .other

/-- For this key, `remaining` observes the count on the selected row after commit. `rows`
observes all matching counts when they decode. The flags record keyentry removal, orphaning
of its blobs, and invocation of the collector's notification method in this commit. -/
structure UsageCountEffects where
  remaining : Option Nat
  rows : Option (List Nat)
  keyRemoved : Bool
  markedBlobsOrphaned : Bool
  notifiedGc : Bool
  /-- All matching rows after commit, in row-ID order, with the same INTEGER storage-class requirement. -/
  sqlRows : Option (List Int)

/-- Removal and notification after a successful transaction on the keystore schema. The update law uses a complete all-INTEGER sample. -/
def UsageCommitLifecycle (input : UsageCountCommit) (hasGc : Bool) (out : UsageCountEffects) : Prop :=
  if input.selected.val = 1 then
    out.remaining = none ∧ out.rows = some [] ∧ out.keyRemoved = decide (0 < input.deleted) ∧
      out.markedBlobsOrphaned = true ∧ out.notifiedGc = (decide (0 < input.deleted) && hasGc) ∧
      out.sqlRows = some []
  else out.keyRemoved = false ∧ out.markedBlobsOrphaned = false ∧ out.notifiedGc = false ∧
    ∀ values, input.sqlRows = some values →
      out.sqlRows = some (values.map fun n => if n > 0 then n - 1 else n)

/-- A committed use consumes one unit of the unsigned KeyMint allowance. The row just used
remains observable even when the complete group of parameter values is unavailable.
Intent: Tag.aidl:61, database.rs:2299-2302, enforcements.rs:316-319. -/
def UsageCommitAccounted (input : UsageCountCommit) (hasGc : Bool) (out : UsageCountEffects) : Prop :=
  UsageCommitLifecycle input hasGc out ∧
    (input.selected.val ≠ 1 → out.remaining = some (input.selected.val - 1) ∧
      ∀ values, input.rows = some values → out.rows = some (values.map fun v => v.val - 1))

/-- The first attempt is read from the initial database. Effects are read independently from the
returned database at commit. -/
structure UsageCountObservation (DB : Type) where
  first : DB → Std.I64 → UsageCountAttempt
  effects : DB → Std.I64 → UsageCountEffects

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
of `e`. Source: anyhow 1.0.102 (see `AnyStrCtxKeepsWalkLaw`).
Domain: errors whose cause chain can be walked, at the closed instance `AnyStrCtxKeepsWalkLaw`;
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
of `AuthInfo::after_finish`, where statements take it with `ExternalsMore.AnyWalkedStrCtxLaw`.
Domain: `anyhow::Error` inputs whose cause chain can be walked, a `&str` context, every `T`;
call sites: enforcements.rs:327. -/
abbrev AnyStrCtxKeepsWalkLaw (walks : anyhow.Error → Prop) (T : Type) : Prop :=
  CtxKeepsWalkAssumption walks walks
    (context (T := T) anyhow.Error.Insts.AnyhowContextExtStdError
      (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay))

end Keystore2Verify.Enforcements
