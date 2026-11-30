import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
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

/-! `Enforcements::find_auth_token` runs a closure on the thread-local database through
`LocalKey::with`: it borrows the database cell and searches the per-boot token set with the
predicate (`find_auth_token_entry`). Each statement observes one search (one read of the token set,
idealisation I3). The three predicates that keystore2 passes are stated below; with the contract for
the search (`FindAuthTokenEntryContract`) they say which entry a search returns. -/

/-- conditional: for one of the predicates that keystore2 passes (`AuthTokenPredicate`), when the
thread's database is the cell `c`, `find_auth_token` returns what its closure returns on `c`
(`find_auth_token_closure_search`). Hypotheses: the outcome of `globals::DB` (it returns `lk`) and
the assumption about `LocalKey::with` (`DbWithSpec`) with `cell lk = some c`.
Intent: enforcements.rs:657-662 (the search runs on the thread-local database). -/
theorem find_auth_token_with {F : Type}
    (hfn : Fn F database.AuthTokenEntry Bool) (hp : AuthTokenPredicate hfn) (p : F)
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (hdb : globals.DB = ok lk) (hcell : cell lk = some c) :
    enforcements.Enforcements.find_auth_token hfn p = (findOnce hfn).call_once p c := by
  sorry

/-- conditional: for one of the predicates that keystore2 passes, when the access to the thread's
database panics (`cell lk = none`: its initialiser panics, globals.rs:68-91), `find_auth_token`
panics, before any search. Hypotheses: the outcome of `globals::DB` and the assumption about
`LocalKey::with` (`DbWithSpec`).
Intent: the initialiser of `DB` panics when the database cannot be opened or cleaned up
(globals.rs:69, 77, 85), and `LocalKey::with` passes the panic on. -/
theorem find_auth_token_tls_panics {F : Type}
    (hfn : Fn F database.AuthTokenEntry Bool) (hp : AuthTokenPredicate hfn) (p : F)
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : LocalKey (core.cell.RefCell database.KeystoreDB))
    (hdb : globals.DB = ok lk) (hcell : cell lk = none) :
    enforcements.Enforcements.find_auth_token hfn p = fail Error.panic := by
  sorry

/-- boundary(Arc::deref): the statement pins the per-boot state `pd` behind the shared `Arc` of the
database `kd` (the model shows no contents of an `Arc`); the token set in it is process-wide state
that the statement reads through `tokens` (one read, idealisation I3).
conditional: when the closure of `find_auth_token` returns `o` on the database cell `c`, `o` is
`None` exactly when the predicate is false on every token of the per-boot token set, and
`Some x` only for a matching token `x` such that no matching token was received later. Hypotheses:
the outcomes of `RefCell::borrow` on `c` and of `deref` of the borrow (`kd`), of the `Arc` deref of
the per-boot database of `kd` (`pd`); the contract for `find_auth_token_entry`
(`FindAuthTokenEntryContract`, with the observation `tokens` of the token set); and the outcome
`o` of the closure.
Intent: the doc comment database/perboot.rs:88-89 and the test
`find_auth_token_entry_returns_latest` (database/tests.rs:2522-2555). -/
theorem find_auth_token_closure_search {F : Type}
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
        y.time_received.val ≤ x.time_received.val := by
  sorry

/-- conditional: when the read lock of the per-boot token set is poisoned, the closure of
`find_auth_token` panics (`unwrap`, database/perboot.rs:94). Hypotheses: as
`find_auth_token_closure_search`, with the outcome of `RwLock::read` on the token set being a
poison error, instead of the outcome of the closure.
Intent: database/perboot.rs:94 (`read().unwrap()`). -/
theorem find_auth_token_closure_poisoned {F : Type}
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
    (findOnce hfn).call_once p c = fail Error.panic := by
  sorry

/-- conditional: the closure of `find_auth_token` panics when the database cell `c` is mutably
borrowed (`RefCell::borrow` panics with `BorrowError`, enforcements.rs:661); this happens only if
the search runs inside a mutable borrow of the same cell on this thread. Hypothesis: the outcome of
`borrow` on `c`.
Intent: `RefCell::borrow` panics on a cell that is mutably borrowed (core/src/cell.rs). -/
theorem find_auth_token_closure_borrow_panics {F : Type}
    (hfn : Fn F database.AuthTokenEntry Bool) (p : F)
    (c : core.cell.RefCell database.KeystoreDB)
    (hb : core.cell.RefCell.borrow c = fail Error.panic) :
    (findOnce hfn).call_once p c = fail Error.panic := by
  sorry

/-- exact: the predicate of the search by challenge of `get_auth_tokens` (enforcements.rs:799-801)
holds for an entry exactly when the token of the entry has the challenge `ch` and `satisfies` the
secure user ids `v` with the authenticator type `t` (`auth_token_entry_satisfies`).
Intent: enforcements.rs:799-801. -/
theorem get_auth_tokens_by_challenge_predicate (ch : utils.Challenge)
    (v : alloc.vec.Vec utils.SecureUserId) (t : AuthType) (x : database.AuthTokenEntry) :
    byChallenge.call (ch, v, t) x =
      if ch = x.auth_token.challenge then
        database.AuthTokenEntry.satisfies x (alloc.vec.Vec.deref v) t
      else ok false := by
  sorry

/-- exact: the predicate of the search by age of `get_auth_tokens` (enforcements.rs:809-816) holds
for an entry exactly when its age `now - time_received` does not overflow, is below `max_age`, and
the token `satisfies` the secure user ids `v` with the authenticator type `t`.
Intent: enforcements.rs:809-816; the doc comment of `get_auth_tokens`, enforcements.rs:780-788. -/
theorem get_auth_tokens_by_age_predicate (now : database.BootTime) (max_age : Std.I64)
    (v : alloc.vec.Vec utils.SecureUserId) (t : AuthType) (x : database.AuthTokenEntry) :
    byAge.call (now, max_age, v, t) x =
      match I64.checked_sub now x.time_received with
      | some age =>
        if age < max_age then database.AuthTokenEntry.satisfies x (alloc.vec.Vec.deref v) t
        else ok false
      | none => ok false := by
  sorry

/-- exact: the predicate of `get_last_auth_time` (enforcements.rs:846) holds for an entry exactly
when the token `satisfies` the one secure user id `sid` with the authenticator type `t`.
Intent: enforcements.rs:846. -/
theorem get_last_auth_time_predicate (sid : utils.SecureUserId) (t : AuthType)
    (x : database.AuthTokenEntry) :
    lastAuthPredicate.call (sid, t) x =
      database.AuthTokenEntry.satisfies x (Array.to_slice (Array.make 1#usize [sid])) t := by
  sorry
