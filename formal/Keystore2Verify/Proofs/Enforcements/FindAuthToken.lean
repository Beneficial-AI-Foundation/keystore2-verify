/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-! `Enforcements::find_auth_token` runs a closure on the thread-local database through
`LocalKey::with`: it borrows the database cell and searches the per-boot token set with the
predicate (`find_auth_token_entry`). Each statement observes one search (one read of the token set,
idealisation I3). The three predicates that keystore2 passes are stated below; with the contract for
the search (`FindAuthTokenEntryContract`) they say which entry a search returns. -/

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
  simp only [enforcements.Enforcements.find_auth_token, hdb, bind_ok]
  cases hp
  · exact (hwith.2.1 lk p).2 c hcell
  · exact (hwith.2.2.1 lk p).2 c hcell
  · exact (hwith.2.2.2.1 lk p).2 c hcell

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
  simp only [enforcements.Enforcements.find_auth_token, hdb, bind_ok]
  cases hp
  · exact (hwith.2.1 lk p).1 hcell
  · exact (hwith.2.2.1 lk p).1 hcell
  · exact (hwith.2.2.2.1 lk p).1 hcell

/-- boundary(Arc::deref, PerbootDB::find_auth_token_entry): the statement pins the per-boot state
`pd` behind the shared `Arc` of the database `kd` (the model shows no contents of an `Arc`); the
token set in it is process-wide state that the statement reads through `tokens` (one read,
idealisation I3). `PerbootDB::find_auth_token_entry` is left opaque by extraction, so the search
property below (`None` vs. newest matching `Some x`) comes directly from its contract
(`FindAuthTokenEntryContract tokens`), while the extracted closure proves only the
`RefCell::borrow`, `Ref::deref`, and `Arc::deref` plumbing.
conditional: when the predicate returns a `Bool` on every token of the per-boot token set, the
closure of `find_auth_token` returns some `o` on the database cell `c`; `o` is `None` exactly when
the predicate is false on every token of the per-boot token set, and `Some x` only for a matching
token `x` such that no matching token was received later. Hypotheses: the outcomes of
`RefCell::borrow` on `c` and of `deref` of the borrow (`kd`), of the `Arc` deref of the per-boot
database of `kd` (`pd`); the contract for opaque `PerbootDB::find_auth_token_entry`
(`FindAuthTokenEntryContract tokens`, with the observation `tokens` of the token set); and the
predicate returns a `Bool` on every token of `tokens pd`.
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
    (htot : ∀ x ∈ tokens pd, ∃ b, hfn.call p x = ok b) :
    ∃ o, (findOnce hfn).call_once p c = ok o ∧
      (o = none ↔ ∀ x ∈ tokens pd, hfn.call p x = ok false) ∧
      ∀ x, o = some x → x ∈ tokens pd ∧ hfn.call p x = ok true ∧
        ∀ y ∈ tokens pd, hfn.call p y = ok true →
          y.time_received.val ≤ x.time_received.val := by
  have ⟨htot_find, hspec_find, _⟩ := hfind F hfn hp
  obtain ⟨o, ho⟩ := htot_find pd p htot
  refine ⟨o, ?_, hspec_find pd p o ho⟩
  open enforcements.Enforcements.find_auth_token.closure.Insts in
  simp [CoreOpsFunctionFnOnceTupleShared0RefCellKeystoreDBOptionAuthTokenEntry.call_once,
    hb, hd, database.KeystoreDB.find_auth_token_entry, hpd, ho]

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
  open enforcements.Enforcements.find_auth_token.closure.Insts in
  simp [CoreOpsFunctionFnOnceTupleShared0RefCellKeystoreDBOptionAuthTokenEntry.call_once, hb]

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
  open enforcements.Enforcements.get_auth_tokens.closure.Insts in
  simp [CoreOpsFunctionFnTupleShared3AuthTokenEntryBool.call,
    database.AuthTokenEntry.challenge, utils.Challenge.Insts.CoreCmpPartialEqChallenge.eq]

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
  open enforcements.Enforcements.get_auth_tokens.closure_1.Insts in
  simp only [CoreOpsFunctionFnTupleShared4AuthTokenEntryBool.call,
    database.AuthTokenEntry.impl.time_received, database.BootTime.checked_sub, bind_ok]
  cases h : I64.checked_sub now x.time_received with
  | none =>
    simp [h, lift, core.option.Option.map, core.option.Option.is_some_and]
  | some age =>
    open enforcements.Enforcements.get_auth_tokens.closure_1.closure.Insts in
    simp [h, lift, core.option.Option.map, core.option.Option.is_some_and,
      CoreOpsFunctionFnOnceTupleBootTimeBool.call_once,
      database.BootTime.milliseconds,
      P.Insts.CoreOpsFunctionFnOnceTupleI64BootTime.call_once,
      database.BootTime.constructor]

/-- exact: the predicate of `get_last_auth_time` (enforcements.rs:846) holds for an entry exactly
when the token `satisfies` the one secure user id `sid` with the authenticator type `t`.
Intent: enforcements.rs:846. -/
theorem get_last_auth_time_predicate (sid : utils.SecureUserId) (t : AuthType)
    (x : database.AuthTokenEntry) :
    lastAuthPredicate.call (sid, t) x =
      database.AuthTokenEntry.satisfies x (Array.to_slice (Array.make 1#usize [sid])) t := by
  open enforcements.Enforcements.get_last_auth_time.closure.Insts in
  simp [CoreOpsFunctionFnTupleShared2AuthTokenEntryBool.call, lift]

end Keystore2Verify.Enforcements

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.ExternalsMore Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Enforcements
open core.ops.function std.thread.local
open find_auth_token.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RefCellKeystoreDBOptionAuthTokenEntry → findOnce
open find_auth_token.closure.Insts
open CoreOpsFunctionFnOnceTupleShared0RefCellKeystoreDBOptionAuthTokenEntry
  renaming call_once → findCallOnce
open core.cell.Ref.Insts.CoreOpsDerefDeref renaming deref → refDeref
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::Enforcements}::find_auth_token`**

boundary(Arc::deref, PerbootDB::find_auth_token_entry): the statement pins the per-boot state
`pd` behind the shared `Arc` of the thread-local database `kd`, and reads the process-wide token
set through `tokens` (one read, idealisation I3). `PerbootDB::find_auth_token_entry` is left opaque
by extraction, so the search result property (`None` vs. newest matching `Some x`) comes directly
from its contract (`FindAuthTokenEntryContract tokens`), while the extracted `find_auth_token` and
its closure prove the `globals::DB`, `LocalKey::with`, `RefCell::borrow`, `Ref::deref`, and
`Arc::deref` plumbing.
For one of the predicates that keystore2 passes (`AuthTokenPredicate hfn`), when `globals::DB`
provides a thread-local database cell `c` whose borrow yields `kd` with per-boot state `pd` and
`p` returns a `Bool` on every entry in `tokens pd`, `find_auth_token hfn p` returns `None` iff
`p` is `false` on every entry in `tokens pd`, and `Some x` only for a matching entry `x ∈ tokens pd`
with maximal `time_received`.
Hypotheses: `AuthTokenPredicate hfn`, `DbWithSpec cell`, outcomes of `globals::DB`, `cell lk`,
`RefCell::borrow`, `Ref::deref`, and `Arc::deref`, `FindAuthTokenEntryContract tokens`, and
totality of `p` on `tokens pd`.
Intent: enforcements.rs:657-662 (searches the thread-local database's per-boot auth token set for
the latest matching entry). -/
@[step]
theorem find_auth_token_spec {F : Type}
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
          y.time_received.val ≤ x.time_received.val ⦄ := by
  unfold find_auth_token
  have hdb_step : globals.DB ⦃ (lk' : LocalKey (core.cell.RefCell database.KeystoreDB)) =>
      lk' = lk ⦄ :=
    Keystore2Verify.SpecStyle.spec_of_ok hdb rfl
  have hw : LocalKey.with (findOnce hfn) lk p = (findOnce hfn).call_once p c := by
    cases hp
    · exact (hwith.2.1 lk p).2 c hcell
    · exact (hwith.2.2.1 lk p).2 c hcell
    · exact (hwith.2.2.2.1 lk p).2 c hcell
  step with hdb_step as ⟨lk', hlk'⟩
  subst hlk'
  rw [hw]
  dsimp only [findOnce]
  unfold findCallOnce
  step with Keystore2Verify.SpecStyle.spec_of_ok hb rfl as ⟨r', hr'⟩
  subst hr'
  step with Keystore2Verify.SpecStyle.spec_of_ok hd rfl as ⟨kd', hkd'⟩
  subst hkd'
  unfold database.KeystoreDB.find_auth_token_entry
  step with Keystore2Verify.SpecStyle.spec_of_ok hpd rfl as ⟨pd', hpd'⟩
  subst hpd'
  have ⟨htot_find, hspec_find, _⟩ := hfind F hfn hp
  obtain ⟨o, ho⟩ := htot_find pd p htot
  exact Keystore2Verify.SpecStyle.spec_of_ok ho (hspec_find pd p o ho)

end keystore2.enforcements.Enforcements
