/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.Maintenance
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.Utils.CheckGetAppUidsAffectedBySidPermissions

/-!
# Spec theorems for `Maintenance::get_app_uids_affected_by_sid`

`get_app_uids_affected_by_sid` checks `MANAGE_USERS` and then runs a closure on the thread-local
database that lists the apps of a user whose keys are bound to a secure user id. One spec theorem
gives the outcome of the closure and one the outcome of the method; the panics and the result that
the AIDL method intends are separate statements.

Source: "keystore2/src/maintenance.rs"
-/

namespace keystore2.maintenance.Maintenance.get_app_uids_affected_by_sid.closure.Insts
namespace CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecAppUidError
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Maintenance
open Keystore2Verify.DatabaseKeystoreDb (KeystoreConn)
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut

/-- **Spec theorem for
`keystore2::maintenance::{keystore2::maintenance::Maintenance}::get_app_uids_affected_by_sid::{impl
core::ops::function::FnOnce<(&'_2 core::cell::RefCell<keystore2::database::KeystoreDB>,),
core::result::Result<alloc::vec::Vec<keystore2::utils::AppUid>, anyhow::Error>> for
keystore2::maintenance::{keystore2::maintenance::Maintenance}::get_app_uids_affected_by_sid::
{closure}<'_0, '_1>}::call_once`**

boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: the database part of the result. The closure of `get_app_uids_affected_by_sid` runs
the query on `kd` and returns its result. If the first transaction of the query fails
(`candidates kd user = none`) on a connection of keystore2, the result is an error whose cause
chain can be walked (`walks`) and whose root cause is of class `other` (a `rusqlite` error): the
error that the caller reports as `SYSTEM_ERROR`. The permission check of the method runs before
the closure and does not reach the database: a `checkPermission` reply of `false` gives
`CANNOT_ATTEST_IDS`, and a failed Binder transaction of `checkPermission` gives
`Error::BinderTransaction`, which the caller also reports as `SYSTEM_ERROR`.
With `get_app_uids_affected_by_sid_spec`, the method returns an error of that class. If the first
transaction succeeds with the candidate keys `ks` (at most `usize::MAX`, with distinct ids) on a
connection of keystore2 of the class `sqlOwn` and an intact database file, the result is `Ok uids`,
where `uids` has no duplicates and holds exactly the app uids `u` of the candidates `(id, u)` whose
parameter read succeeded and found `UserSecureID(sid)`, also when the parameter reads of other
candidates fail: the method ignores such an error (database.rs:3097-3118). These are two separate
observations: the pair `(id, u) ∈ ks` is what the first transaction enumerated, and the parameter
read (`bound kd id sid`, `storedBound kd id sid`) is a later read by the id alone. Another
transaction can change the key between them, for example move it to another namespace
(database.rs:1906-1913, which keeps its id, its state and its parameters), so `u` need not own the
key at the parameter read.
When every candidate whose parameter read finds `sid` is still live at that read (`live`), each app
uid `u` in `uids` was enumerated with an id `id` that is live and whose stored parameter rows hold
`UserSecureID(sid)`: `sid` is in the list of secure user ids of the key, so the key may be
invalidated when `sid` is removed. A key can hold several secure user ids, and a match on one of
them does not mean that the key becomes unusable. A key that an alias rebind marks unreferenced
after the first transaction (database.rs:1823-1832) keeps its parameter rows until the garbage
collector removes them (database.rs:2592-2640), and its read can still find `sid`; the raw result
includes that match. A direct `unbind_key` deletes the parameter rows of the key in its own
transaction (database.rs:2461-2470, 2517-2520). Only the final implication about live keys requires
liveness.
The database `kd` behind the borrow of `db` is the one queried; the database that the call returns
and the write-back of the borrow are discarded (idealisation I2).
This is the database part of the result that the AIDL method intends; the intended result, with the
apps whose keys are still in the legacy store, is `get_app_uids_closure_ok` for the closure and
`get_app_uids_affected_by_sid_ok` for the service entry, both open.
Hypotheses: the outcomes of `borrow_mut` on `db` and of `deref_mut` of the borrow (`kd`); the query
returns; the contract for the query (`GetAppUidsAffectedBySidContract`,
with the observations `stock`, `sqlOwn`, `intact`, `candidates`, `bound` and `storedBound`, and
`walks` and `root` of its errors); the connection of `kd` is one of keystore2 (`KeystoreConn`).
Only when the first transaction succeeds with the candidates `ks` (`hks`): the connection of `kd`
is of the class `sqlOwn`, its database file is intact and the candidate rows have distinct ids, at
most `usize::MAX` of them.
Domain: returning calls; the result of a success needs a successful enumeration
(database.rs:3067-3118).
Intent: the doc comment database.rs:3056-3059 (the app uids of the user that have keys
authenticated by the secure user id) and the AIDL doc comment IKeystoreMaintenance.aidl:122-129
(authentication-bound keys may be invalidated; the apps that would be affected when the secure user
id is removed); the comment database.rs:3097-3100 (a failed read of the parameters of one key is
ignored); the test `test_get_list_app_uids_for_sid` (database/tests.rs:2846).
Intent: database.rs:3067-3094 (the error of the first transaction is passed on with `?`); the caller
maintenance.rs:649 maps it with `into_logged_binder` to `SYSTEM_ERROR` (error.rs:277-287). In the
permission check before the closure (maintenance.rs:398, utils.rs:223-240), a `checkPermission`
reply of `false` gives `CANNOT_ATTEST_IDS` (utils.rs:210-215), and a failed Binder transaction gives
`Error::BinderTransaction` (`map_binder_status`, error.rs:203-215), reported as `SYSTEM_ERROR`
(error.rs:265-270). -/
@[step]
theorem call_once_spec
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
      | .Err e => candidates kd user = none ∧ walks e ∧ root e = ErrRoot.other ⦄ := by
  obtain ⟨⟨r, kd'⟩, hq_call, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hcall
  have hq' := hq kd user sid r kd' hq_call
  unfold call_once
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hb
  subst_vars
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hd
  subst_vars
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hq_call
  subst_vars
  cases hc : candidates kd user with
  | none =>
    obtain ⟨e, he, hwr⟩ := hq'.1 hc
    subst he
    obtain ⟨hw, hr⟩ := hwr hconn
    exact ⟨rfl, hw, hr⟩
  | some ks =>
    obtain ⟨hown, hintact, hnodup, hlen⟩ := hks ks hc
    obtain ⟨_, hagree, hok⟩ := hq'.2 ks hc hconn hown hintact
    obtain ⟨uids, huids, huid_nodup, huid_mem⟩ := hok hnodup hlen
    subst huids
    refine ⟨ks, rfl, huid_nodup, huid_mem, ?_⟩
    intro live hlive u hu
    obtain ⟨id, hmem, hbound⟩ := (huid_mem u).mp hu
    exact ⟨id, hmem, hlive id u hmem hbound, (hagree id u true hmem hbound).mp rfl⟩

end CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecAppUidError
end keystore2.maintenance.Maintenance.get_app_uids_affected_by_sid.closure.Insts

namespace keystore2.maintenance.Maintenance
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.SpecStyle
open get_app_uids_affected_by_sid.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecAppUidError → uidsClosure

/-- **Spec theorem for
`keystore2::maintenance::{keystore2::maintenance::Maintenance}::get_app_uids_affected_by_sid`**

boundary(globals::DB, LocalKey::with): when the check passes, the statement pins the outcome `lk`
of `DB` and the outcome of `LocalKey::with` on it; the thread's database and the legacy store that
the closure reads are ambient state (BD-051).
conditional: `get_app_uids_affected_by_sid` checks `MANAGE_USERS` and adds a context to the outcome
of the check. If the check returns an error `x`, the result is an error `e` that is `x` with a
context added (`WithStringContext`) and has the root cause of `x`; in the Rust source the database
is not touched on this path. If the check passes, the method runs its closure on the thread's
database through `LocalKey::with` on the key `DB` and adds a context to its outcome: an `Ok uids` of
`LocalKey::with` is the result, and an error `x` gives an error `e` that is `x` with a context added
and has the root cause of `x` (with `call_once_spec`: of class `other` when the first transaction of
the query fails on a connection of keystore2).
Hypotheses: the permission check returns, and the `context` call after it keeps its result
(`StringCtxKeeps root`: an `Ok` stays the same, an `Err x` gets the root cause of `x`); the
translated wrapper `check_get_app_uids_affected_by_sid_permissions` propagates any error from the
opaque `check_android_permission` helper, including a service lookup or Binder call error
(utils.rs:210-215, 223-241). Only when the check returns `Ok`: `DB` returns, and `LocalKey::with` on
it returns (it does not panic, see `get_app_uids_affected_by_sid_tls_panics` and
`get_app_uids_affected_by_sid_closure_fails`) with a result that the `context` call after it keeps.
`format` and `from_str_nonconst` do not fail.
Walked errors: `StringCtxKeeps root` follows from `AnyWalkedCtxSpec` on an `Ok`, and on an error
whose cause chain is stable and terminates. Under `DbWithSpec`, the outcome of `LocalKey::with` on a
key whose cell is `c` is that of the closure on `c` (`call_once_spec`).
message text not specified (idealisation I6)
Intent: maintenance.rs:395-400 requires `MANAGE_USERS` before querying the database for app UIDs.
Intent: the AIDL doc comment IKeystoreMaintenance.aidl:122-138; the error is passed on with a
context (maintenance.rs:399-400). -/
@[step]
theorem get_app_uids_affected_by_sid_spec (root : anyhow.Error → ErrRoot)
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
            WithStringContext (alloc.vec.Vec utils.AppUid) x e ∧ root e = root x) ⦄ := by
  obtain ⟨r, hr, hperm_keeps⟩ := spec_iff_ok.mp hperm
  obtain ⟨a, ha⟩ := hstr (toStr "keystore2/src/maintenance.rs:398")
  obtain ⟨s, hs⟩ := hfmt a
  cases r with
  | Err x =>
    obtain ⟨e, he, hroot⟩ := hperm_keeps s
    unfold stringCtx at he
    unfold get_app_uids_affected_by_sid
    step with spec_eq_iff_ok.mpr hr
    subst_vars
    step with spec_eq_iff_ok.mpr ha
    subst_vars
    step with spec_eq_iff_ok.mpr hs
    subst_vars
    step
    subst_vars
    step with spec_eq_iff_ok.mpr he
    subst_vars
    unfold core.result.Result.Insts.CoreOpsTry.branch
    dsimp only
    erw [Std.bind_ok]
    dsimp only
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
    step*
    exact Or.inl ⟨x, hr, ⟨_, he⟩, hroot⟩
  | Ok u =>
    cases u
    have hctx1 := hperm_keeps s
    unfold stringCtx at hctx1
    obtain ⟨lk, hlk, -⟩ := spec_iff_ok.mp (hdb hr)
    obtain ⟨r2, hr2, hw_keeps⟩ := spec_iff_ok.mp (hwith lk hr hlk)
    have hdbg1 : core.fmt.rt.Argument.new_debug utils.AndroidUserId.Insts.CoreFmtDebug user =
        ok () := rfl
    have hdbg2 : core.fmt.rt.Argument.new_debug utils.SecureUserId.Insts.CoreFmtDebug sid =
        ok () := rfl
    have hnew_args : ∀ (s : Std.Array Std.U8 79#usize)
        (a : Std.Array core.fmt.rt.Argument 2#usize),
        core.fmt.Arguments.new s a = ok () := fun _ _ => rfl
    obtain ⟨s2, hs2⟩ := hfmt ()
    unfold get_app_uids_affected_by_sid
    step with spec_eq_iff_ok.mpr hr
    subst_vars
    step with spec_eq_iff_ok.mpr ha
    subst_vars
    step with spec_eq_iff_ok.mpr hs
    subst_vars
    step
    subst_vars
    step with spec_eq_iff_ok.mpr hctx1
    subst_vars
    unfold core.result.Result.Insts.CoreOpsTry.branch
    dsimp only
    erw [Std.bind_ok]
    dsimp only
    step with spec_eq_iff_ok.mpr hlk
    subst_vars
    step with spec_eq_iff_ok.mpr hr2
    subst_vars
    step with spec_eq_iff_ok.mpr hdbg1
    subst_vars
    step with spec_eq_iff_ok.mpr hdbg2
    subst_vars
    step with spec_eq_iff_ok.mpr (hnew_args _ _)
    subst_vars
    step with spec_eq_iff_ok.mpr hs2
    subst_vars
    step
    subst_vars
    cases r2 with
    | Ok uids =>
      have hctx2 := hw_keeps s3
      unfold stringCtx at hctx2
      step with spec_eq_iff_ok.mpr hctx2
      subst_vars
      exact ⟨lk, hr, hlk, hr2⟩
    | Err x =>
      obtain ⟨e, he, hroot⟩ := hw_keeps s3
      unfold stringCtx at he
      step with spec_eq_iff_ok.mpr he
      subst_vars
      exact Or.inr ⟨lk, x, hr, hlk, hr2, ⟨_, he⟩, hroot⟩

end keystore2.maintenance.Maintenance

namespace Keystore2Verify.Maintenance
open Aeneas Aeneas.Std Result keystore2
open std.thread.local.LocalKey renaming «with» → localLocalKeywith
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open maintenance.Maintenance renaming get_app_uids_affected_by_sid → getAppUids
open maintenance.Maintenance.get_app_uids_affected_by_sid.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecAppUidError → uidsClosure
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut

/-! After the permission check, `get_app_uids_affected_by_sid` runs a closure on the thread-local
database through `LocalKey::with`. The statements below take the assumption about `with`
(`DbWithSpec`, with the observation `cell` of the thread's database cell): the panics of the method
and the result that the AIDL method intends (`get_app_uids_affected_by_sid_ok`
and `get_app_uids_closure_ok`, open). The closure discards the database that the query returns and
the write-back of its `RefCell` borrow (a dropped write, idealisation I2). -/

/-- boundary(RefMut::deref_mut): the borrow identifies the database used by the query.
dropped write: the closure discards database write-back (I2).
conditional: a successful list contains each client app that continuously owns a live SID-bound
key with stable domain and namespace. Keys may rotate. Every returned app owned such a bound key at
some instant during the call. The result has no duplicates. The app belongs to the requested user
and excludes the keystore daemon. The call history includes the legacy store (I3).
open: verification of this intended behaviour is incomplete
The separate database-result statement characterizes enumeration and per-key reads
(database.rs:3067-3118). The source also omits legacy keys and ignores failed parameter reads.
A genuine legacy binding counts on success even while the user is locked. When eligibility
cannot be determined, the call may return an error (legacy_importer.rs:609-627).
Hypotheses: the cell and borrow identify the database used during the successful call.
One read supplies the history of the database and legacy store for that invocation.
Domain: nonnegative APP namespaces, derived from the caller UID (utils.rs:87-89,
security_level.rs:696-701, 829-834).
Intent: IKeystoreMaintenance.aidl:122-138 and maintenance.rs:147-157, 391-401. -/
theorem get_app_uids_affected_by_sid_ok
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (user : utils.AndroidUserId) (sid : utils.SecureUserId)
    (hperm : utils.check_get_app_uids_affected_by_sid_permissions = ok (.Ok ()))
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (hdb : globals.DB = ok lk) (hcell : cell lk = some c)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (history : SidCallInterval)
    (hread : sidCallHistory .service c kd user sid = history)
    (uids : alloc.vec.Vec utils.AppUid) (hsuccess : getAppUids user sid = ok (.Ok uids)) :
    uids.val.Nodup ∧ AffectedApp .service history user sid uids.val := by
  sorry

/-- conditional: if the permission check passes and the access to the thread's database panics
(`cell lk = none`: its initialiser panics because the database cannot be opened or cleaned up,
globals.rs:68-91), `get_app_uids_affected_by_sid` panics, before the query. Hypotheses: the
outcomes of the permission check and of `DB`, the assumption about `LocalKey::with`
(`DbWithSpec`), and `format` and `from_str_nonconst` do not fail with the `context` assumption at
the permission check, which keeps an `Ok`.
Intent: the initialiser of `DB` panics on these failures (globals.rs:69, 77, 85), and
`LocalKey::with` passes the panic on. -/
theorem get_app_uids_affected_by_sid_tls_panics (walks : anyhow.Error → Prop)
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
    getAppUids user sid = fail Error.panic := by
  obtain ⟨a, ha⟩ := hstr (toStr "keystore2/src/maintenance.rs:398")
  obtain ⟨s, hs⟩ := hfmt a
  have hctx := hany.1 (Or.inl rfl) () s
  have hw := (hwith.2.2.2.2.1 lk (user, sid)).1 hcell
  unfold getAppUids
  simp [hperm, ha, hs, core.hint.must_use, hctx, core.result.Result.Insts.CoreOpsTry.branch,
    hdb, hw]

/-- conditional: if the permission check passes, the thread's database is the cell `c`, and the
closure fails with `er` on `c` (a panic, for example on a cell that is already borrowed or in the
query), `get_app_uids_affected_by_sid` fails with `er`. Hypotheses: the outcomes of the permission
check and of `DB`, the assumption about `LocalKey::with` (`DbWithSpec`) with `cell lk = some c`,
the failure of the closure, and `format` and `from_str_nonconst` do not fail with the `context`
assumption at the permission check, which keeps an `Ok`.
Intent: the closure is called through `LocalKey::with` (maintenance.rs:399), which passes a panic of
its closure on. -/
theorem get_app_uids_affected_by_sid_closure_fails (walks : anyhow.Error → Prop)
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
    getAppUids user sid = fail er := by
  obtain ⟨a, ha⟩ := hstr (toStr "keystore2/src/maintenance.rs:398")
  obtain ⟨s, hs⟩ := hfmt a
  have hctx := hany.1 (Or.inl rfl) () s
  have hw := (hwith.2.2.2.2.1 lk (user, sid)).2 c hcell
  unfold getAppUids
  simp [hperm, ha, hs, core.hint.must_use, hctx, core.result.Result.Insts.CoreOpsTry.branch,
    hdb, hw, hcl]

/-- boundary(RefMut::deref_mut): the borrow identifies the database used by the query.
dropped write: the closure discards database write-back (I2).
conditional: a successful list contains each client app that continuously owns a live SID-bound
key with stable domain and namespace. Keys may rotate. Every returned app owned such a bound key at
some instant during the call. The result has no duplicates. The app belongs to the requested user
and excludes the keystore daemon. The call history includes the legacy store (I3).
open: verification of this intended behaviour is incomplete
The separate database-result statement characterizes enumeration and per-key reads
(database.rs:3067-3118). The source also omits legacy keys and ignores failed parameter reads.
A genuine legacy binding counts on success even while the user is locked. When eligibility
cannot be determined, the call may return an error (legacy_importer.rs:609-627).
Hypotheses: the cell and borrow identify the database used during the successful call.
One read supplies the history of the database and legacy store for that invocation.
Domain: nonnegative APP namespaces, derived from the caller UID (utils.rs:87-89,
security_level.rs:696-701, 829-834).
Intent: IKeystoreMaintenance.aidl:122-138 and maintenance.rs:147-157, 391-401. -/
theorem get_app_uids_closure_ok
    (user : utils.AndroidUserId) (sid : utils.SecureUserId)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (history : SidCallInterval)
    (hread : sidCallHistory .closure c kd user sid = history)
    (uids : alloc.vec.Vec utils.AppUid)
    (hsuccess : uidsClosure.call_once (user, sid) c = ok (.Ok uids)) :
    uids.val.Nodup ∧ AffectedApp .closure history user sid uids.val := by
  sorry

end Keystore2Verify.Maintenance
