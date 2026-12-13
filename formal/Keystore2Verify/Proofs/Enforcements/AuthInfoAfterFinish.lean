import Keystore2Verify.Specs.Defs.Enforcements

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open std.thread.local
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open enforcements.AuthInfo.after_finish.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared1RefCellKeystoreDBResultTupleError → afterFinishOnce
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut
open android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode

/-! When the key has a usage limit, `after_finish` runs a closure on the thread-local database
through `LocalKey::with`. The wrapper statements take the assumption about `with` (`DbWithSpec`,
with the observation `cell` of the thread's database cell) and the outcome of the closure on that
cell. The closure statements use the contract for `check_and_update_key_usage_count` for the
return status and the lifecycle effects. The usage accounting obligation refers to the same
commit. The closure discards the database that the update returns and
the write-back of its `RefCell` borrow (idealisation I2). The committed usage update, including
last-use removal and the notification decision, is observed on the returned database. -/

/-- exact: if the key has no usage limit, `after_finish` returns `Ok ()`. In the Rust source this
path does not touch the database. -/
theorem auth_info_after_finish_unlimited (self : enforcements.AuthInfo)
    (h : self.key_usage_limited = none) :
    enforcements.AuthInfo.after_finish self = ok (.Ok ()) := by
  sorry

/-- conditional: if the key has the usage limit `some key_id`, the thread's database is the cell
`c`, and the closure that updates the use counter returns `Ok` on `c`, `after_finish` returns
`Ok ()`. Hypotheses: the outcome of `globals::DB` (it returns `lk`); the assumption about
`LocalKey::with` (`DbWithSpec`) with `cell lk = some c`; the outcome of the closure on `key_id` and
`c` (stated by `after_finish_closure_used`); the shared assumptions about `from_str_nonconst` and
`format`; and the `context` assumption at the outer call, which keeps an `Ok`.
Intent: the doc comment enforcements.rs:316-319 (the hook updates the use counter of a limited use
key after a successful finish). -/
theorem auth_info_after_finish_updated (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AnyWalkedCtxSpec walks root Unit)
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (self : enforcements.AuthInfo) (key_id : Std.I64)
    (lk : LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (h : self.key_usage_limited = some key_id) (hdb : globals.DB = ok lk)
    (hcell : cell lk = some c)
    (hcl : afterFinishOnce.call_once key_id c = ok (.Ok ())) :
    enforcements.AuthInfo.after_finish self = ok (.Ok ()) := by
  sorry

/-- conditional: if the key has the usage limit `some key_id`, the thread's database is the cell
`c`, and the closure returns the error `e` on `c`, whose cause chain can be walked,
`after_finish` returns an error with the same root cause as `e`: for an exhausted key,
`Km(INVALID_KEY_BLOB)` (`after_finish_closure_exhausted`); for a transaction attempt that failed
with an error of root cause `c'`, such as an SQLite error, that root cause
(`after_finish_closure_tx_err`). Hypotheses: those of `auth_info_after_finish_updated`, with the
outcome of the closure being `Err e` and `walks e`.
Intent: the doc comment enforcements.rs:316-319; the test
`test_check_and_update_key_usage_count_with_exhausted_limited_use_key` (database/tests.rs:759),
where the update of an exhausted key fails with `INVALID_KEY_BLOB`; the error is passed on with a
context (enforcements.rs:324-329). -/
theorem auth_info_after_finish_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AnyWalkedCtxSpec walks root Unit)
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (self : enforcements.AuthInfo) (key_id : Std.I64)
    (lk : LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB) (e : anyhow.Error)
    (h : self.key_usage_limited = some key_id) (hdb : globals.DB = ok lk)
    (hcell : cell lk = some c)
    (hcl : afterFinishOnce.call_once key_id c = ok (.Err e)) (hwe : walks e) :
    ∃ e', enforcements.AuthInfo.after_finish self = ok (.Err e') ∧ root e' = root e := by
  sorry

/-- conditional: if the key has the usage limit `some key_id`, the thread's database is the cell
`c`, and the closure fails with `er` on `c` (a panic, for example on a cell that is already
borrowed, `after_finish_closure_borrow_panics`), `after_finish` fails with `er`. Hypotheses: the
outcome of `globals::DB`, the assumption about `LocalKey::with` with `cell lk = some c`, and the
failure of the closure.
Intent: the closure is called through `LocalKey::with` (enforcements.rs:324-328), which passes a
panic of its closure on. -/
theorem auth_info_after_finish_closure_fails
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (self : enforcements.AuthInfo) (key_id : Std.I64)
    (lk : LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB) (er : Error)
    (h : self.key_usage_limited = some key_id) (hdb : globals.DB = ok lk)
    (hcell : cell lk = some c)
    (hcl : afterFinishOnce.call_once key_id c = fail er) :
    enforcements.AuthInfo.after_finish self = fail er := by
  sorry

/-- conditional: if the key has the usage limit `some key_id` and the access to the thread's
database panics (`cell lk = none`: its initialiser panics because the database cannot be opened or
cleaned up, globals.rs:68-91), `after_finish` panics, before the closure runs. Hypotheses: the
outcome of `globals::DB` and the assumption about `LocalKey::with` (`DbWithSpec`).
Intent: the initialiser of `DB` panics on these failures (globals.rs:69, 77, 85), and
`LocalKey::with` passes the panic on. -/
theorem auth_info_after_finish_tls_panics
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (self : enforcements.AuthInfo) (key_id : Std.I64)
    (lk : LocalKey (core.cell.RefCell database.KeystoreDB))
    (h : self.key_usage_limited = some key_id) (hdb : globals.DB = ok lk)
    (hcell : cell lk = none) :
    enforcements.AuthInfo.after_finish self = fail Error.panic := by
  sorry

/-- dropped write: the closure of `after_finish` panics when the database cell `c` is already
borrowed (`RefCell::borrow_mut` panics with `BorrowMutError`, enforcements.rs:325); this happens
only if the closure runs inside another borrow of the same cell on this thread. The write-back of
the borrow is discarded by the translation (idealisation I2). Hypothesis: the outcome of
`borrow_mut` on `c`.
Intent: `RefCell::borrow_mut` panics on a cell that is already borrowed (core/src/cell.rs). -/
theorem after_finish_closure_borrow_panics (key_id : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = fail Error.panic) :
    afterFinishOnce.call_once key_id c = fail Error.panic := by
  sorry

/-- boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: if the key `key_id` has no usage limit row, or its limit is 0 and the decrement
ran, the closure of `after_finish` returns an error whose cause chain can be walked and whose root
cause is `Km(INVALID_KEY_BLOB)`, so that `auth_info_after_finish_err` passes that root cause on.
The database `kd` behind the borrow of `c` is the one updated; the database that the call returns
and the write-back of the borrow are discarded (idealisation I2). This exhausted attempt rolls back. Hypotheses: the outcomes of `borrow_mut` on `c` and of
`deref_mut` of the borrow (`kd`); that `check_and_update_key_usage_count kd key_id` returns; the
contract for that function (`CheckAndUpdateKeyUsageCountContract`) with the observation `run`; and
the two `context` assumptions at the `&str` message, for errors whose cause chain can be walked
(`AnyWalkedStrCtxSpec`: the root cause is kept; `AnyStrCtxKeepsWalkSpec`: the walk is kept).
Intent: the test `test_check_and_update_key_usage_count_with_exhausted_limited_use_key`
(database/tests.rs:759); the doc comment database.rs:2299-2302. -/
theorem after_finish_closure_exhausted (walks : anyhow.Error → Prop)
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
    (hrun : (run.first kd key_id).branch = .noLimit ∨ (run.first kd key_id).branch = .exhausted) :
    ∃ e, afterFinishOnce.call_once key_id c = ok (.Err e) ∧ walks e ∧
      root e = ErrRoot.ks (error.Error.Km INVALID_KEY_BLOB) := by
  sorry

/-- boundary(KeystoreDB::check_and_update_key_usage_count): the result of a committed use
reflects unsigned consumption of one unit of the KeyMint allowance on the database returned by the
transaction, together with last-use key removal and GC notification, without imposing the signed
SQL update rule. The hypothesis `hobs : run = usageCountObservation` binds `run` to the actual
input and returned database independently of the signed SQL update rule.
Intent: database.rs:2299-2302, Tag.aidl:61, database/tests.rs:736.
open: verification of this intended behaviour is incomplete
-/
theorem usage_count_commit_accounted (run : UsageCountObservation database.KeystoreDB)
    (hobs : run = usageCountObservation)
    (stock tables : rusqlite.Connection → Prop) (db db' : database.KeystoreDB) (key : Std.I64)
    (r : core.result.Result Unit anyhow.Error) (input : UsageCountCommit) (domain : UsageStore stock tables db)
    (observed : run.first db key = .committed input)
    (ret : database.KeystoreDB.check_and_update_key_usage_count db key = ok (r, db')) :
    r = .Ok () ∧ UsageCommitAccounted input db.gc.isSome (run.effects db' key) := by
  sorry

/-- boundary(RefMut::deref_mut): the guard supplies the database for the successful use.
dropped write: the transaction returns the updated database. The translation discards the
guard's write-back into the borrowed `RefCell`, so the postcondition observes that returned database.
The returned database records coherent unsigned consumption of one unit of the key's usage allowance
without imposing the signed SQL update rule; `hobs : run = usageCountObservation` binds `run` to
the actual input and returned database independently of the signed SQL update rule.
The final use also removes the key and signals an installed collector after deletion.
Intent: enforcements.rs:316-329, database.rs:2299-2302, database/tests.rs:736.
open: verification of this intended behaviour is incomplete
-/
theorem after_finish_closure_used (walks : anyhow.Error → Prop)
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
    afterFinishOnce.call_once key_id c = ok (.Ok ()) ∧
      UsageCommitAccounted input kd.gc.isSome (run.effects kd' key_id) := by
  sorry

/-- boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: if the first transaction attempt of `check_and_update_key_usage_count` fails
with an error whose cause chain can be walked and whose root cause is `c'` (`UsageCountAttempt.failed`:
an SQLite error of the start, the read, the `UPDATE`, the removal of the key rows or the commit, not
a busy or locked one), the closure of `after_finish` returns an error whose cause chain can be
walked and whose root cause is `c'`, not the `Km(INVALID_KEY_BLOB)` of an exhausted key. With
`auth_info_after_finish_err`, `after_finish` returns an error with that root cause. The database
that the call returns and the write-back of the borrow are discarded (idealisation I2); the
rollback of the transaction is an SQLite effect that no statement claims.
Hypotheses: as `after_finish_closure_exhausted`, with `(run.first kd key_id).branch = .failed c'`.
Intent: the doc comment enforcements.rs:316-319 and the `context` and `?` of enforcements.rs:324-329
(the hook passes the error of the update on); database.rs:2306-2336 and 1597-1604 (the error of the
attempt is returned with contexts). -/
theorem after_finish_closure_tx_err (walks : anyhow.Error → Prop)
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
    (c' : ErrRoot) (hrun : (run.first kd key_id).branch = .failed c') :
    ∃ e, afterFinishOnce.call_once key_id c = ok (.Err e) ∧ walks e ∧ root e = c' := by
  sorry

/-- boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: if `check_and_update_key_usage_count` fails with `er` on the database `kd` behind
the borrow of `c` (a panic, for example while its watch point is armed, database.rs:2304,
idealisation I8), the closure of `after_finish` fails with `er`. The write-back of the borrow is
discarded (idealisation I2). Hypotheses: the outcomes of `borrow_mut` on `c`, of `deref_mut` of the
borrow (`kd`) and of `check_and_update_key_usage_count`.
Intent: enforcements.rs:324-328 (the closure does not catch a panic of the update). -/
theorem after_finish_closure_update_fails (key_id : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2)) (er : Error)
    (hcall : database.KeystoreDB.check_and_update_key_usage_count kd key_id = fail er) :
    afterFinishOnce.call_once key_id c = fail er := by
  sorry
