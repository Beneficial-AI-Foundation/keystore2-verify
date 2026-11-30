import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.Maintenance

namespace Keystore2Verify.Maintenance
open Aeneas Aeneas.Std Result keystore2
open std.thread.local.LocalKey renaming «with» → localLocalKeywith
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open maintenance.Maintenance renaming get_app_uids_affected_by_sid → getAppUids
open maintenance.Maintenance.get_app_uids_affected_by_sid.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecAppUidError → uidsClosure
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut

/-! After the permission check, `get_app_uids_affected_by_sid` runs a closure on the thread-local
database through `LocalKey::with`. The wrapper statements take the assumption about `with`
(`DbWithSpec`, with the observation `cell` of the thread's database cell) and the outcome of the
closure on that cell; the closure statements (`get_app_uids_closure_*`) give that outcome from the
contract for `KeystoreDB::get_app_uids_affected_by_sid`. The closure discards the database that the
query returns and the write-back of its `RefCell` borrow (a dropped write, idealisation I2). -/

/-- conditional: if the permission check `MANAGE_USERS` returns an error `e`,
`get_app_uids_affected_by_sid` returns an error with the same root cause. In the Rust source the
database is not touched on this path. Hypotheses: the outcome of the permission check (an item of
keystore2 that the extraction could not translate, and a binder call); `format` and
`from_str_nonconst` do not fail; the assumption about `context` for an `anyhow::Error`
(`AnyCtxLaw`). -/
theorem get_app_uids_affected_by_sid_denied (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : AnyCtxLaw root Unit)
    (user : utils.AndroidUserId) (sid : utils.SecureUserId) (e : anyhow.Error)
    (hperm : utils.check_get_app_uids_affected_by_sid_permissions = ok (.Err e)) :
    ∃ e', getAppUids user sid = ok (.Err e') ∧ root e' = root e := by
  sorry

/-- conditional: if the permission check passes, the thread's database is the cell `c`, and the
closure returns `Ok uids` on `c` (the uids of the user's apps whose keys are bound to `sid`,
`get_app_uids_closure_ok`), `get_app_uids_affected_by_sid` returns `Ok uids`. Hypotheses: the
outcomes of the permission check and of `DB` (it returns `lk`); the assumption about
`LocalKey::with` (`DbWithSpec`) with `cell lk = some c`; the outcome of the closure on
`(user, sid)` and `c`; `format` and `from_str_nonconst` do not fail; the assumptions about
`context` for an `anyhow::Error` (`AnyWalkedCtxLaw`), which keep an `Ok`.
Intent: the AIDL doc comment keystore2/aidl/android/security/maintenance/
IKeystoreMaintenance.aidl:122-138; the comment maintenance.rs:395-397. -/
theorem get_app_uids_affected_by_sid_ok (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : AnyWalkedCtxLaw walks root Unit)
    (hany2 : AnyWalkedCtxLaw walks root (alloc.vec.Vec utils.AppUid))
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (user : utils.AndroidUserId) (sid : utils.SecureUserId)
    (hperm : utils.check_get_app_uids_affected_by_sid_permissions = ok (.Ok ()))
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (hdb : globals.DB = ok lk) (hcell : cell lk = some c) (uids : alloc.vec.Vec utils.AppUid)
    (hcl : uidsClosure.call_once (user, sid) c = ok (.Ok uids)) :
    getAppUids user sid = ok (.Ok uids) := by
  sorry

/-- conditional: if the permission check passes, the thread's database is the cell `c`, and the
closure returns an error `e` on `c` whose cause chain can be walked,
`get_app_uids_affected_by_sid` returns an error with the same root cause. Hypotheses: those of
`get_app_uids_affected_by_sid_ok`, with the outcome of the closure being `Err e` and `walks e`.
Intent: the AIDL doc comment IKeystoreMaintenance.aidl:122-138; the error is passed on with a
context (maintenance.rs:399-400). -/
theorem get_app_uids_affected_by_sid_db_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : AnyWalkedCtxLaw walks root Unit)
    (hany2 : AnyWalkedCtxLaw walks root (alloc.vec.Vec utils.AppUid))
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (user : utils.AndroidUserId) (sid : utils.SecureUserId)
    (hperm : utils.check_get_app_uids_affected_by_sid_permissions = ok (.Ok ()))
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (hdb : globals.DB = ok lk) (hcell : cell lk = some c) (e : anyhow.Error)
    (hcl : uidsClosure.call_once (user, sid) c = ok (.Err e)) (hwe : walks e) :
    ∃ e', getAppUids user sid = ok (.Err e') ∧ root e' = root e := by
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
    (hany : AnyWalkedCtxLaw walks root Unit)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (user : utils.AndroidUserId) (sid : utils.SecureUserId)
    (hperm : utils.check_get_app_uids_affected_by_sid_permissions = ok (.Ok ()))
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (hdb : globals.DB = ok lk) (hcell : cell lk = none) :
    getAppUids user sid = fail Error.panic := by
  sorry

/-- conditional: if the permission check `MANAGE_USERS` fails with `er` (a panic in the check),
`get_app_uids_affected_by_sid` fails with `er`. In the Rust source the database is not touched on
this path. Hypothesis: the outcome of the permission check (an item of keystore2 that the extraction
could not translate, and a binder call).
Intent: the check runs first (maintenance.rs:398), and the method does not catch a panic. -/
theorem get_app_uids_affected_by_sid_perm_fails (user : utils.AndroidUserId)
    (sid : utils.SecureUserId) (er : Error)
    (hperm : utils.check_get_app_uids_affected_by_sid_permissions = fail er) :
    getAppUids user sid = fail er := by
  sorry

/-- conditional: if the permission check passes, the thread's database is the cell `c`, and the
closure fails with `er` on `c` (a panic, for example on a cell that is already borrowed,
`get_app_uids_closure_borrow_panics`, or in the query, `get_app_uids_closure_query_fails`),
`get_app_uids_affected_by_sid` fails with `er`. Hypotheses: the outcomes of the permission check and
of `DB`, the assumption about `LocalKey::with` (`DbWithSpec`) with `cell lk = some c`, the failure
of the closure, and `format` and `from_str_nonconst` do not fail with the `context` assumption at
the permission check, which keeps an `Ok`.
Intent: the closure is called through `LocalKey::with` (maintenance.rs:399), which passes a panic of
its closure on. -/
theorem get_app_uids_affected_by_sid_closure_fails (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : AnyWalkedCtxLaw walks root Unit)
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
  sorry

/-- dropped write: if the first transaction of the query succeeds with the candidate keys `ks`
(at most `usize::MAX`, with distinct ids) on a connection of keystore2 and an intact database file,
the closure of `get_app_uids_affected_by_sid` returns `Ok uids`, where `uids` has no duplicates and
holds exactly the app uids of the candidates whose parameter read succeeded and found `sid` among
the parameter rows stored for the key; candidates whose read failed are skipped. The database `kd`
behind the borrow of `c` is the one queried; the database that the call returns and the write-back
of the borrow are discarded (idealisation I2).
Hypotheses: the outcomes of `borrow_mut` on `c` and of `deref_mut` of the borrow (`kd`); that the
query returns; the contract for the query (`GetAppUidsAffectedBySidContract`, with the
observations `stock`, `intact`, `candidates` and `bound`); the connection of `kd` is one of
keystore2 (`KeystoreConn`: no authorizer or other callback beyond what `KeystoreDB::new` and
keystore2's SQLite error log install), its database file is intact and the candidate rows have
distinct ids, as keystore2's schema makes them (`id INTEGER UNIQUE`, database.rs:1046-1047).
Intent: the AIDL doc comment IKeystoreMaintenance.aidl:122-138; the test
`test_get_list_app_uids_for_sid` (database/tests.rs:2846). -/
theorem get_app_uids_closure_ok
    (stock : rusqlite.Connection → Prop) (intact : database.KeystoreDB → Prop)
    (candidates : database.KeystoreDB → utils.AndroidUserId →
      Option (List (Std.I64 × utils.AppUid)))
    (bound : database.KeystoreDB → Std.I64 → utils.SecureUserId → Option Bool)
    (hq : GetAppUidsAffectedBySidContract stock intact candidates bound)
    (user : utils.AndroidUserId) (sid : utils.SecureUserId)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result (alloc.vec.Vec utils.AppUid) anyhow.Error) (kd' : database.KeystoreDB)
    (hcall : database.KeystoreDB.get_app_uids_affected_by_sid kd user sid = ok (r, kd'))
    (ks : List (Std.I64 × utils.AppUid)) (hks : candidates kd user = some ks)
    (hconn : DatabaseKeystoreDb.KeystoreConn stock kd.conn) (hint : intact kd)
    (hids : (ks.map Prod.fst).Nodup) (hlen : ks.length ≤ Std.Usize.max) :
    ∃ uids, uidsClosure.call_once (user, sid) c = ok (.Ok uids) ∧ uids.val.Nodup ∧
      ∀ u, u ∈ uids.val ↔ ∃ id, (id, u) ∈ ks ∧ bound kd id sid = some true := by
  sorry

/-- dropped write: if the first transaction of the query fails, the closure of
`get_app_uids_affected_by_sid` returns an error. Hypotheses: as `get_app_uids_closure_ok`, with
`candidates kd user = none` and without the premises on the connection, the database file and the
ids.
Intent: database.rs:3067-3094 (the error of the first transaction is passed on with `?`). -/
theorem get_app_uids_closure_query_err
    (stock : rusqlite.Connection → Prop) (intact : database.KeystoreDB → Prop)
    (candidates : database.KeystoreDB → utils.AndroidUserId →
      Option (List (Std.I64 × utils.AppUid)))
    (bound : database.KeystoreDB → Std.I64 → utils.SecureUserId → Option Bool)
    (hq : GetAppUidsAffectedBySidContract stock intact candidates bound)
    (user : utils.AndroidUserId) (sid : utils.SecureUserId)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result (alloc.vec.Vec utils.AppUid) anyhow.Error) (kd' : database.KeystoreDB)
    (hcall : database.KeystoreDB.get_app_uids_affected_by_sid kd user sid = ok (r, kd'))
    (hks : candidates kd user = none) :
    ∃ e, uidsClosure.call_once (user, sid) c = ok (.Err e) := by
  sorry

/-- dropped write: the closure of `get_app_uids_affected_by_sid` panics when the database cell `c`
is already borrowed (`RefCell::borrow_mut` panics with `BorrowMutError`, maintenance.rs:399); this
happens only if the closure runs inside another borrow of the same cell on this thread. The
write-back of the borrow is discarded by the translation (idealisation I2). Hypothesis: the outcome
of `borrow_mut` on `c`.
Intent: `RefCell::borrow_mut` panics on a cell that is already borrowed (core/src/cell.rs). -/
theorem get_app_uids_closure_borrow_panics (user : utils.AndroidUserId)
    (sid : utils.SecureUserId) (c : core.cell.RefCell database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = fail Error.panic) :
    uidsClosure.call_once (user, sid) c = fail Error.panic := by
  sorry

/-- dropped write: if the query fails with `er` on the database `kd` behind the borrow of `c` (a
panic: for example the seeding of the `RandomState` of the `HashMap` and the `HashSet` that the
query builds, database.rs:3085, 3095, which reads the OS on its first use in a thread and panics
when that read fails; the seeding is not idealised, I5), the closure of
`get_app_uids_affected_by_sid` fails with `er`. The write-back of the borrow is discarded
(idealisation I2). Hypotheses: the outcomes of `borrow_mut` on `c`, of `deref_mut` of the borrow
(`kd`) and of the query.
Intent: maintenance.rs:399 (the closure does not catch a panic of the query). -/
theorem get_app_uids_closure_query_fails (user : utils.AndroidUserId) (sid : utils.SecureUserId)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2)) (er : Error)
    (hcall : database.KeystoreDB.get_app_uids_affected_by_sid kd user sid = fail er) :
    uidsClosure.call_once (user, sid) c = fail er := by
  sorry
