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

/-- boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: the closure discards the database that the query returns and the write-back of its
`RefCell` borrow (idealisation I2); no statement claims the state of the thread's database after
the call.
conditional: if the permission check passes, the thread's database is the cell `c`, its borrow
gives the database `kd`, the first transaction of the query on `kd` succeeds with the candidate
keys `ks` (the live client `APP` keys of the user) and the parameter read of every candidate
succeeds, `get_app_uids_affected_by_sid` returns `Ok uids`, where `uids` has no duplicates, holds
the app uid of every candidate whose parameter rows stored in the database hold `UserSecureID(sid)`
(`storedBound`), and holds only app uids of the user `user` (`u / 100000 = user`, the user offset
of Android uids, as the AIDL text gives the form `AID + userId*AID_USER_OFFSET`).
The statement does not say that every element of `uids` comes from the database: the method of the
AIDL interface also lists the apps of the user with a key of the legacy (Keystore 1.0) store that
is not imported yet and is bound to `sid`, and this statement neither requires nor excludes them
(the translation has no handle on keystore2's legacy store at this call: the statics that name it
are not translated). So neither the exact list nor a bound on it beyond "apps of the user" is
stated at this entry; the exact result of the database query, the uids of exactly the candidates
whose parameter read finds `UserSecureID(sid)` (`test_get_list_app_uids_for_sid`,
database/tests.rs:2846), is `get_app_uids_closure_ok`. A run in which the parameter read of a
candidate fails is not stated here (`get_app_uids_closure_read_fails` states that case for the
closure).
Hypotheses: the outcomes of the permission check and of `DB` (it returns `lk`); the assumption about
`LocalKey::with` (`DbWithSpec`) with `cell lk = some c`; the outcomes of `borrow_mut` on `c` and of
`deref_mut` of the borrow (`kd`); that the query returns; the contract for the query
(`GetAppUidsAffectedBySidContract`, with the observations `stock`, `sqlOwn`, `intact`,
`candidates`, `bound` and `storedBound`); the connection of `kd` is one of keystore2 of the class
`sqlOwn`, its database file is intact and the candidate rows have distinct ids, at most
`usize::MAX` of them; the candidates have namespaces that are not negative; the parameter read of
every candidate succeeds; `format` and `from_str_nonconst` do not fail; the assumptions about
`context` for an `anyhow::Error` (`AnyWalkedCtxLaw`), which keep an `Ok`.
Domain: candidate keys whose namespace is not negative: keystore2 sets the namespace of an `APP` key
to the caller's uid, a `u32` (`AppUid::calling`, utils.rs:87-89; security_level.rs:696-701, 829-834,
904-909; database.rs:1872; legacy_importer.rs:601-602), so the negative namespace that SQLite's
division `namespace / 100000` would put into user 0 is a state that keystore2 never creates.
Intent: AIDL IKeystoreMaintenance.aidl:122-138 ("A list of APP UIDs, in the form of (AID +
userId*AID_USER_OFFSET), that have keys auth-bound to the given SID"); the comment
maintenance.rs:395-397. -/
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
    (hdb : globals.DB = ok lk) (hcell : cell lk = some c)
    (stock : rusqlite.Connection → Prop) (sqlOwn : database.KeystoreDB → Prop)
    (intact : database.KeystoreDB → Prop)
    (candidates : database.KeystoreDB → utils.AndroidUserId →
      Option (List (Std.I64 × utils.AppUid)))
    (bound : database.KeystoreDB → Std.I64 → utils.SecureUserId → Option Bool)
    (storedBound : database.KeystoreDB → Std.I64 → utils.SecureUserId → Prop)
    (hq : GetAppUidsAffectedBySidContract stock sqlOwn intact walks root candidates bound
      storedBound)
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
    (hconn : DatabaseKeystoreDb.KeystoreConn stock kd.conn) (hown : sqlOwn kd) (hint : intact kd)
    (hids : (ks.map Prod.fst).Nodup) (hlen : ks.length ≤ Std.Usize.max)
    (happ : ∀ p ∈ ks, 0 ≤ p.2.val)
    (hread : ∀ p ∈ ks, ∃ b, bound kd p.1 sid = some b) :
    ∃ uids, getAppUids user sid = ok (.Ok uids) ∧ uids.val.Nodup ∧
      (∀ id u, (id, u) ∈ ks → storedBound kd id sid → u ∈ uids.val) ∧
      ∀ u ∈ uids.val, u.val / 100000 = user.val := by
  sorry

/-- conditional: if the permission check passes, the thread's database is the cell `c`, and the
closure returns an error `e` on `c` whose cause chain can be walked,
`get_app_uids_affected_by_sid` returns an error with the same root cause (with
`get_app_uids_closure_query_err`: of class `other` when the first transaction fails on a connection
of keystore2). Hypotheses: the outcomes of the permission check and of `DB`, the assumption about
`LocalKey::with` (`DbWithSpec`) with `cell lk = some c`, the outcome `Err e` of the closure on `c`
and `walks e`; `format` and `from_str_nonconst` do not fail; the assumptions about `context` for an
`anyhow::Error` (`AnyWalkedCtxLaw`).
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

/-- boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: if the first transaction of the query succeeds with the candidate keys `ks` (at
most `usize::MAX`, with distinct ids) on a connection of keystore2 of the class `sqlOwn` and an
intact database file, and the parameter read of every candidate succeeds, the closure of
`get_app_uids_affected_by_sid` returns `Ok uids`, where `uids` has no duplicates and holds exactly
the app uids of the candidates whose parameter read found `UserSecureID(sid)`. The closure only
calls the database method. The database `kd` behind the borrow of `c` is the one queried; the
database that the call returns and the write-back of the borrow are discarded (idealisation I2).
Hypotheses: the outcomes of `borrow_mut` on `c` and of `deref_mut` of the borrow (`kd`); that the
query returns; the contract for the query (`GetAppUidsAffectedBySidContract`, with the observations
`stock`, `sqlOwn`, `intact`, `candidates`, `bound` and `storedBound`, and `walks` and `root` of its
errors); the connection of `kd` is one of keystore2 (`KeystoreConn`: no authorizer or other
callback beyond what `KeystoreDB::new` and keystore2's SQLite error log install) of the class
`sqlOwn` (SQLite evaluates the two queries through the file's current schema and with its own
functions), its database file is intact and the candidate rows have distinct ids, as keystore2's
schema makes them (`id INTEGER UNIQUE`, database.rs:1046-1047); the candidates have namespaces that
are not negative; the parameter read of every candidate succeeds. A run in which a parameter read
fails is stated by `get_app_uids_closure_read_fails`.
The result is the database part of what the AIDL method returns, and that is what this closure
computes: the closure is the database query (maintenance.rs:399 calls only
`KeystoreDB::get_app_uids_affected_by_sid`, whose doc comment, database.rs:3056-3059, speaks of the
keys in the database); the apps with keys of the legacy store are not its part.
Domain: candidate keys whose namespace is not negative: keystore2 sets the namespace of an `APP` key
to the caller's uid, a `u32` (`AppUid::calling`, utils.rs:87-89; security_level.rs:696-701, 829-834,
904-909; database.rs:1872; legacy_importer.rs:601-602), so the negative namespace that SQLite's
division `namespace / 100000` would put into user 0 is a state that keystore2 never creates.
Intent: the doc comment database.rs:3056-3059 (the app uids of the user that have keys
authenticated by the secure user id) and the test `test_get_list_app_uids_for_sid`
(database/tests.rs:2846). -/
theorem get_app_uids_closure_ok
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
    (hconn : DatabaseKeystoreDb.KeystoreConn stock kd.conn) (hown : sqlOwn kd) (hint : intact kd)
    (hids : (ks.map Prod.fst).Nodup) (hlen : ks.length ≤ Std.Usize.max)
    (happ : ∀ p ∈ ks, 0 ≤ p.2.val)
    (hread : ∀ p ∈ ks, ∃ b, bound kd p.1 sid = some b) :
    ∃ uids, uidsClosure.call_once (user, sid) c = ok (.Ok uids) ∧ uids.val.Nodup ∧
      ∀ u, u ∈ uids.val ↔ ∃ id, (id, u) ∈ ks ∧ bound kd id sid = some true := by
  sorry

/-- boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: if the first transaction of the query succeeds with the candidate keys `ks` on a
connection of keystore2 of the class `sqlOwn` and an intact database file, and the parameter read
of a candidate key `id` with the app uid `u` fails (`bound kd id sid = none`) while the parameter
rows stored for `id` hold `UserSecureID(sid)` (`storedBound kd id sid`), the closure of
`get_app_uids_affected_by_sid` does not return an `Ok` list that leaves `u` out: an `Ok uids` that
it returns holds `u`. The statement does not say whether the closure returns an error or such a
list. The database `kd` behind the borrow of `c` is the one queried; the database that the call
returns and the write-back of the borrow are discarded (idealisation I2).
open: verification of this intended behaviour is incomplete
Hypotheses: as `get_app_uids_closure_ok`, without the premises that the candidate rows have
distinct ids, that there are at most `usize::MAX` of them and that every parameter read succeeds;
the candidates have namespaces that are not negative; the candidate `(id, u)`, whose parameter read
fails and whose stored rows hold `UserSecureID(sid)`.
Domain: candidate keys whose namespace is not negative, as for `get_app_uids_closure_ok`: keystore2
sets the namespace of an `APP` key to the caller's uid, a `u32` (`AppUid::calling`, utils.rs:87-89),
so a negative namespace is a state that keystore2 never creates.
Intent: AIDL IKeystoreMaintenance.aidl:122-138 (the app uids that have keys auth-bound to the
given SID, so that the platform learns which apps would be affected); the doc comment
database.rs:3056-3059. -/
theorem get_app_uids_closure_read_fails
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
    (hconn : DatabaseKeystoreDb.KeystoreConn stock kd.conn) (hown : sqlOwn kd) (hint : intact kd)
    (happ : ∀ p ∈ ks, 0 ≤ p.2.val)
    (id : Std.I64) (u : utils.AppUid) (hmem : (id, u) ∈ ks)
    (hfail : bound kd id sid = none) (hst : storedBound kd id sid) :
    ∀ uids, uidsClosure.call_once (user, sid) c = ok (.Ok uids) → u ∈ uids.val := by
  sorry

/-- boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: if the first transaction of the query fails on a connection of keystore2, the
closure of `get_app_uids_affected_by_sid` returns an error whose cause chain can be walked (`walks`)
and whose root cause is of class `other` (a `rusqlite` error): the error that the caller reports as
`SYSTEM_ERROR`, unlike the `CANNOT_ATTEST_IDS` of a failed permission check. With
`get_app_uids_affected_by_sid_db_err`, the method returns an error of that class. Hypotheses: as
`get_app_uids_closure_ok` (the contract with the observation `storedBound` too), with
`candidates kd user = none`, the connection of `kd` one of keystore2 (`KeystoreConn`), and without
the premises on the class of the connection, the database file, the candidates and their reads.
Intent: database.rs:3067-3094 (the error of the first transaction is passed on with `?`); the caller
maintenance.rs:649 maps it with `into_logged_binder` to `SYSTEM_ERROR` (error.rs:277-287), and a
failed permission check gives `CANNOT_ATTEST_IDS` (utils.rs:210-215). -/
theorem get_app_uids_closure_query_err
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
    (hks : candidates kd user = none)
    (hconn : DatabaseKeystoreDb.KeystoreConn stock kd.conn) :
    ∃ e, uidsClosure.call_once (user, sid) c = ok (.Err e) ∧ walks e ∧ root e = ErrRoot.other := by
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
