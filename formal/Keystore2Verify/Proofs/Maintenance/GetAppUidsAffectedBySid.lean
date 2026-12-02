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
gives the database `kd` and the first transaction of the query on `kd` succeeds with the candidate
keys `ks` (the live client `APP` keys of the user), `get_app_uids_affected_by_sid` returns `Ok uids`,
where `uids` has no duplicates, holds exactly the apps that the AIDL method intends (`AffectedApp`):
the app uids of the candidates that are still live when their parameters are read and whose
parameter rows stored in the database hold `UserSecureID(sid)`, whatever their parameter read
returns, and the app uids of the user with a key of the legacy (Keystore 1.0) store that is not
imported yet and is bound to `sid` (`legacyBound kd user sid`); and holds only app uids of the user
`user` (`u / 100000 = user`, the user offset of Android uids, as the AIDL text gives the form
`AID + userId*AID_USER_OFFSET`).
The claim assumes that each candidate stays in its enumerated APP domain and namespace through
its parameter read while it is live. Deletion or retirement may occur. The enumerated id must remain
free of replacement through the read. The live-match premise excludes a retired key whose
surviving parameters still produce a match (database.rs:1826-1833, 3101-3118).
The first transaction fixes the database candidates. Keys created or migrated into the user's APP
domain after enumeration are outside that set. Legacy membership is observed at enumeration. A stored binding counts even when the user is
locked and the loader cannot decrypt the characteristics. Both stores exclude uid 1017.
open: verification of this intended behaviour is incomplete
A matching biometric key in keystore's own APP namespace can contribute 1017 for user 0
(super_key.rs:921-929, raw_device.rs:140-148, database.rs:3067-3118).
The method reads only the database (maintenance.rs:399; database.rs:3056-3059), so an app whose
only key bound to `sid` is still in the legacy store is not returned; and it leaves out a candidate
whose parameter read returns an error (database.rs:3101-3118), a live key included. The translation
has no handle on keystore2's legacy store at this call (the statics that name it are not
translated), so `legacyBound` is an opaque constant that no hypothesis relates to the code. The
candidates, the stored parameter rows and the state of a candidate key at its parameter read are
the opaque constants `appCandidates`, `storedSidBound` and `liveAtRead`: only the hypotheses
constrain them, so that a statement does not choose them for a key whose read fails. The
database part alone is `get_app_uids_closure_db_result`, which also states a run in which a
parameter read fails.
Hypotheses: the outcomes of the permission check and of `DB` (it returns `lk`); the assumption about
`LocalKey::with` (`DbWithSpec`) with `cell lk = some c`; the outcomes of `borrow_mut` on `c` and of
`deref_mut` of the borrow (`kd`); that the query returns; the contract for the query
(`GetAppUidsAffectedBySidContract`, with the classes `stock`, `sqlOwn` and `intact`, the outcome
`bound` of each parameter read, and the opaque constants `appCandidates` and `storedSidBound` for
the candidates of the first transaction and the stored parameter rows); the connection of `kd` is
one of keystore2 of the class
`sqlOwn`, its database file is intact and the candidate rows have distinct ids, at most
`usize::MAX` of them; the candidates have namespaces that are not negative; every candidate whose
parameter read finds `sid` is still live at that read (`liveAtRead`); `format` and `from_str_nonconst`
do not fail; the assumptions about `context` for an `anyhow::Error` (`AnyWalkedCtxLaw`), which keep
an `Ok`.
Domain: candidate keys whose namespace is not negative: keystore2 sets the namespace of an `APP` key
to the caller's uid, a `u32` (`AppUid::calling`, utils.rs:87-89; security_level.rs:696-701, 829-834,
904-909; database.rs:1872; legacy_importer.rs:601-602), so the negative namespace that SQLite's
division `namespace / 100000` would put into user 0 is a state that keystore2 never creates.
Intent: AIDL IKeystoreMaintenance.aidl:122-138 ("A list of APP UIDs, in the form of (AID +
userId*AID_USER_OFFSET), that have keys auth-bound to the given SID"; the platform learns which apps
would be affected); the caller of the same platform event, `on_user_lskf_removed`
(maintenance.rs:147-157), deletes the auth-bound keys of both stores; the comment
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
    (bound : database.KeystoreDB → Std.I64 → utils.SecureUserId → Option Bool)
    (hq : GetAppUidsAffectedBySidContract stock sqlOwn intact walks root appCandidates bound
      storedSidBound)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result (alloc.vec.Vec utils.AppUid) anyhow.Error) (kd' : database.KeystoreDB)
    (hcall : database.KeystoreDB.get_app_uids_affected_by_sid kd user sid = ok (r, kd'))
    (ks : List (Std.I64 × utils.AppUid)) (hks : appCandidates kd user = some ks)
    (hconn : DatabaseKeystoreDb.KeystoreConn stock kd.conn) (hown : sqlOwn kd) (hint : intact kd)
    (hids : (ks.map Prod.fst).Nodup) (hlen : ks.length ≤ Std.Usize.max)
    (happ : ∀ p ∈ ks, 0 ≤ p.2.val)
    (hstable : ∀ id u, (id, u) ∈ ks → appOwnerStable kd user sid id u)
    (hid : ∀ p ∈ ks, candidateIdUnreused kd user sid p.1)
    (hlive : ∀ id u, (id, u) ∈ ks → bound kd id sid = some true → liveAtRead kd id) :
    ∃ uids, getAppUids user sid = ok (.Ok uids) ∧ uids.val.Nodup ∧
      (∀ u, u ∈ uids.val ↔
        AffectedApp user ks (liveAtRead kd) (fun id => storedSidBound kd id sid) (legacyBound kd user sid) u) ∧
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
intact database file, the closure of `get_app_uids_affected_by_sid` returns `Ok uids`, where `uids`
has no duplicates and holds exactly the apps that the AIDL method intends (`AffectedApp`): the app
uids of the candidates that are still live when their parameters are read and whose stored
parameter rows hold `UserSecureID(sid)`, whatever their parameter read returns, and the app uids of
the user with a key of the legacy (Keystore 1.0) store that is not imported yet and is bound to
`sid` (`legacyBound kd user sid`). The database `kd` behind the borrow of `c` is the one
queried; the database that the call returns and the write-back of the borrow are discarded
(idealisation I2).
The claim assumes that each candidate stays in its enumerated APP domain and namespace through
its parameter read while it is live. Deletion or retirement may occur. The enumerated id must remain
free of replacement through the read. The live-match premise excludes a retired key whose
surviving parameters still produce a match (database.rs:1826-1833, 3101-3118).
The first transaction fixes the database candidates. Keys created or migrated into the user's APP
domain after enumeration are outside that set. Legacy membership is observed at enumeration. A stored binding counts even when the user is
locked and the loader cannot decrypt the characteristics. Both stores exclude uid 1017.
open: verification of this intended behaviour is incomplete
A matching biometric key in keystore's own APP namespace can contribute 1017 for user 0
(super_key.rs:921-929, raw_device.rs:140-148, database.rs:3067-3118).
The closure only calls the database method (maintenance.rs:399), which reads only the database
(database.rs:3056-3059), so an app whose only key bound to `sid` is still in the legacy store is not
returned; and the method leaves out a candidate whose parameter read returns an error
(database.rs:3101-3118), a live key included. `legacyBound` is an opaque constant for the legacy
store that no hypothesis relates to the code (the translation has no handle on that store at this
call); the candidates, the stored parameter rows and the state of a candidate key at its parameter
read are the opaque constants `appCandidates`, `storedSidBound` and `liveAtRead`, which only the
hypotheses constrain. The database part alone is `get_app_uids_closure_db_result`.
Hypotheses: the outcomes of `borrow_mut` on `c` and of `deref_mut` of the borrow (`kd`); that the
query returns; the contract for the query (`GetAppUidsAffectedBySidContract`, with the classes
`stock`, `sqlOwn` and `intact`, the outcome `bound` of each parameter read, the opaque constants
`appCandidates` and `storedSidBound` for the candidates of the first transaction and the stored
parameter rows, and `walks` and `root` of its errors); the connection of `kd` is one of keystore2
(`KeystoreConn`: no authorizer or other callback beyond what `KeystoreDB::new` and keystore2's SQLite error log install) of the class
`sqlOwn` (SQLite evaluates the two queries through the file's current schema and with its own
functions), its database file is intact and the candidate rows have distinct ids, as keystore2's
schema makes them (`id INTEGER UNIQUE`, database.rs:1046-1047); the candidates have namespaces that
are not negative; every candidate whose parameter read finds `sid` is still live at that read
(`liveAtRead`).
Domain: candidate keys whose namespace is not negative: keystore2 sets the namespace of an `APP` key
to the caller's uid, a `u32` (`AppUid::calling`, utils.rs:87-89; security_level.rs:696-701, 829-834,
904-909; database.rs:1872; legacy_importer.rs:601-602), so the negative namespace that SQLite's
division `namespace / 100000` would put into user 0 is a state that keystore2 never creates.
Intent: AIDL IKeystoreMaintenance.aidl:122-138 (the app uids of the user that have keys auth-bound
to the given SID, so that the platform learns which apps would be affected); the caller of the same
platform event, `on_user_lskf_removed` (maintenance.rs:147-157), deletes the auth-bound keys of both
stores; the test `test_get_list_app_uids_for_sid` (database/tests.rs:2846) for the database part. -/
theorem get_app_uids_closure_ok
    (stock : rusqlite.Connection → Prop) (sqlOwn : database.KeystoreDB → Prop)
    (intact : database.KeystoreDB → Prop)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (bound : database.KeystoreDB → Std.I64 → utils.SecureUserId → Option Bool)
    (hq : GetAppUidsAffectedBySidContract stock sqlOwn intact walks root appCandidates bound
      storedSidBound)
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
    (ks : List (Std.I64 × utils.AppUid)) (hks : appCandidates kd user = some ks)
    (hconn : DatabaseKeystoreDb.KeystoreConn stock kd.conn) (hown : sqlOwn kd) (hint : intact kd)
    (hids : (ks.map Prod.fst).Nodup) (hlen : ks.length ≤ Std.Usize.max)
    (happ : ∀ p ∈ ks, 0 ≤ p.2.val)
    (hstable : ∀ id u, (id, u) ∈ ks → appOwnerStable kd user sid id u)
    (hid : ∀ p ∈ ks, candidateIdUnreused kd user sid p.1)
    (hlive : ∀ id u, (id, u) ∈ ks → bound kd id sid = some true → liveAtRead kd id) :
    ∃ uids, uidsClosure.call_once (user, sid) c = ok (.Ok uids) ∧ uids.val.Nodup ∧
      ∀ u, u ∈ uids.val ↔
        AffectedApp user ks (liveAtRead kd) (fun id => storedSidBound kd id sid) (legacyBound kd user sid) u := by
  sorry

/-- boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: the database part of the result. If the first transaction of the query succeeds
with the candidate keys `ks` (at most `usize::MAX`, with distinct ids) on a connection of keystore2
of the class `sqlOwn` and an intact database file, the closure of `get_app_uids_affected_by_sid`
returns `Ok uids`, where `uids` has no duplicates and holds exactly the app uids of the candidates
whose parameter read succeeded and found `UserSecureID(sid)`, also when the parameter reads of other
candidates fail: the method ignores such an error (database.rs:3097-3118). When every candidate
whose parameter read finds `sid` is still live at that read (`live`), each app uid in `uids` has such a live key whose stored
parameter rows hold `UserSecureID(sid)`: a key that would be invalidated. A key retired after the
first transaction keeps its parameter rows until the garbage collector removes them
(database.rs:2592-2640) and its read still finds `sid`; the premise on `live` leaves that run out.
The database `kd` behind the borrow of `c` is the one queried; the database that the call returns
and the write-back of the borrow are discarded (idealisation I2).
This is the database part of the result that the AIDL method intends; the intended result, with the
apps whose keys are still in the legacy store, is `get_app_uids_closure_ok` for the closure and
`get_app_uids_affected_by_sid_ok` for the service entry, both open.
Hypotheses: the outcomes of `borrow_mut` on `c` and of `deref_mut` of the borrow (`kd`); that the
query returns; the contract for the query (`GetAppUidsAffectedBySidContract`, with the observations
`stock`, `sqlOwn`, `intact`, `candidates`, `bound` and `storedBound`, and `walks` and `root` of its
errors); the connection of `kd` is one of keystore2 of the class `sqlOwn`, its database file is
intact and the candidate rows have distinct ids, at most `usize::MAX` of them; the candidates have
namespaces that are not negative; every candidate whose parameter read finds `sid` is still live at
that read.
Domain: candidate keys whose namespace is not negative, as for `get_app_uids_closure_ok`: keystore2
sets the namespace of an `APP` key to the caller's uid, a `u32` (`AppUid::calling`, utils.rs:87-89),
so a negative namespace is a state that keystore2 never creates.
Intent: the doc comment database.rs:3056-3059 (the app uids of the user that have keys
authenticated by the secure user id, the apps whose keys would be invalidated); the comment
database.rs:3097-3100 (a failed read of the parameters of one key is ignored); the test
`test_get_list_app_uids_for_sid` (database/tests.rs:2846). -/
theorem get_app_uids_closure_db_result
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
    (live : database.KeystoreDB → Std.I64 → Prop)
    (hlive : ∀ id u, (id, u) ∈ ks → bound kd id sid = some true → live kd id) :
    ∃ uids, uidsClosure.call_once (user, sid) c = ok (.Ok uids) ∧ uids.val.Nodup ∧
      (∀ u, u ∈ uids.val ↔ ∃ id, (id, u) ∈ ks ∧ bound kd id sid = some true) ∧
      ∀ u ∈ uids.val, ∃ id, (id, u) ∈ ks ∧ live kd id ∧ storedBound kd id sid := by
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
