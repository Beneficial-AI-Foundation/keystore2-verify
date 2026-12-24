/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.Maintenance

/-!
# Open intent statements for `Maintenance`

Each `def` here states an intended behaviour as a `Prop`. None has a proof, and no theorem assumes
any of them. The proved statements about the same functions are in `Proofs/`.
-/

namespace Keystore2Verify.Maintenance
open Aeneas Aeneas.Std Result keystore2
open std.thread.local.LocalKey renaming «with» → localLocalKeywith
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open maintenance.Maintenance renaming get_app_uids_affected_by_sid → getAppUids
open maintenance.Maintenance.get_app_uids_affected_by_sid.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecAppUidError → uidsClosure
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut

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
def get_app_uids_affected_by_sid_ok_intent : Prop :=
  ∀ (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (_hwith : DbWithSpec cell)
    (user : utils.AndroidUserId) (sid : utils.SecureUserId)
    (_hperm : utils.check_get_app_uids_affected_by_sid_permissions = ok (.Ok ()))
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (_hdb : globals.DB = ok lk) (_hcell : cell lk = some c)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (_hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (_hd : refMutDerefMut rm = ok (kd, f1, f2))
    (history : SidCallInterval)
    (_hread : sidCallHistory .service c kd user sid = history)
    (uids : alloc.vec.Vec utils.AppUid) (_hsuccess : getAppUids user sid = ok (.Ok uids)),
    uids.val.Nodup ∧ AffectedApp .service history user sid uids.val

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
def get_app_uids_closure_ok_intent : Prop :=
  ∀ (user : utils.AndroidUserId) (sid : utils.SecureUserId)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (_hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (_hd : refMutDerefMut rm = ok (kd, f1, f2))
    (history : SidCallInterval)
    (_hread : sidCallHistory .closure c kd user sid = history)
    (uids : alloc.vec.Vec utils.AppUid)
    (_hsuccess : uidsClosure.call_once (user, sid) c = ok (.Ok uids)),
    uids.val.Nodup ∧ AffectedApp .closure history user sid uids.val

end Keystore2Verify.Maintenance
