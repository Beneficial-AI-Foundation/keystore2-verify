import Keystore2Verify.Proofs.Maintenance.GetAppUidsAffectedBySid

namespace keystore2.maintenance.Maintenance.get_app_uids_affected_by_sid.closure.Insts.CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecAppUidError
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Maintenance
open Keystore2Verify.DatabaseKeystoreDb (KeystoreConn)
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut

recall call_once_spec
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
      | .Err e => candidates kd user = none ∧ walks e ∧ root e = ErrRoot.other ⦄

end keystore2.maintenance.Maintenance.get_app_uids_affected_by_sid.closure.Insts.CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecAppUidError

namespace keystore2.maintenance.Maintenance
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.SpecStyle
open get_app_uids_affected_by_sid.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecAppUidError → uidsClosure

recall get_app_uids_affected_by_sid_spec (root : anyhow.Error → ErrRoot)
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
            WithStringContext (alloc.vec.Vec utils.AppUid) x e ∧ root e = root x) ⦄

end keystore2.maintenance.Maintenance

namespace Keystore2Verify.Maintenance

section GetAppUidsAffectedBySid
open Aeneas Aeneas.Std Result keystore2
open std.thread.local.LocalKey renaming «with» → localLocalKeywith
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open maintenance.Maintenance renaming get_app_uids_affected_by_sid → getAppUids
open maintenance.Maintenance.get_app_uids_affected_by_sid.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecAppUidError → uidsClosure
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut

recall get_app_uids_affected_by_sid_ok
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
    uids.val.Nodup ∧ AffectedApp .service history user sid uids.val

recall get_app_uids_affected_by_sid_tls_panics (walks : anyhow.Error → Prop)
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
    getAppUids user sid = fail Error.panic

recall get_app_uids_affected_by_sid_perm_fails (user : utils.AndroidUserId)
    (sid : utils.SecureUserId) (er : Error)
    (hperm : utils.check_get_app_uids_affected_by_sid_permissions = fail er) :
    getAppUids user sid = fail er

recall get_app_uids_affected_by_sid_closure_fails (walks : anyhow.Error → Prop)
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
    getAppUids user sid = fail er

recall get_app_uids_closure_ok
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
    (uids : alloc.vec.Vec utils.AppUid) (hsuccess : uidsClosure.call_once (user, sid) c = ok (.Ok uids)) :
    uids.val.Nodup ∧ AffectedApp .closure history user sid uids.val

recall get_app_uids_closure_borrow_panics (user : utils.AndroidUserId)
    (sid : utils.SecureUserId) (c : core.cell.RefCell database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = fail Error.panic) :
    uidsClosure.call_once (user, sid) c = fail Error.panic

recall get_app_uids_closure_query_fails (user : utils.AndroidUserId) (sid : utils.SecureUserId)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2)) (er : Error)
    (hcall : database.KeystoreDB.get_app_uids_affected_by_sid kd user sid = fail er) :
    uidsClosure.call_once (user, sid) c = fail er

end GetAppUidsAffectedBySid

end Keystore2Verify.Maintenance
