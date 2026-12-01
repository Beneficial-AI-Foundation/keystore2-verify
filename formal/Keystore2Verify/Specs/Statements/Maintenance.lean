import Keystore2Verify.Proofs.Maintenance.GetAppUidsAffectedBySid

namespace Keystore2Verify.Maintenance

section GetAppUidsAffectedBySid
open Aeneas Aeneas.Std Result keystore2
open std.thread.local.LocalKey renaming «with» → localLocalKeywith
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open maintenance.Maintenance renaming get_app_uids_affected_by_sid → getAppUids
open maintenance.Maintenance.get_app_uids_affected_by_sid.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecAppUidError → uidsClosure
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut

recall get_app_uids_affected_by_sid_denied (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : AnyCtxLaw root Unit)
    (user : utils.AndroidUserId) (sid : utils.SecureUserId) (e : anyhow.Error)
    (hperm : utils.check_get_app_uids_affected_by_sid_permissions = ok (.Err e)) :
    ∃ e', getAppUids user sid = ok (.Err e') ∧ root e' = root e

recall get_app_uids_affected_by_sid_ok (walks : anyhow.Error → Prop)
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
    (hread : ∀ p ∈ ks, ∃ b, bound kd p.1 sid = some b)
    (live : database.KeystoreDB → Std.I64 → Prop)
    (hlive : ∀ id u, (id, u) ∈ ks → bound kd id sid = some true → live kd id)
    (legacyBound : utils.AppUid → Prop) :
    ∃ uids, getAppUids user sid = ok (.Ok uids) ∧ uids.val.Nodup ∧
      (∀ u, u ∈ uids.val ↔
        AffectedApp user ks (live kd) (fun id => storedBound kd id sid) legacyBound u) ∧
      ∀ u ∈ uids.val, u.val / 100000 = user.val

recall get_app_uids_affected_by_sid_db_err (walks : anyhow.Error → Prop)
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
    ∃ e', getAppUids user sid = ok (.Err e') ∧ root e' = root e

recall get_app_uids_affected_by_sid_tls_panics (walks : anyhow.Error → Prop)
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
    getAppUids user sid = fail Error.panic

recall get_app_uids_affected_by_sid_perm_fails (user : utils.AndroidUserId)
    (sid : utils.SecureUserId) (er : Error)
    (hperm : utils.check_get_app_uids_affected_by_sid_permissions = fail er) :
    getAppUids user sid = fail er

recall get_app_uids_affected_by_sid_closure_fails (walks : anyhow.Error → Prop)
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
    getAppUids user sid = fail er

recall get_app_uids_closure_ok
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
    (hread : ∀ p ∈ ks, ∃ b, bound kd p.1 sid = some b)
    (live : database.KeystoreDB → Std.I64 → Prop)
    (hlive : ∀ id u, (id, u) ∈ ks → bound kd id sid = some true → live kd id)
    (legacyBound : utils.AppUid → Prop) :
    ∃ uids, uidsClosure.call_once (user, sid) c = ok (.Ok uids) ∧ uids.val.Nodup ∧
      ∀ u, u ∈ uids.val ↔
        AffectedApp user ks (live kd) (fun id => storedBound kd id sid) legacyBound u

recall get_app_uids_closure_db_result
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
      ∀ u ∈ uids.val, ∃ id, (id, u) ∈ ks ∧ live kd id ∧ storedBound kd id sid

recall get_app_uids_closure_query_err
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
    ∃ e, uidsClosure.call_once (user, sid) c = ok (.Err e) ∧ walks e ∧ root e = ErrRoot.other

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
