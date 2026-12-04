import Keystore2Verify.Proofs.DatabaseVersioning.UpdateVersion

namespace Keystore2Verify.DatabaseVersioning

section UpdateVersion
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open Aeneas.Std.core.fmt.Arguments renaming from_str → argumentsFromStr
open rusqlite.transaction.Transaction.Insts renaming CoreOpsDerefDerefConnection.deref → txDeref

recall update_version_one_row (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) (walksSql : rusqlite.error.Error → Prop)
    (hCtx : RusqliteCtxLaw walksSql rootSql root)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (hd : ExternalsMore.TxDerefSpec conn)
    (tx : rusqlite.transaction.Transaction) (new_version : Std.U32)
    (he : updateExecute (conn tx) new_version = ok (ROk 1#usize)) :
    database.versioning.update_version tx new_version = ok (ROk ())

recall update_version_no_row_updated (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) (walksSql : rusqlite.error.Error → Prop)
    (hCtx : RusqliteCtxLaw walksSql rootSql root)
    (hfe : AnyhowFormatErrSpec root) (hmu : AnyhowMustUseSpec)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (hd : ExternalsMore.TxDerefSpec conn)
    (tx : rusqlite.transaction.Transaction) (new_version : Std.U32) (n : Std.Usize)
    (he : updateExecute (conn tx) new_version = ok (ROk n)) (hn : n ≠ 1#usize)
    (e : anyhow.Error) (hfmt : anyhow.__private.format_err () = ok e) :
    database.versioning.update_version tx new_version = ok (RErr e) ∧
      root e = ErrRoot.other

recall update_version_execute_error (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) (walksSql : rusqlite.error.Error → Prop)
    (hCtx : RusqliteCtxLaw walksSql rootSql root)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (hd : ExternalsMore.TxDerefSpec conn)
    (tx : rusqlite.transaction.Transaction) (new_version : Std.U32)
    (x : rusqlite.error.Error)
    (he : updateExecute (conn tx) new_version = ok (RErr x)) (hwx : walksSql x) :
    ∃ e, database.versioning.update_version tx new_version = ok (RErr e) ∧
      root e = rootSql x

recall update_version_execute_fails
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (hd : ExternalsMore.TxDerefSpec conn)
    (tx : rusqlite.transaction.Transaction) (new_version : Std.U32) (e : Error)
    (he : updateExecute (conn tx) new_version = fail e) :
    database.versioning.update_version tx new_version = fail e

end UpdateVersion

end Keystore2Verify.DatabaseVersioning
