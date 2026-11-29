import Keystore2Verify.Proofs.DatabaseVersioning.UpdateVersion

namespace Keystore2Verify.DatabaseVersioning

section UpdateVersion
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open Aeneas.Std.core.fmt.Arguments renaming from_str → argumentsFromStr
open rusqlite.transaction.Transaction.Insts renaming CoreOpsDerefDerefConnection.deref → txDeref

recall update_version_one_row (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) (hCtx : RusqliteCtxLaw rootSql root)
    (tx : rusqlite.transaction.Transaction) (new_version : Std.U32) (c : rusqlite.Connection)
    (hd : txDeref tx = ok c)
    (he : updateExecute c new_version = ok (ROk 1#usize)) :
    database.versioning.update_version tx new_version = ok (ROk ())

recall update_version_no_row_updated (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) (hCtx : RusqliteCtxLaw rootSql root)
    (hfe : AnyhowFormatErrSpec root .noRowsUpdated) (hmu : AnyhowMustUseSpec)
    (tx : rusqlite.transaction.Transaction) (new_version : Std.U32) (c : rusqlite.Connection)
    (n : Std.Usize) (hd : txDeref tx = ok c)
    (he : updateExecute c new_version = ok (ROk n)) (hn : n ≠ 1#usize) :
    ∃ e, database.versioning.update_version tx new_version = ok (RErr e) ∧
      root e = ErrRoot.other

recall update_version_execute_error (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) (hCtx : RusqliteCtxLaw rootSql root)
    (tx : rusqlite.transaction.Transaction) (new_version : Std.U32) (c : rusqlite.Connection)
    (x : rusqlite.error.Error) (hd : txDeref tx = ok c)
    (he : updateExecute c new_version = ok (RErr x)) :
    ∃ e, database.versioning.update_version tx new_version = ok (RErr e) ∧
      root e = rootSql x

recall update_version_execute_fails (tx : rusqlite.transaction.Transaction)
    (new_version : Std.U32) (c : rusqlite.Connection) (e : Error)
    (hd : txDeref tx = ok c) (he : updateExecute c new_version = fail e) :
    database.versioning.update_version tx new_version = fail e

end UpdateVersion

end Keystore2Verify.DatabaseVersioning
