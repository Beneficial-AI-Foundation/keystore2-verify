import Keystore2Verify.Specs.Defs.DatabaseVersioning

namespace Keystore2Verify.DatabaseVersioning
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open Aeneas.Std.core.fmt.Arguments renaming from_str → argumentsFromStr
open rusqlite.transaction.Transaction.Insts renaming CoreOpsDerefDerefConnection.deref → txDeref

/-- boundary(rusqlite::Connection::execute): the statement pins the SQL text
`UPDATE persistent.version SET version = ? WHERE id = 0;`, its one parameter `new_version` (see
`updateExecute`) and the outcome of the call. The stored version is SQLite state that the model
does not represent: no statement says that it changed.
conditional: if the SQL update on the connection of `tx` reports one changed row, `update_version`
returns `ok (Ok ())`. Hypotheses: `RusqliteCtxLaw walksSql rootSql root`; `TxDerefSpec conn`
(`deref` of the transaction gives its connection `conn tx`); `execute` returns `ok (Ok 1)`.
Intent: the caller `upgrade_database` (database/versioning.rs:92) and the test
`upgrade_database_test` (database/versioning.rs:98) rely on `update_version` storing the version in
row 0. -/
theorem update_version_one_row (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) (walksSql : rusqlite.error.Error → Prop)
    (hCtx : RusqliteCtxLaw walksSql rootSql root)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (hd : ExternalsMore.TxDerefSpec conn)
    (tx : rusqlite.transaction.Transaction) (new_version : Std.U32)
    (he : updateExecute (conn tx) new_version = ok (ROk 1#usize)) :
    database.versioning.update_version tx new_version = ok (ROk ()) := by
  sorry

/-- boundary(rusqlite::Connection::execute): the statement pins the SQL text
`UPDATE persistent.version SET version = ? WHERE id = 0;`, its one parameter `new_version` (see
`updateExecute`) and the outcome of the call. The stored version is SQLite state that the model
does not represent: no statement says that it changed.
conditional: if the SQL update reports `n ≠ 1` changed rows, `update_version` returns `Err e`, where
`e` is exactly the error that `anyhow!` builds from the literal "In update_version: No rows were
updated." (the call of `format_err` returns `e`; `must_use` returns it unchanged), of class
`other`. The message is not stated (idealisation I6). Hypotheses: `RusqliteCtxLaw walksSql rootSql
root`; the assumptions about `format_err` (an error that it returns has the class `other`) and
about `must_use`; `TxDerefSpec conn`; `execute` returns `ok (Ok n)` with `n ≠ 1`; the call of
`format_err` on the literal (database/versioning.rs:72) returns `e`. The translation erases the
arguments of `format_err`, so the statement takes the outcome of this call as a hypothesis; on a
literal the call does not format.
Intent: the caller `upgrade_database` (database/versioning.rs:92) propagates this error, so a
version update that does not change exactly one row fails the upgrade. -/
theorem update_version_no_row_updated (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) (walksSql : rusqlite.error.Error → Prop)
    (hCtx : RusqliteCtxLaw walksSql rootSql root)
    (hfe : AnyhowFormatErrSpec root) (hmu : AnyhowMustUseSpec)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (hd : ExternalsMore.TxDerefSpec conn)
    (tx : rusqlite.transaction.Transaction) (new_version : Std.U32) (n : Std.Usize)
    (he : updateExecute (conn tx) new_version = ok (ROk n)) (hn : n ≠ 1#usize)
    (e : anyhow.Error) (hfmt : anyhow.__private.format_err () = ok e) :
    database.versioning.update_version tx new_version = ok (RErr e) ∧
      root e = ErrRoot.other := by
  sorry

/-- boundary(rusqlite::Connection::execute): the statement pins the SQL text
`UPDATE persistent.version SET version = ? WHERE id = 0;`, its one parameter `new_version` (see
`updateExecute`) and the outcome of the call. The stored version is SQLite state that the model
does not represent: no statement says that it changed.
conditional: if the SQL call returns a `rusqlite::Error` `x`, `update_version` returns an error
whose root class is `rootSql x` (the `rusqlite` error with the context "In update_version: Failed to
update row."). Hypotheses: `RusqliteCtxLaw walksSql rootSql root`; `TxDerefSpec conn`; `execute`
returns `ok (Err x)`, and the cause chain of `x` can be walked (`walksSql x`; an error whose
`source` never ends or answers differently between walks has no root class, idealisation I3).
Intent: the caller `upgrade_database` (database/versioning.rs:92) propagates the error with its
context. -/
theorem update_version_execute_error (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) (walksSql : rusqlite.error.Error → Prop)
    (hCtx : RusqliteCtxLaw walksSql rootSql root)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (hd : ExternalsMore.TxDerefSpec conn)
    (tx : rusqlite.transaction.Transaction) (new_version : Std.U32)
    (x : rusqlite.error.Error)
    (he : updateExecute (conn tx) new_version = ok (RErr x)) (hwx : walksSql x) :
    ∃ e, database.versioning.update_version tx new_version = ok (RErr e) ∧
      root e = rootSql x := by
  sorry

/-- boundary(rusqlite::Connection::execute): the statement pins the SQL text
`UPDATE persistent.version SET version = ? WHERE id = 0;`, its one parameter `new_version` (see
`updateExecute`) and the outcome of the call. The stored version is SQLite state that the model
does not represent: no statement says that it changed.
conditional: if `execute` fails with `e`, `update_version` fails with `e`. Hypotheses:
`TxDerefSpec conn`; `execute` returns `fail e`.
Intent: database/versioning.rs:67-69 (`execute` is the first call; a panic there is not caught). -/
theorem update_version_execute_fails
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (hd : ExternalsMore.TxDerefSpec conn)
    (tx : rusqlite.transaction.Transaction) (new_version : Std.U32) (e : Error)
    (he : updateExecute (conn tx) new_version = fail e) :
    database.versioning.update_version tx new_version = fail e := by
  sorry

end Keystore2Verify.DatabaseVersioning
