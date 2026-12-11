import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open I32.Insts renaming RusqliteTypesTo_sqlToSql → i32ToSql

/-! `delete_received_grants` builds the SQL text with `to_owned`, the decimal `to_string` of
`AID_USER_OFFSET` and `push_str` (translation patch `04`), and runs it with `execute` on the
connection of the transaction, with the user id as the one parameter. In each theorem `sv` is the
SQL text `deleteGrantsSql`. The deleted rows are SQLite state that the model does not represent. -/

/-- boundary(rusqlite::Connection::execute): the statement pins the SQL text
`DELETE FROM persistent.grant WHERE cast ( (grantee/100000) as int) = ?;`, its one parameter
`user`, and the outcome of the call. The grant table is SQLite state that the model does not
represent: no statement says which rows were deleted.
conditional: if the statement runs and returns the number `n` of deleted rows, the result is `Ok b`
with `b` true exactly when `n` is not zero. Hypotheses: `TxDerefSpec conn` (`deref` of the
transaction gives its connection `conn tx`); `AID_USER_OFFSET` is 100000 (`AidUserOffsetSpec`);
`to_owned`, `to_string`, `push_str` and `deref` build and view the text; `format` of the context
message does not panic; `execute` on `conn tx`, with the text `sv` and the parameter `user`,
returns `Ok n`; the `context` assumption for a `rusqlite` error (with the observation
`walksSql`).
Intent: the caller `unbind_keys_for_user` (database.rs:2652) removes the grants that the apps of
the user received, and the test `test_unbind_keys_for_user_removes_received_grants`
(database/tests.rs:2132) checks that they are gone. -/
theorem delete_received_grants_deleted (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (user : utils.AndroidUserId)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection) (n : Std.Usize) (sv : Str)
    (hderef : ExternalsMore.TxDerefSpec conn) (hoff : ExternalsMore.AidUserOffsetSpec)
    (hto : StrToOwnedSpec) (hstr : ExternalsMore.ToStringSpec) (hpush : StringPushStrSpec)
    (hsd : ExternalsMore.StringDerefSpec) (hfmt : AllocFmtFormatSpec)
    (hsv : sv.val = ExternalsMore.utf8Bytes deleteGrantsSql)
    (hexec : rusqlite.Connection.execute
      Shared0SliceShared1P.Insts.RusqliteParamsParams (conn tx) sv
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i32ToSql user ])) = ok (.Ok n))
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteCtxSpec walksSql rootSql root Std.Usize) :
    ∃ b, database.KeystoreDB.delete_received_grants tx user = ok (.Ok b) ∧
      (b = true ↔ n.val ≠ 0) := by
  sorry

/-- boundary(rusqlite::Connection::execute): the statement pins the SQL text, the parameter and the
outcome of the call, as in `delete_received_grants_deleted`.
conditional: if the statement returns an error `x`, the result is an `Err e` whose root cause is the
root cause of the `rusqlite` error `x` (`rootSql x`). Hypotheses as in
`delete_received_grants_deleted`, except that `execute` returns `Err x`, whose cause chain can be
walked (`walksSql x`: the walk ends and gives the same causes every time, idealisation I3).
message text not specified (idealisation I6)
Intent: the caller `unbind_keys_for_user` (database.rs:2652) propagates the error with a context. -/
theorem delete_received_grants_error (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (user : utils.AndroidUserId)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection) (x : rusqlite.error.Error)
    (sv : Str)
    (hderef : ExternalsMore.TxDerefSpec conn) (hoff : ExternalsMore.AidUserOffsetSpec)
    (hto : StrToOwnedSpec) (hstr : ExternalsMore.ToStringSpec) (hpush : StringPushStrSpec)
    (hsd : ExternalsMore.StringDerefSpec) (hfmt : AllocFmtFormatSpec)
    (hsv : sv.val = ExternalsMore.utf8Bytes deleteGrantsSql)
    (hexec : rusqlite.Connection.execute
      Shared0SliceShared1P.Insts.RusqliteParamsParams (conn tx) sv
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i32ToSql user ])) = ok (.Err x))
    (walksSql : rusqlite.error.Error → Prop) (hwx : walksSql x)
    (hctx : RusqliteCtxSpec walksSql rootSql root Std.Usize) :
    ∃ e, database.KeystoreDB.delete_received_grants tx user = ok (.Err e) ∧
      root e = rootSql x := by
  sorry
