import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

/-!
# Spec theorem for `keystore2::database::KeystoreDB::delete_received_grants`

`delete_received_grants` removes the grants that the apps of an Android user received. It runs one
SQL `DELETE` on the grant table with `execute`, and returns `true` when it deleted at least one
row.

`delete_received_grants` builds the SQL text with `to_owned`, the decimal `to_string` of
`AID_USER_OFFSET` and `push_str` (translation patch `04`), and runs it with `execute` on the
connection of the transaction, with the user id as the one parameter. `sv` is the SQL text
`deleteGrantsSql`. The deleted rows are SQLite state that the model does not represent.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open I32.Insts renaming RusqliteTypesTo_sqlToSql → i32ToSql

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::delete_received_grants`**

boundary(rusqlite::Connection::execute): the statement pins the SQL text
`DELETE FROM persistent.grant WHERE cast ( (grantee/100000) as int) = ?;`, its one parameter
`user`, and the outcome of the call. The grant table is SQLite state that the model does not
represent: no statement says which rows were deleted.
conditional: if the statement runs and returns the number `n` of deleted rows, the result is `Ok b`
with `b` true exactly when `n` is not zero. If the statement returns an error `x`, the result is an
`Err e` whose root cause is the root cause of the `rusqlite` error `x` (`rootSql x`).
Hypotheses: `TxDerefSpec conn` (`deref` of the transaction gives its connection `conn tx`);
`AID_USER_OFFSET` is 100000 (`AidUserOffsetSpec`); `to_owned`, `to_string`, `push_str` and `deref`
build and view the text; `format` of the context message does not panic; `execute` on `conn tx`,
with the text `sv` and the parameter `user`, returns, and the cause chain of an error `x` that it
returns can be walked (`walksSql x`: the walk ends and gives the same causes every time,
idealisation I3); the `context` assumption for a `rusqlite` error (with the observation
`walksSql`).
message text not specified (idealisation I6)
Intent: the caller `unbind_keys_for_user` (database.rs:2652) removes the grants that the apps of
the user received, and the test `test_unbind_keys_for_user_removes_received_grants`
(database/tests.rs:2132) checks that they are gone; on an error the caller propagates the error
with a context. -/
@[step]
theorem delete_received_grants_spec (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (user : utils.AndroidUserId)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection) (sv : Str)
    (hderef : ExternalsMore.TxDerefSpec conn) (hoff : ExternalsMore.AidUserOffsetSpec)
    (hto : StrToOwnedSpec) (hstr : ExternalsMore.ToStringSpec) (hpush : StringPushStrSpec)
    (hsd : ExternalsMore.StringDerefSpec) (hfmt : AllocFmtFormatSpec)
    (hsv : sv.val = ExternalsMore.utf8Bytes deleteGrantsSql)
    (walksSql : rusqlite.error.Error → Prop)
    (hexec : rusqlite.Connection.execute
      Shared0SliceShared1P.Insts.RusqliteParamsParams (conn tx) sv
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i32ToSql user ])) ⦃
        (r : core.result.Result Std.Usize rusqlite.error.Error) =>
          ∀ x, r = .Err x → walksSql x ⦄)
    (hctx : RusqliteCtxSpec walksSql rootSql root Std.Usize) :
    delete_received_grants tx user ⦃ (result : core.result.Result Bool anyhow.Error) =>
      match result with
      | .Ok b => ∃ n, rusqlite.Connection.execute
          Shared0SliceShared1P.Insts.RusqliteParamsParams (conn tx) sv
          (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i32ToSql user ])) = ok (.Ok n) ∧
          (b = true ↔ n.val ≠ 0)
      | .Err e => ∃ x, rusqlite.Connection.execute
          Shared0SliceShared1P.Insts.RusqliteParamsParams (conn tx) sv
          (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i32ToSql user ])) = ok (.Err x) ∧
          root e = rootSql x ⦄ := by
  sorry

end keystore2.database.KeystoreDB
