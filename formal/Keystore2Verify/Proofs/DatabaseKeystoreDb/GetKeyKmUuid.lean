import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open I64.Insts renaming RusqliteTypesTo_sqlToSql → i64ToSql
open database.KeystoreDB.get_key_km_uuid.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultUuidError → kmUuidRow

/-! `get_key_km_uuid` asks `query_row` for the `km_uuid` column of the key entry `key_id` and reads
column 0 of the row as a `Uuid`. The statements observe what SQLite gives for the query through
`foundS` (one read; `some` of the outcome, as the work of `query_row` outside the row reader
returns), the columns of the row through `cell`, `colName` and `vref`, and use the
assumptions about `query_row` (`QueryRowSpec`), `Row::get` (`RowGetSpec`) and the keystore2 contract
for `FromSql` of `Uuid` (`Database.UuidFromSqlContract`). -/

/-- conditional: the row reader of `get_key_km_uuid`, on a row whose column 0 holds a blob of 16
bytes, returns `Ok u` where `u` holds those bytes. Hypotheses: `RowGetSpec`; the contract for
`FromSql` of `Uuid`; column 0 of `row` holds the blob `bs` of 16 bytes.
Intent: the code database.rs:2528 (`|row| row.get(0)`) and the length check of `FromSql for Uuid`
(database.rs:347-353); the test `test_set_blob` (database/tests.rs:468) reads a stored uuid back. -/
theorem km_uuid_row_uuid (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row) (v : rusqlite.types.value_ref.ValueRef) (bs : List Std.U8)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (hu : Database.UuidFromSqlContract vref fsk)
    (hc : cell row 0#usize = some v) (hv : vref v = .blob bs) (hl : bs.length = 16) :
    ∃ u, kmUuidRow.call_once () row = ok (.Ok u) ∧ u.val = bs := by
  sorry

/-- conditional: the row reader of `get_key_km_uuid`, on a row whose column 0 is missing or is not a
blob of 16 bytes, returns an error that is its own root cause, of class `other`. Hypotheses:
`RowGetSpec`; the contract for `FromSql` of `Uuid`; column 0 of `row`, if present, is not a blob of
16 bytes, and if it is not a blob at all its name is valid UTF-8 (the name `km_uuid` of the query).
Intent: the length check of `FromSql for Uuid` (database.rs:347-353) rejects a blob of another
length; `Row::get` rejects a missing column or another type. -/
theorem km_uuid_row_bad_column (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (hu : Database.UuidFromSqlContract vref fsk)
    (hbad : ∀ v, cell row 0#usize = some v →
      (∀ bs, vref v = .blob bs → bs.length ≠ 16) ∧
      ((¬ ∃ bs, vref v = .blob bs) → ExternalsMore.Utf8Ok (colName row 0#usize))) :
    ∃ x, kmUuidRow.call_once () row = ok (.Err x) ∧ rootSql x = ErrRoot.other := by
  sorry

/-- boundary(rusqlite::Connection::query_row): `foundS` observes one SQLite lookup on `conn tx`.
The query selects `km_uuid` from `persistent.keyentry` by `key_id`. The table contents
are outside the model.
conditional: if the query for the key entry `key_id` gives a first row whose column 0 holds a blob
of 16 bytes, the result is `Ok u` where `u` holds those bytes. Hypotheses: `TxDerefSpec conn`;
`QueryRowSpec`, and `conn tx` is a connection of keystore2 (`KeystoreConn stock`); `RowGetSpec`;
the contract for `FromSql` of `Uuid`; for the query
`SELECT km_uuid FROM persistent.keyentry WHERE id = ?` with the parameter `key_id` on the connection
`conn tx`, SQLite gives the row `row`, whose column 0 holds the blob `bs` of 16 bytes; `format` and
`from_str_nonconst` do not panic; the `context` assumption for a `rusqlite` error.
Intent: the caller `load_key_components` (database.rs:2771) puts the uuid of the key entry into the
loaded `KeyEntry`; the tests `test_insert_and_load_full_keyentry_domain_app`
(database/tests.rs:508) compare it with the uuid that was stored. -/
theorem get_key_km_uuid_found (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row) (v : rusqlite.types.value_ref.ValueRef) (bs : List Std.U8)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (hu : Database.UuidFromSqlContract vref fsk)
    (hfound : foundS (conn tx) (toStr "SELECT km_uuid FROM persistent.keyentry WHERE id = ?")
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some (.row row))
    (hc : cell row 0#usize = some v) (hv : vref v = .blob bs) (hl : bs.length = 16)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : RusqliteCtxSpec walksSql rootSql root database.Uuid) :
    ∃ u, database.KeystoreDB.get_key_km_uuid tx key_id = ok (.Ok u) ∧ u.val = bs := by
  sorry

/-- boundary(rusqlite::Connection::query_row): `foundS` observes one SQLite lookup on `conn tx`.
The query selects `km_uuid` from `persistent.keyentry` by `key_id`. The table contents
are outside the model.
conditional: if the query for the key entry `key_id` gives no row (no key entry has this id), the
result is an `Err e` of root class `other` (the error `QueryReturnedNoRows`). Hypotheses as in
`get_key_km_uuid_found`, except that SQLite gives no row; the cause chain of `QueryReturnedNoRows`
can be walked (`walksSql noRows`: it has no source).
message text not specified (idealisation I6)
Intent: `query_row` returns `QueryReturnedNoRows` for an empty result (rusqlite `src/row.rs:101-106`),
and the caller `load_key_components` (database.rs:2771) fails the load. -/
theorem get_key_km_uuid_no_row (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (hfound : foundS (conn tx) (toStr "SELECT km_uuid FROM persistent.keyentry WHERE id = ?")
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some .noRow)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteCtxSpec walksSql rootSql root database.Uuid) (hwn : walksSql noRows) :
    ∃ e, database.KeystoreDB.get_key_km_uuid tx key_id = ok (.Err e) ∧
      root e = ErrRoot.other := by
  sorry

/-- boundary(rusqlite::Connection::query_row): `foundS` observes one SQLite lookup on `conn tx`.
The query selects `km_uuid` from `persistent.keyentry` by `key_id`. The table contents
are outside the model.
conditional: if SQLite gives an error `x` for the query (it does not prepare, or the step fails),
the result is an `Err e` whose root cause is the root cause of `x` (`rootSql x`). Hypotheses as in
`get_key_km_uuid_found`, except that SQLite gives the error `x`, whose cause chain can be walked
(`walksSql x`: the walk ends and gives the same causes every time, idealisation I3).
message text not specified (idealisation I6)
Intent: the caller `load_key_components` (database.rs:2771) propagates the error with a context. -/
theorem get_key_km_uuid_error (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (x : rusqlite.error.Error)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (hfound : foundS (conn tx) (toStr "SELECT km_uuid FROM persistent.keyentry WHERE id = ?")
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some (.failed x))
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteCtxSpec walksSql rootSql root database.Uuid) (hwx : walksSql x) :
    ∃ e, database.KeystoreDB.get_key_km_uuid tx key_id = ok (.Err e) ∧
      root e = rootSql x := by
  sorry

/-- boundary(rusqlite::Connection::query_row): `foundS` observes one SQLite lookup on `conn tx`.
The query selects `km_uuid` from `persistent.keyentry` by `key_id`. The table contents
are outside the model.
conditional: if the query gives a first row whose column 0 is missing or is not a blob of 16
bytes, the result is an `Err e` of root class `other`. Hypotheses as in `get_key_km_uuid_found`,
except that column 0 of the row, if present, is not a blob of 16 bytes (and its name is valid UTF-8
if it is not a blob); `RowGetSpec` gives that the cause chain of the error of the reader can be
walked (`walksSql`: the errors of `Row::get` at `Uuid` have no source), the observation that the
assumption about `context` takes.
message text not specified (idealisation I6)
Intent: the length check of `FromSql for Uuid` (database.rs:347-353); the caller
`load_key_components` (database.rs:2771) fails the load. -/
theorem get_key_km_uuid_bad_column (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (hu : Database.UuidFromSqlContract vref fsk)
    (hfound : foundS (conn tx) (toStr "SELECT km_uuid FROM persistent.keyentry WHERE id = ?")
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some (.row row))
    (hbad : ∀ v, cell row 0#usize = some v →
      (∀ bs, vref v = .blob bs → bs.length ≠ 16) ∧
      ((¬ ∃ bs, vref v = .blob bs) → ExternalsMore.Utf8Ok (colName row 0#usize)))
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : RusqliteCtxSpec walksSql rootSql root database.Uuid) :
    ∃ e, database.KeystoreDB.get_key_km_uuid tx key_id = ok (.Err e) ∧
      root e = ErrRoot.other := by
  sorry
