import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.Permission (KeyDesc)
open I64.Insts renaming RusqliteTypesTo_sqlToSql → i64ToSql
open database.KeystoreDB.load_key_descriptor.closure.Insts renaming
  CoreOpsFunctionFnTupleShared1TransactionResultPairBoolOptionKeyDescriptorError → descriptorFn
open database.KeystoreDB.load_key_descriptor.closure.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultKeyDescriptorError → descriptorRow

/-! `load_key_descriptor` runs a deferred transaction whose closure asks `query_row` for the domain,
the namespace and the alias of the key entry `key_id`, turns "no row" into `None` with `optional`,
adds a context to an error and asks for no garbage collection. The statements observe what SQLite
gives for the query through `foundS` (one read; `some` of the outcome, as the work of `query_row`
outside the row reader returns) and the columns of the row through `cell` and `vref`. -/

/-- conditional: the row reader of `load_key_descriptor`, on a row whose column 0 holds an integer
`i` in the range of `i32`, column 1 an integer `n`, and column 2 either `NULL` (`a = none`) or the
UTF-8 text of `s` (`a = some s`), returns `Ok k` with the domain `i`, the namespace `n`, the alias
`a` and no blob. Hypotheses: `RowGetSpec`; the assumptions about `FromSql` of `i32`, `i64` and
`Option<String>`; the three columns of `row` as said.
Intent: the code database.rs:3040-3047 and the (disabled) test `test_load_key_descriptor`
(database/tests.rs:2830-2843), which expects the domain, namespace and alias of the stored key. -/
theorem descriptor_row_read (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row) (v0 v1 v2 : rusqlite.types.value_ref.ValueRef)
    (i n : Std.I64) (a : Option String)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (h32 : ExternalsMore.I32FromSqlSpec vref fsk) (h64 : ExternalsMore.I64FromSqlSpec vref fsk)
    (hos : ExternalsMore.OptionStringFromSqlSpec vref fsk)
    (hc0 : cell row 0#usize = some v0) (hv0 : vref v0 = .integer i)
    (hr : Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max)
    (hc1 : cell row 1#usize = some v1) (hv1 : vref v1 = .integer n)
    (hc2 : cell row 2#usize = some v2)
    (hv2 : (vref v2 = .null ∧ a = none) ∨
      ∃ s, vref v2 = .text (ExternalsMore.utf8Bytes s) ∧ a = some s) :
    ∃ k : KeyDesc, descriptorRow.call_once () row = ok (.Ok k) ∧
      k.domain.val = i.val ∧ k.nspace = n ∧ k.alias = a ∧ k.blob = none := by
  sorry

/-- conditional: the row reader of `load_key_descriptor` fails at column 0 (`domain`) when it is
missing, is not an integer (`NULL`, as in the row of a key that `rebind_alias` unbound; a real, text
or a blob; for a column whose name is valid UTF-8), or is an integer outside the range of `i32`: it
returns an `Err x` that is not `noRows`, whose root cause is of class `other`
(`InvalidColumnIndex`, `InvalidColumnType` or `IntegralValueOutOfRange`, which have no source).
The later columns are not read. Hypotheses: `RowGetSpec`; the assumption about `FromSql` of `i32`;
`Row::get` never returns `QueryReturnedNoRows` (`DescriptorRowGetSpec`); column 0 of `row` as said.
Intent: the code database.rs:3040-3042 (`Domain(row.get(0)?)` is read first), and the code
database.rs:1824-1832 with the test `test_rebind_alias` (database/tests.rs:275-280): the row of an
unbound key stays in the table with a `NULL` domain and namespace. -/
theorem descriptor_row_domain_error
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row) (noRows : rusqlite.error.Error)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (h32 : ExternalsMore.I32FromSqlSpec vref fsk) (hnr : DescriptorRowGetSpec noRows)
    (hbad : ∀ v, cell row 0#usize = some v →
      (∀ i : Std.I64, vref v = .integer i → i.val < Std.I32.min ∨ Std.I32.max < i.val) ∧
      ((¬ ∃ i, vref v = .integer i) → ExternalsMore.Utf8Ok (colName row 0#usize))) :
    ∃ x, descriptorRow.call_once () row = ok (.Err x) ∧ x ≠ noRows ∧ rootSql x = ErrRoot.other := by
  sorry

/-- conditional: the row reader of `load_key_descriptor` fails at column 1 (`namespace`) when
column 0 holds an integer in the range of `i32` and column 1 is missing or is not an integer
(`NULL`, a real, text or a blob, for a column whose name is valid UTF-8): it returns an `Err x` that
is not `noRows`, whose root cause is of class `other` (`InvalidColumnIndex` or
`InvalidColumnType`). The alias is not read. Hypotheses: `RowGetSpec`; the assumptions about
`FromSql` of `i32` and `i64`; `DescriptorRowGetSpec`; the columns of `row` as said.
Intent: the code database.rs:3040-3043 (`row.get(1)?` after the domain), and the code
database.rs:1824-1832 with the test `test_rebind_alias` (database/tests.rs:275-280) for a `NULL`
namespace. -/
theorem descriptor_row_namespace_error
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row) (noRows : rusqlite.error.Error)
    (v0 : rusqlite.types.value_ref.ValueRef) (i : Std.I64)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (h32 : ExternalsMore.I32FromSqlSpec vref fsk) (h64 : ExternalsMore.I64FromSqlSpec vref fsk)
    (hnr : DescriptorRowGetSpec noRows)
    (hc0 : cell row 0#usize = some v0) (hv0 : vref v0 = .integer i)
    (hr : Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max)
    (hbad : ∀ v, cell row 1#usize = some v →
      (¬ ∃ n, vref v = .integer n) ∧ ExternalsMore.Utf8Ok (colName row 1#usize)) :
    ∃ x, descriptorRow.call_once () row = ok (.Err x) ∧ x ≠ noRows ∧ rootSql x = ErrRoot.other := by
  sorry

/-- conditional: the row reader of `load_key_descriptor` fails at column 2 (`alias`) when column 0
holds an integer in the range of `i32`, column 1 an integer, and column 2 is missing, is neither
`NULL` nor text (a real, an integer or a blob, for a column whose name is valid UTF-8), or is text
that is not valid UTF-8: it returns an `Err x` that is not `noRows`; when column 2 is not text, the
root cause of `x` is of class `other` (`InvalidColumnIndex` or `InvalidColumnType`). For text that
is not UTF-8 the error is `FromSqlConversionFailure`, which wraps the `Utf8Error`, and its root
cause is not stated. Hypotheses: `RowGetSpec`; the assumptions about `FromSql` of `i32`, `i64` and
`Option<String>`; `DescriptorRowGetSpec`; the columns of `row` as said.
Intent: the code database.rs:3040-3045 (`alias: row.get(2)?` after the domain and the namespace). -/
theorem descriptor_row_alias_error
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row) (noRows : rusqlite.error.Error)
    (v0 v1 : rusqlite.types.value_ref.ValueRef) (i n : Std.I64)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (h32 : ExternalsMore.I32FromSqlSpec vref fsk) (h64 : ExternalsMore.I64FromSqlSpec vref fsk)
    (hos : ExternalsMore.OptionStringFromSqlSpec vref fsk) (hnr : DescriptorRowGetSpec noRows)
    (hc0 : cell row 0#usize = some v0) (hv0 : vref v0 = .integer i)
    (hr : Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max)
    (hc1 : cell row 1#usize = some v1) (hv1 : vref v1 = .integer n)
    (hbad : ∀ v, cell row 2#usize = some v → vref v ≠ .null ∧
      (∀ bs, vref v = .text bs → ¬ ExternalsMore.Utf8Ok bs) ∧
      ((¬ ∃ bs, vref v = .text bs) → ExternalsMore.Utf8Ok (colName row 2#usize))) :
    ∃ x, descriptorRow.call_once () row = ok (.Err x) ∧ x ≠ noRows ∧
      ((¬ ∃ v bs, cell row 2#usize = some v ∧ vref v = .text bs) → rootSql x = ErrRoot.other) := by
  sorry

/-- boundary(rusqlite::Connection::query_row): `foundS` observes one SQLite lookup on `conn tx`.
The query selects `domain`, `namespace` and `alias` from `persistent.keyentry` by `key_id`. The table contents
are outside the model.
conditional: the transaction closure of `load_key_descriptor`, when the query for the key entry
`key_id` gives a first row on which the row reader returns `Ok k`, returns `Ok (false, some k)`: the
descriptor, and no garbage collection. Hypotheses: `TxDerefSpec conn`; `QueryRowSpec`, and
`conn tx` is a connection of keystore2 (`KeystoreConn stock`); `OptionalSpec`; for the query
`SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;` with the parameter `key_id`
on `conn tx`, SQLite gives the row `row`; the reader returns `Ok k` on it; the `context` assumption
for a `rusqlite` error.
Intent: doc comment database.rs:3032 ("Load descriptor of a key by key id") and the test
`test_load_key_descriptor` (database/tests.rs:2830-2843). -/
theorem load_key_descriptor_closure_found (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (row : rusqlite.row.Row) (k : KeyDesc)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (hopt : OptionalSpec noRows)
    (hfound : foundS (conn tx)
      (toStr "SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;")
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some (.row row))
    (hrow : descriptorRow.call_once () row = ok (.Ok k))
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteStrCtxSpec walksSql rootSql root (Option KeyDesc)) :
    descriptorFn.call key_id tx = ok (.Ok (false, some k)) := by
  sorry

/-- boundary(rusqlite::Connection::query_row): `foundS` observes one SQLite lookup on `conn tx`.
The query selects `domain`, `namespace` and `alias` from `persistent.keyentry` by `key_id`. The table contents
are outside the model.
conditional: the transaction closure of `load_key_descriptor`, when the query for the key entry
`key_id` gives no row, returns `Ok (false, none)`: no descriptor, and no garbage collection.
Hypotheses as in `load_key_descriptor_closure_found`, except that SQLite gives no row.
Intent: the test `test_load_key_descriptor` (database/tests.rs:2841: `None` for an id with no key)
and `optional` (database.rs:3049). -/
theorem load_key_descriptor_closure_no_row (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (hopt : OptionalSpec noRows)
    (hfound : foundS (conn tx)
      (toStr "SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;")
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some .noRow)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteStrCtxSpec walksSql rootSql root (Option KeyDesc)) :
    descriptorFn.call key_id tx = ok (.Ok (false, none)) := by
  sorry

/-- boundary(rusqlite::Connection::query_row): `foundS` observes one SQLite lookup on `conn tx`.
The query selects `domain`, `namespace` and `alias` from `persistent.keyentry` by `key_id`. The table contents
are outside the model.
conditional: the transaction closure of `load_key_descriptor`, when SQLite gives an error `x`
other than `QueryReturnedNoRows` for the query, returns an `Err e` whose root cause is the root cause
of `x` (`rootSql x`). Hypotheses as in `load_key_descriptor_closure_found`, except that SQLite gives
the error `x`, which is not `noRows`, and the cause chain of `x` can be walked (`walksSql x`).
message text not specified (idealisation I6)
Intent: database.rs:3049-3050 (`optional` keeps every other error, and the context is added). -/
theorem load_key_descriptor_closure_error (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (x : rusqlite.error.Error)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (hopt : OptionalSpec noRows)
    (hfound : foundS (conn tx)
      (toStr "SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;")
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some (.failed x))
    (hx : x ≠ noRows) (walksSql : rusqlite.error.Error → Prop) (hwx : walksSql x)
    (hctx : RusqliteStrCtxSpec walksSql rootSql root (Option KeyDesc)) :
    ∃ e, descriptorFn.call key_id tx = ok (.Err e) ∧ root e = rootSql x := by
  sorry

/-- boundary(rusqlite::Connection::query_row): `foundS` observes one SQLite lookup on `conn tx`.
The query selects `domain`, `namespace` and `alias` from `persistent.keyentry` by `key_id`. The table contents
are outside the model.
conditional: the transaction closure of `load_key_descriptor`, when the query for the key entry
`key_id` gives a first row on which the row reader returns an error `x` (a domain or namespace that
is `NULL` or out of range, as in the row of a key that was unbound and not yet collected, or an
alias that is not UTF-8), returns an `Err e` whose root cause is the root cause of `x`: the error is
not turned into `Ok None`. Hypotheses as in `load_key_descriptor_closure_found`, except that the
reader returns `Err x` on the row; `Row::get` never returns `QueryReturnedNoRows`
(`DescriptorRowGetSpec`), so neither does the reader; the cause chain of `x` can be walked
(`walksSql x`).
message text not specified (idealisation I6)
Intent: the code database.rs:3040-3050 (each `row.get(..)?` of the reader returns its error, and
`optional` turns only `QueryReturnedNoRows` into `None`) and rusqlite 0.32.1 `src/row.rs:285-302`
(the errors of `Row::get`). -/
theorem load_key_descriptor_closure_row_error (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (row : rusqlite.row.Row) (x : rusqlite.error.Error)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (hopt : OptionalSpec noRows)
    (hfound : foundS (conn tx)
      (toStr "SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;")
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some (.row row))
    (hrow : descriptorRow.call_once () row = ok (.Err x)) (hnr : DescriptorRowGetSpec noRows)
    (walksSql : rusqlite.error.Error → Prop) (hwx : walksSql x)
    (hctx : RusqliteStrCtxSpec walksSql rootSql root (Option KeyDesc)) :
    ∃ e, descriptorFn.call key_id tx = ok (.Err e) ∧ root e = rootSql x := by
  sorry

/-- boundary(rusqlite::Connection::query_row): `foundS` observes one SQLite lookup on `conn tx`.
The query selects `domain`, `namespace` and `alias` from `persistent.keyentry` by `key_id`. The table contents
are outside the model.
conditional: the transaction closure of `load_key_descriptor`, when the query for the key entry
`key_id` gives a first row whose domain is `NULL`, or whose domain is an integer in the range of
`i32` and whose namespace is `NULL` (the row of a key that `rebind_alias` unbound and the garbage
collector has not yet removed), returns an `Err e` whose root cause is of class `other` (the
`InvalidColumnType` of the reader): `optional` does not turn it into `Ok None`, and with
`load_key_descriptor_transaction` the error is the result of the method. Hypotheses as in
`load_key_descriptor_closure_found`, except that the row is as said, with column names that are
valid UTF-8; `RowGetSpec` (which gives that the cause chain of the error of the reader on this row
can be walked, `walksSql`, the observation that the assumption about `context` takes) and the
assumptions about `FromSql` of `i32` and `i64`; `DescriptorRowGetSpec`.
message text not specified (idealisation I6)
Intent: the code database.rs:3036-3050 (the query selects the row by id with no state filter, and
`optional` turns only `QueryReturnedNoRows` into `None`), the code database.rs:1824-1832 and the
test `test_rebind_alias` (database/tests.rs:275-280: the unbound row stays with a `NULL` domain and
namespace); the caller security_level.rs:370-378 logs a failure when no descriptor is returned. -/
theorem load_key_descriptor_closure_null_column (rootSql : rusqlite.error.Error → ErrRoot)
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
    (hopt : OptionalSpec noRows)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (h32 : ExternalsMore.I32FromSqlSpec vref fsk) (h64 : ExternalsMore.I64FromSqlSpec vref fsk)
    (hnr : DescriptorRowGetSpec noRows)
    (hfound : foundS (conn tx)
      (toStr "SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;")
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some (.row row))
    (hnull : (∃ v0, cell row 0#usize = some v0 ∧ vref v0 = .null ∧
        ExternalsMore.Utf8Ok (colName row 0#usize)) ∨
      (∃ v0 v1, ∃ i : Std.I64, cell row 0#usize = some v0 ∧ vref v0 = .integer i ∧
        Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max ∧ cell row 1#usize = some v1 ∧
        vref v1 = .null ∧ ExternalsMore.Utf8Ok (colName row 1#usize)))
    (hctx : RusqliteStrCtxSpec walksSql rootSql root (Option KeyDesc)) :
    ∃ e, descriptorFn.call key_id tx = ok (.Err e) ∧ root e = ErrRoot.other := by
  sorry

/-- dropped effect: the rollback of the transaction when it is dropped after a closure error or a
failed commit; the model does not represent the drop (idealisation I1).
conditional: `load_key_descriptor` runs its closure in a deferred transaction. When the first
attempt of `with_transaction` returns and is final with the result `r0` (`TxFirstAttempt`) and the
method returns `r1`, `r1` is `r0` with context messages added to an error (`ContextOutcome`). The
database returned keeps the `gc` and `perboot` of `self` (`DbFrame`); its connection is SQLite state
that the model does not represent. Hypotheses: `watch` returns, and so does the drop of its watch
point when the method returns (`WatchDropReturns drops w`); the contract for `with_transaction`, and
the connection of `self` is one of keystore2 (`KeystoreConn stock`); the first attempt with the
closure on `key_id`, the deferred behaviour and the observations `begin`, `commit` (after the
closure) and `drops` (no watch point is armed for the deferred behaviour); the method returns `r1`
(the contract for `with_transaction` is stated on its returning path); `format` and
`from_str_nonconst` do not panic. If this call to `with_transaction` returns an error, its cause
chain is stable and
terminates, and the outer String context preserves its root. With the statements
about the closure, `r0` is `Ok (some k)`, `Ok none`, or an error.
Intent: doc comment database.rs:3032, the struct database.rs:823-827 (no method assigns `gc` or
`perboot`) and the test `test_load_key_descriptor` (database/tests.rs:2830-2843). -/
theorem load_key_descriptor_transaction (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key_id : Std.I64)
    (w : Option watchdog_rs.WatchPoint)
    (r0 : core.result.Result (Option KeyDesc) anyhow.Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_descriptor") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (hfirst : TxFirstAttempt walks code begin commit drops descriptorFn key_id
      self database.TransactionBehavior.Deferred r0)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root (Option KeyDesc))
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction descriptorFn self .Deferred key_id =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result (Option KeyDesc) anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.load_key_descriptor self key_id = ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1 := by
  sorry
