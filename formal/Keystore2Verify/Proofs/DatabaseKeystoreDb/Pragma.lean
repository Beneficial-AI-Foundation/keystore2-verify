import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open rusqlite.types.from_sql renaming FromSql → FromSqlTrait
open database.KeystoreDB.pragma.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultTError → pragmaRow

/-! `pragma` builds the query `PRAGMA persistent.{name}` with `to_owned` and `push_str` (translation
patch `05`), passes it to `query_row` with no parameters and the row reader of column 0, and adds a
context to an error. In each theorem `nm` holds the text `pname`, and `sv` is the query text
`pragmaSql pname`. The statements observe what SQLite gives for the query through `foundU` (one
read; `some` of the outcome, as the work of `query_row` outside the row reader returns), at the
names and types that keystore2 reads (`PragmaRead`), and the column of the row through `cell` and
`vref`. The value of a PRAGMA is SQLite state that the model does not represent. -/

/-- boundary(rusqlite::Connection::query_row): the statement pins what SQLite gives for the query
`PRAGMA persistent.{pname}` with no parameters (the observation `foundU`, one read); the value of a
PRAGMA is SQLite state that the model does not represent.
conditional: if SQLite gives a first row on which the row reader (column 0 at `T`) returns `Ok v`,
the result is `Ok v` and the database is returned unchanged; with `pragma_row_i32` and
`pragma_row_string`, `v` is the value of column 0. Hypotheses: the PRAGMA is one that keystore2
reads at `T` (`PragmaRead`: `i32` for `auto_vacuum`, `journal_size_limit`, `synchronous`,
`schema_version` and `user_version`, `String` for `journal_mode`); `to_owned` and `push_str` build
the text (`StrToOwnedSpec`, `StringPushStrSpec`) and `deref` views it (`StringDerefSpec`); `format`
of the context message does not panic; `QueryRowSpec`, and the connection of `self` is one of
keystore2 (`KeystoreConn stock`); SQLite gives the row `row` and the reader returns `Ok v` on it;
the `context` assumption for a `rusqlite` error (with the observation `walksSql`).
Intent: the callers in maintenance.rs:483-503 print the value of the PRAGMA with the requested
name, so the query must name it; doc comment database.rs:3125 ("Retrieve a database PRAGMA config
value"); the code database.rs:3128 (`|row| row.get(0)`). -/
theorem pragma_value (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) {T : Type} (inst : FromSqlTrait T) (names : List String)
    (self : database.KeystoreDB) (nm : Str) (pname : String) (sv : Str)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (row : rusqlite.row.Row) (v : T)
    (hread : PragmaRead inst names) (hpn : pname ∈ names)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec) (hsd : ExternalsMore.StringDerefSpec)
    (hfmt : AllocFmtFormatSpec)
    (hnm : ExternalsMore.utf8Bytes pname = nm.val)
    (hsv : sv.val = ExternalsMore.utf8Bytes (pragmaSql pname))
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock self.conn)
    (hfound : foundU self.conn sv = some (.row row))
    (hrow : (pragmaRow inst).call_once () row = ok (.Ok v))
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteCtxSpec walksSql rootSql root T) :
    database.KeystoreDB.pragma inst self nm = ok (.Ok v, self) := by
  sorry

/-- boundary(rusqlite::Connection::query_row): the statement pins what SQLite gives for the query
`PRAGMA persistent.{pname}` with no parameters (the observation `foundU`, one read); the value of a
PRAGMA is SQLite state that the model does not represent.
conditional: if SQLite gives a first row on which the row reader returns an error `x` (column 0
missing, or a value that `T` does not accept: see `pragma_row_i32_bad` and
`pragma_row_string_bad`), the result is an `Err e` whose root cause is the root cause of `x`
(`rootSql x`), and the database is returned unchanged. Hypotheses: the PRAGMA is one that keystore2
reads at `T` (`PragmaRead`: `i32` for `auto_vacuum`, `journal_size_limit`, `synchronous`,
`schema_version` and `user_version`, `String` for `journal_mode`); `to_owned` and `push_str` build
the text (`StrToOwnedSpec`, `StringPushStrSpec`) and `deref` views it (`StringDerefSpec`); `format`
of the context message does not panic; `QueryRowSpec`, and the connection of `self` is one of
keystore2 (`KeystoreConn stock`); SQLite gives the row `row`, the reader returns `Err x` on it, and
the cause chain of `x` can be walked (`walksSql x`, idealisation I3); the `context` assumption for a
`rusqlite` error.
message text not specified (idealisation I6)
Intent: the code database.rs:3128-3129 (`query_row` returns the error of the reader, and the context
is added); the callers in maintenance.rs:483-497 print "unknown value" when the read fails. -/
theorem pragma_row_error (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) {T : Type} (inst : FromSqlTrait T) (names : List String)
    (self : database.KeystoreDB) (nm : Str) (pname : String) (sv : Str)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (row : rusqlite.row.Row) (x : rusqlite.error.Error)
    (hread : PragmaRead inst names) (hpn : pname ∈ names)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec) (hsd : ExternalsMore.StringDerefSpec)
    (hfmt : AllocFmtFormatSpec)
    (hnm : ExternalsMore.utf8Bytes pname = nm.val)
    (hsv : sv.val = ExternalsMore.utf8Bytes (pragmaSql pname))
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock self.conn)
    (hfound : foundU self.conn sv = some (.row row))
    (hrow : (pragmaRow inst).call_once () row = ok (.Err x))
    (walksSql : rusqlite.error.Error → Prop) (hwx : walksSql x)
    (hctx : RusqliteCtxSpec walksSql rootSql root T) :
    ∃ e, database.KeystoreDB.pragma inst self nm = ok (.Err e, self) ∧ root e = rootSql x := by
  sorry

/-- boundary(rusqlite::Connection::query_row): the statement pins what SQLite gives for the query
`PRAGMA persistent.{pname}` with no parameters (the observation `foundU`, one read); the value of a
PRAGMA is SQLite state that the model does not represent.
conditional: if the query gives no row, the result is an `Err e` whose root cause is of class
`other` (`QueryReturnedNoRows`, which has no source), and the database is returned unchanged.
Hypotheses: the PRAGMA is one that keystore2 reads at `T` (`PragmaRead`: `i32` for `auto_vacuum`,
`journal_size_limit`, `synchronous`, `schema_version` and `user_version`, `String` for
`journal_mode`); `to_owned` and `push_str` build the text (`StrToOwnedSpec`, `StringPushStrSpec`)
and `deref` views it (`StringDerefSpec`); `format` of the context message does not panic;
`QueryRowSpec`, and the connection of `self` is one of keystore2 (`KeystoreConn stock`); SQLite
gives no row, and the cause chain of `noRows` can be walked (`walksSql noRows`); the `context`
assumption for a `rusqlite` error.
message text not specified (idealisation I6)
Intent: rusqlite 0.32.1 `src/row.rs:101-106` (`QueryReturnedNoRows` for an empty result) and the
callers in maintenance.rs:483-497, which print "unknown value" when the read fails. -/
theorem pragma_no_row (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) {T : Type} (inst : FromSqlTrait T) (names : List String)
    (self : database.KeystoreDB) (nm : Str) (pname : String) (sv : Str)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (hread : PragmaRead inst names) (hpn : pname ∈ names)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec) (hsd : ExternalsMore.StringDerefSpec)
    (hfmt : AllocFmtFormatSpec)
    (hnm : ExternalsMore.utf8Bytes pname = nm.val)
    (hsv : sv.val = ExternalsMore.utf8Bytes (pragmaSql pname))
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock self.conn)
    (hfound : foundU self.conn sv = some .noRow)
    (walksSql : rusqlite.error.Error → Prop) (hwn : walksSql noRows)
    (hctx : RusqliteCtxSpec walksSql rootSql root T) :
    ∃ e, database.KeystoreDB.pragma inst self nm = ok (.Err e, self) ∧ root e = ErrRoot.other := by
  sorry

/-- boundary(rusqlite::Connection::query_row): the statement pins what SQLite gives for the query
`PRAGMA persistent.{pname}` with no parameters (the observation `foundU`, one read); the value of a
PRAGMA is SQLite state that the model does not represent.
conditional: if SQLite gives an error `x` before a row is read (the text does not prepare, or the
first step fails), the result is an `Err e` whose root cause is the root cause of `x` (`rootSql x`),
and the database is returned unchanged. Hypotheses: the PRAGMA is one that keystore2 reads at `T`
(`PragmaRead`: `i32` for `auto_vacuum`, `journal_size_limit`, `synchronous`, `schema_version` and
`user_version`, `String` for `journal_mode`); `to_owned` and `push_str` build the text
(`StrToOwnedSpec`, `StringPushStrSpec`) and `deref` views it (`StringDerefSpec`); `format` of the
context message does not panic; `QueryRowSpec`, and the connection of `self` is one of keystore2
(`KeystoreConn stock`); SQLite gives the error `x`, whose cause chain can be walked (`walksSql x`,
idealisation I3); the `context` assumption for a `rusqlite` error.
message text not specified (idealisation I6)
Intent: the callers in maintenance.rs:483-497 print "unknown value" when the read fails;
database.rs:3129 adds the context "failed to read pragma". -/
theorem pragma_error (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) {T : Type} (inst : FromSqlTrait T) (names : List String)
    (self : database.KeystoreDB) (nm : Str) (pname : String) (sv : Str)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (x : rusqlite.error.Error)
    (hread : PragmaRead inst names) (hpn : pname ∈ names)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec) (hsd : ExternalsMore.StringDerefSpec)
    (hfmt : AllocFmtFormatSpec)
    (hnm : ExternalsMore.utf8Bytes pname = nm.val)
    (hsv : sv.val = ExternalsMore.utf8Bytes (pragmaSql pname))
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock self.conn)
    (hfound : foundU self.conn sv = some (.failed x))
    (walksSql : rusqlite.error.Error → Prop) (hwx : walksSql x)
    (hctx : RusqliteCtxSpec walksSql rootSql root T) :
    ∃ e, database.KeystoreDB.pragma inst self nm = ok (.Err e, self) ∧ root e = rootSql x := by
  sorry

/-- exact: the row reader that `pragma` passes to `query_row` reads column 0 of the row with
`Row::get` at the `FromSql` instance of `T`, and returns what it returns.
Intent: the code database.rs:3128 (`|row| row.get(0)`): a PRAGMA query gives its value in the
first column. -/
theorem pragma_row_reads_column_zero {T : Type _} (inst : FromSqlTrait T)
    (row : rusqlite.row.Row) :
    (pragmaRow inst).call_once () row =
      rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex inst row 0#usize := by
  sorry

/-- conditional: the row reader of `pragma` at `i32`, on a row whose column 0 holds an integer `i`
in the range of `i32`, returns `Ok x` with the value `i`. Hypotheses: `RowGetSpec`; the assumption
about `FromSql` of `i32`; column 0 of `row` as said.
Intent: the code database.rs:3128 (`|row| row.get(0)`) and the caller maintenance.rs:490-497, which
prints the integer value of the PRAGMA. -/
theorem pragma_row_i32
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue) (row : rusqlite.row.Row)
    (v : rusqlite.types.value_ref.ValueRef) (i : Std.I64)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (h32 : ExternalsMore.I32FromSqlSpec vref fsk)
    (hc : cell row 0#usize = some v) (hv : vref v = .integer i)
    (hr : Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max) :
    ∃ x, (pragmaRow I32.Insts.RusqliteTypesFrom_sqlFromSql).call_once () row = ok (.Ok x) ∧
      x.val = i.val := by
  sorry

/-- conditional: the row reader of `pragma` at `i32`, on a row whose column 0 is missing, is an
integer outside the range of `i32`, or is not an integer (`NULL`, a real, text or a blob, for a
column whose name is valid UTF-8), returns an `Err x` whose root cause is of class `other`
(`InvalidColumnIndex`, `IntegralValueOutOfRange` or `InvalidColumnType`, which have no source).
Hypotheses: `RowGetSpec`; the assumption about `FromSql` of `i32`; column 0 of `row` as said.
Intent: the code database.rs:3128 and rusqlite 0.32.1 `src/row.rs:285-302` (the errors of
`Row::get`); the caller maintenance.rs:490-497 prints `-1` when the read fails. -/
theorem pragma_row_i32_bad
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue) (row : rusqlite.row.Row)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (h32 : ExternalsMore.I32FromSqlSpec vref fsk)
    (hbad : ∀ v, cell row 0#usize = some v →
      (∀ i : Std.I64, vref v = .integer i → i.val < Std.I32.min ∨ Std.I32.max < i.val) ∧
      ((¬ ∃ i, vref v = .integer i) → ExternalsMore.Utf8Ok (colName row 0#usize))) :
    ∃ x, (pragmaRow I32.Insts.RusqliteTypesFrom_sqlFromSql).call_once () row = ok (.Err x) ∧
      rootSql x = ErrRoot.other := by
  sorry

/-- conditional: the row reader of `pragma` at `String`, on a row whose column 0 holds text that is
the UTF-8 encoding of `s`, returns `Ok s`. Hypotheses: `RowGetStringSpec`; the assumption about
`FromSql` of `String`; column 0 of `row` as said.
Intent: the code database.rs:3128 (`|row| row.get(0)`) and the caller maintenance.rs:483-489, which
prints the text value of the PRAGMA (`journal_mode`). -/
theorem pragma_row_string
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue) (row : rusqlite.row.Row)
    (v : rusqlite.types.value_ref.ValueRef) (s : String)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : RowGetStringSpec cell colName fsk walksSql rootSql) (hstr : StringFromSqlSpec vref fsk)
    (hc : cell row 0#usize = some v) (hv : vref v = .text (ExternalsMore.utf8Bytes s)) :
    (pragmaRow alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql).call_once () row =
      ok (.Ok s) := by
  sorry

/-- conditional: the row reader of `pragma` at `String`, on a row whose column 0 is missing, is not
text (`NULL`, an integer, a real or a blob, for a column whose name is valid UTF-8), or is text that
is not valid UTF-8, returns an `Err x`; when column 0 is not text, the root cause of `x` is of class
`other` (`InvalidColumnIndex` or `InvalidColumnType`). For text that is not UTF-8 the error is
`FromSqlConversionFailure`, which wraps the `Utf8Error`, and its root cause is not stated.
Hypotheses: `RowGetStringSpec`; the assumption about `FromSql` of `String`; column 0 of `row` as
said.
Intent: the code database.rs:3128 and rusqlite 0.32.1 `src/row.rs:285-302`; the caller
maintenance.rs:483-489 prints "unknown value" when the read fails. -/
theorem pragma_row_string_bad
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue) (row : rusqlite.row.Row)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : RowGetStringSpec cell colName fsk walksSql rootSql) (hstr : StringFromSqlSpec vref fsk)
    (hbad : ∀ v, cell row 0#usize = some v →
      (∀ bs, vref v = .text bs → ¬ ExternalsMore.Utf8Ok bs) ∧
      ((¬ ∃ bs, vref v = .text bs) → ExternalsMore.Utf8Ok (colName row 0#usize))) :
    ∃ x, (pragmaRow alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql).call_once () row =
        ok (.Err x) ∧
      ((¬ ∃ v bs, cell row 0#usize = some v ∧ vref v = .text bs) → rootSql x = ErrRoot.other) := by
  sorry
