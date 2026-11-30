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
`pragmaSql pname`. The value of a PRAGMA is SQLite state that the model does not represent. -/

/-- boundary(rusqlite::Connection::query_row): the statement pins the query text
`PRAGMA persistent.{pname}`, the empty parameters, the row reader of column 0 at `T`, and the
outcome of the call. The value is SQLite state that the model does not represent.
conditional: if the query on the connection of `self` returns `Ok v`, the result is `Ok v` and the
database is returned unchanged. Hypotheses: `to_owned` and `push_str` build the text
(`StrToOwnedSpec`, `StringPushStrSpec`) and `deref` views it (`StringDerefSpec`); `format` of the
context message does not panic; `query_row` with the query `sv` returns `Ok v`; the `context`
assumption for a `rusqlite` error (with the observation `walksSql`).
Intent: the callers in maintenance.rs:483-495 print the value of the PRAGMA with the requested
name (`auto_vacuum`, `journal_mode`, ...), so the query must name it; doc comment database.rs:3125
("Retrieve a database PRAGMA config value"). -/
theorem pragma_value (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) {T : Type _}
    (inst : FromSqlTrait T) (self : database.KeystoreDB) (nm : Str) (pname : String)
    (v : T) (sv : Str)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec) (hsd : ExternalsMore.StringDerefSpec)
    (hfmt : AllocFmtFormatSpec)
    (hnm : ExternalsMore.utf8Bytes pname = nm.val)
    (hsv : sv.val = ExternalsMore.utf8Bytes (pragmaSql pname))
    (hquery : rusqlite.Connection.query_row Tuple.Insts.RusqliteParamsParams
      (pragmaRow inst) self.conn sv () () = ok (.Ok v))
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteCtxLaw walksSql rootSql root T) :
    database.KeystoreDB.pragma inst self nm = ok (.Ok v, self) := by
  sorry

/-- boundary(rusqlite::Connection::query_row): the statement pins the query text, the empty
parameters, the row reader and the outcome of the call, as in `pragma_value`.
conditional: if the query returns an error `x` (for example, the PRAGMA has no value, or the column
cannot be read as a `T`), the result is an `Err e` whose root cause is the root cause of the
`rusqlite` error `x` (`rootSql x`), and the database is returned unchanged. Hypotheses as in
`pragma_value`, except that `query_row` returns `Err x`, whose cause chain can be walked
(`walksSql x`: the walk ends and gives the same causes every time, idealisation I3).
message text not specified (idealisation I6)
Intent: the callers in maintenance.rs:483-495 print "unknown value" when the read fails;
database.rs:3129 adds the context "failed to read pragma". -/
theorem pragma_error (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) {T : Type _}
    (inst : FromSqlTrait T) (self : database.KeystoreDB) (nm : Str) (pname : String)
    (x : rusqlite.error.Error) (sv : Str)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec) (hsd : ExternalsMore.StringDerefSpec)
    (hfmt : AllocFmtFormatSpec)
    (hnm : ExternalsMore.utf8Bytes pname = nm.val)
    (hsv : sv.val = ExternalsMore.utf8Bytes (pragmaSql pname))
    (hquery : rusqlite.Connection.query_row Tuple.Insts.RusqliteParamsParams
      (pragmaRow inst) self.conn sv () () = ok (.Err x))
    (walksSql : rusqlite.error.Error → Prop) (hwx : walksSql x)
    (hctx : RusqliteCtxLaw walksSql rootSql root T) :
    ∃ e, database.KeystoreDB.pragma inst self nm = ok (.Err e, self) ∧
      root e = rootSql x := by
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
