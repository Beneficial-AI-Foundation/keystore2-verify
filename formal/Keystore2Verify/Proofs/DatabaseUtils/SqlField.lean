import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore

namespace Keystore2Verify.DatabaseUtils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open keystore2.rusqlite.row
open keystore2.database.utils
open rusqlite.types.from_sql

/-- exact: `new` never fails and returns the pair of the column index and the row. It does not
check that the index is a column of the row. -/
theorem sql_field_new (index : Std.Usize) (row : Row) :
    SqlField.new index row = ok (index, row) := by
  sorry

/-- conditional: `get` reads the column of the field with `Row::get` and converts it with the
`column_result` of `T`. If the index is not a column of the row, it returns an error of class
`other` whose cause chain can be walked (`walksSql`). Otherwise it returns the value that
`column_result` returns, fails when it fails, and turns every conversion error into an error: for
the kind `outOfRange`, and for the kind `invalidType` at a column whose name, seen through
`colName`, is valid UTF-8, an error of class `other` whose cause chain can be walked; for the kind
`invalidType` at a column whose name is not valid UTF-8 it fails with a panic (rusqlite panics
while it builds the error); for the kind `other` (`FromSqlError::Other`, for example `String` on
text that is not UTF-8, and `InvalidBlobSize`, for example `[u8; 16]` on a blob of another length)
it is `FromSqlConversionFailure`, whose root cause, the wrapped conversion error, is not stated. It
adds no context. Hypothesis: `RowGetAssumption` at the instance `inst`: the conjunct of
`RowGetSpec` for that type.
Intent: doc comment database/utils.rs:64 (returns the column value from the row, when the type is
known); rusqlite 0.32.1 `Row::get` (src/row.rs:285-301) documents the errors of a failed
conversion. -/
theorem sql_field_get {T : Type} (cell : ExternalsMore.RowCells)
    (colName : ExternalsMore.ColNames)
    (fsk : FromSqlError → ExternalsMore.FromSqlErrorKind)
    (walksSql : rusqlite.error.Error → Prop)
    (rootSql : rusqlite.error.Error → ErrRoot) (inst : FromSql T)
    (hget : ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql inst.column_result
      (Row.get Usize.Insts.RusqliteRowRowIndex inst))
    (i : Std.Usize) (row : Row) :
    (cell row i = none →
      ∃ e, SqlField.get inst (i, row) = ok (.Err e) ∧ walksSql e ∧ rootSql e = ErrRoot.other) ∧
    ∀ v, cell row i = some v →
      (∀ x, inst.column_result v = ok (.Ok x) → SqlField.get inst (i, row) = ok (.Ok x)) ∧
      (∀ fe, inst.column_result v = ok (.Err fe) → fsk fe = .invalidType →
        ExternalsMore.Utf8Ok (colName row i) →
        ∃ e, SqlField.get inst (i, row) = ok (.Err e) ∧ walksSql e ∧
          rootSql e = ErrRoot.other) ∧
      (∀ fe, inst.column_result v = ok (.Err fe) → fsk fe = .invalidType →
        ¬ ExternalsMore.Utf8Ok (colName row i) → SqlField.get inst (i, row) = fail .panic) ∧
      (∀ fe n, inst.column_result v = ok (.Err fe) → fsk fe = .outOfRange n →
        ∃ e, SqlField.get inst (i, row) = ok (.Err e) ∧ walksSql e ∧
          rootSql e = ErrRoot.other) ∧
      (∀ fe, inst.column_result v = ok (.Err fe) → fsk fe = .other →
        ∃ e, SqlField.get inst (i, row) = ok (.Err e)) ∧
      (∀ f, inst.column_result v = fail f → SqlField.get inst (i, row) = fail f) := by
  sorry

end Keystore2Verify.DatabaseUtils
