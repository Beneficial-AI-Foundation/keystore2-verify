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
`other`. Otherwise it returns the value that `column_result` returns, fails when it fails, and turns
a conversion error of kind `invalidType` or `outOfRange` into an error of class `other`. It adds no
context. Hypothesis: `RowGetAssumption` at the instance `inst`: the conjunct of `RowGetSpec` for
that type.
Intent: doc comment database/utils.rs:64 (returns the column value from the row, when the type is
known). -/
theorem sql_field_get {T : Type} (cell : ExternalsMore.RowCells)
    (fsk : FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot) (inst : FromSql T)
    (hget : ExternalsMore.RowGetAssumption cell fsk rootSql inst.column_result
      (Row.get Usize.Insts.RusqliteRowRowIndex inst))
    (i : Std.Usize) (row : Row) :
    (cell row i = none →
      ∃ e, SqlField.get inst (i, row) = ok (.Err e) ∧ rootSql e = ErrRoot.other) ∧
    ∀ v, cell row i = some v →
      (∀ x, inst.column_result v = ok (.Ok x) → SqlField.get inst (i, row) = ok (.Ok x)) ∧
      (∀ fe, inst.column_result v = ok (.Err fe) → fsk fe ≠ .other →
        ∃ e, SqlField.get inst (i, row) = ok (.Err e) ∧ rootSql e = ErrRoot.other) ∧
      (∀ f, inst.column_result v = fail f → SqlField.get inst (i, row) = fail f) := by
  sorry

end Keystore2Verify.DatabaseUtils
