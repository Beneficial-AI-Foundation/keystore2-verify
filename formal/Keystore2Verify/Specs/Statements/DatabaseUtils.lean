import Keystore2Verify.Proofs.DatabaseUtils.SqlField

namespace Keystore2Verify.DatabaseUtils

section SqlField
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open keystore2.rusqlite.row
open keystore2.database.utils
open rusqlite.types.from_sql

recall sql_field_new (index : Std.Usize) (row : Row) :
    SqlField.new index row = ok (index, row)

recall sql_field_get {T : Type} (cell : ExternalsMore.RowCells)
    (colName : ExternalsMore.ColNames)
    (fsk : FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot) (inst : FromSql T)
    (hget : ExternalsMore.RowGetAssumption cell colName fsk rootSql inst.column_result
      (Row.get Usize.Insts.RusqliteRowRowIndex inst))
    (i : Std.Usize) (row : Row) :
    (cell row i = none →
      ∃ e, SqlField.get inst (i, row) = ok (.Err e) ∧ rootSql e = ErrRoot.other) ∧
    ∀ v, cell row i = some v →
      (∀ x, inst.column_result v = ok (.Ok x) → SqlField.get inst (i, row) = ok (.Ok x)) ∧
      (∀ fe, inst.column_result v = ok (.Err fe) →
        (fsk fe = .invalidType → ExternalsMore.Utf8Ok (colName row i)) →
        ∃ e, SqlField.get inst (i, row) = ok (.Err e) ∧
          (fsk fe ≠ .other → rootSql e = ErrRoot.other)) ∧
      (∀ f, inst.column_result v = fail f → SqlField.get inst (i, row) = fail f)

end SqlField

end Keystore2Verify.DatabaseUtils
