/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.DatabaseUtils.SqlField

/-!
# Exported statements for `DatabaseUtils`

The statements of `Proofs/DatabaseUtils/`, restated with `recall`.
-/

namespace Keystore2Verify.DatabaseUtils

section SqlField
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open keystore2.rusqlite.row
open keystore2.database.utils
open rusqlite.types.from_sql

recall sql_field_get_invalid_type_panics {T : Type} (cell : ExternalsMore.RowCells)
    (colName : ExternalsMore.ColNames)
    (fsk : FromSqlError → ExternalsMore.FromSqlErrorKind)
    (walksSql : rusqlite.error.Error → Prop)
    (rootSql : rusqlite.error.Error → ErrRoot) (inst : FromSql T)
    (hget : ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql inst.column_result
      (Row.get Usize.Insts.RusqliteRowRowIndex inst))
    (index : Std.Usize) (row : Row) (v : rusqlite.types.value_ref.ValueRef) (fe : FromSqlError)
    (hcell : cell row index = some v)
    (hconv : inst.column_result v = ok (.Err fe))
    (hkind : fsk fe = .invalidType)
    (hname : ¬ ExternalsMore.Utf8Ok (colName row index)) :
    SqlField.get inst (index, row) = fail .panic

/-- info: 'Keystore2Verify.DatabaseUtils.sql_field_get_invalid_type_panics' depends on axioms: [propext,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.error.Error,
 Row,
 rusqlite.statement.Statement,
 Usize.Insts.RusqliteRowRowIndex.idx,
 Row.get,
 FromSqlError,
 rusqlite.types.value_ref.ValueRef] -/
#guard_msgs (whitespace := lax) in
#print axioms sql_field_get_invalid_type_panics

recall sql_field_get_conversion_fails {T : Type} (cell : ExternalsMore.RowCells)
    (colName : ExternalsMore.ColNames)
    (fsk : FromSqlError → ExternalsMore.FromSqlErrorKind)
    (walksSql : rusqlite.error.Error → Prop)
    (rootSql : rusqlite.error.Error → ErrRoot) (inst : FromSql T)
    (hget : ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql inst.column_result
      (Row.get Usize.Insts.RusqliteRowRowIndex inst))
    (index : Std.Usize) (row : Row) (v : rusqlite.types.value_ref.ValueRef) (f : Error)
    (hcell : cell row index = some v)
    (hconv : inst.column_result v = fail f) :
    SqlField.get inst (index, row) = fail f

/-- info: 'Keystore2Verify.DatabaseUtils.sql_field_get_conversion_fails' depends on axioms: [propext,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.error.Error,
 Row,
 rusqlite.statement.Statement,
 Usize.Insts.RusqliteRowRowIndex.idx,
 Row.get,
 FromSqlError,
 rusqlite.types.value_ref.ValueRef] -/
#guard_msgs (whitespace := lax) in
#print axioms sql_field_get_conversion_fails

end SqlField

end Keystore2Verify.DatabaseUtils

namespace keystore2.database.utils.SqlField
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals
open keystore2.rusqlite.row
open rusqlite.types.from_sql

recall new_spec (index : Std.Usize) (row : Row) :
    new index row ⦃ (result : SqlField) =>
      result = (index, row) ⦄

/-- info: 'keystore2.database.utils.SqlField.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound, Row] -/
#guard_msgs (whitespace := lax) in
#print axioms new_spec

recall get_spec {T : Type} (cell : ExternalsMore.RowCells)
    (colName : ExternalsMore.ColNames)
    (fsk : FromSqlError → ExternalsMore.FromSqlErrorKind)
    (walksSql : rusqlite.error.Error → Prop)
    (rootSql : rusqlite.error.Error → ErrRoot) (inst : FromSql T)
    (hget : ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql inst.column_result
      (Row.get Usize.Insts.RusqliteRowRowIndex inst))
    (index : Std.Usize) (row : Row)
    (hconv : ∀ v, cell row index = some v →
      inst.column_result v ⦃ (r : core.result.Result T FromSqlError) =>
        match r with
        | .Ok _ => True
        | .Err fe => fsk fe = .invalidType → ExternalsMore.Utf8Ok (colName row index) ⦄) :
    get inst (index, row) ⦃ (result : core.result.Result T rusqlite.error.Error) =>
      match result with
      | .Ok x => ∃ v, cell row index = some v ∧ inst.column_result v = ok (.Ok x)
      | .Err e =>
          (cell row index = none ∧ walksSql e ∧ rootSql e = ErrRoot.other) ∨
          ∃ v fe, cell row index = some v ∧ inst.column_result v = ok (.Err fe) ∧
            (fsk fe ≠ .other → walksSql e ∧ rootSql e = ErrRoot.other) ⦄

/-- info: 'keystore2.database.utils.SqlField.get_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.error.Error,
 Row,
 rusqlite.statement.Statement,
 Usize.Insts.RusqliteRowRowIndex.idx,
 Row.get,
 FromSqlError,
 rusqlite.types.value_ref.ValueRef] -/
#guard_msgs (whitespace := lax) in
#print axioms get_spec

end keystore2.database.utils.SqlField
