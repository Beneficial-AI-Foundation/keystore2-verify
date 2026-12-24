/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `SqlField`

`SqlField` pairs a column index with a rusqlite row. `new` builds the pair and `get` reads the
column with `Row::get`. The spec theorem of `get` leaves out the runs that fail; they are the two
equations `sql_field_get_invalid_type_panics` and `sql_field_get_conversion_fails`.

Source: "keystore2/src/database/utils.rs"
-/

namespace Keystore2Verify.DatabaseUtils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open keystore2.rusqlite.row
open keystore2.database.utils
open rusqlite.types.from_sql

/-- **Spec theorem for
`keystore2::database::utils::{keystore2::database::utils::SqlField<'a>}::get`**

boundary(rusqlite::Row::get): `rusqlite::Row::get` is left opaque by extraction, so the panic
result comes directly from its contract (`ExternalsMore.RowGetAssumption`). If the index is a
column of the row, its value `v` makes `column_result` return
an error of the kind `invalidType`, and the name of the column, seen through `colName`, is not valid
UTF-8, `get` fails with a panic (rusqlite panics while it builds the error). Hypothesis:
`ExternalsMore.RowGetAssumption` at the instance `inst`, which the caller supplies; for the seven
instances that `RowGetSpec` lists it is a conjunct of `RowGetSpec`.
Intent: doc comment database/utils.rs:64 (returns the column value from the row, when the type is
known); rusqlite 0.32.1 `Row::get` (src/row.rs:285-301) and `column_name_unwrap`
(src/column.rs:79-111, whose `expect` panics on a name that is not UTF-8). -/
theorem sql_field_get_invalid_type_panics {T : Type} (cell : ExternalsMore.RowCells)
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
    SqlField.get inst (index, row) = fail .panic := by
  unfold SqlField.get
  exact ((hget row index).2 v hcell).2.2.1 fe hconv hkind hname

/-- **Spec theorem for
`keystore2::database::utils::{keystore2::database::utils::SqlField<'a>}::get`**

boundary(Row::get): if the index is a column of the row and `column_result` fails on its value `v`,
`get` fails with the same error. Hypothesis: `RowGetAssumption` at the instance `inst`, which the
caller supplies; for the seven instances that `RowGetSpec` lists it is a conjunct of `RowGetSpec`.
Intent: doc comment database/utils.rs:64 (returns the column value from the row, when the type is
known); rusqlite 0.32.1 `Row::get` (src/row.rs:285-301) calls `column_result` once. -/
theorem sql_field_get_conversion_fails {T : Type} (cell : ExternalsMore.RowCells)
    (colName : ExternalsMore.ColNames)
    (fsk : FromSqlError → ExternalsMore.FromSqlErrorKind)
    (walksSql : rusqlite.error.Error → Prop)
    (rootSql : rusqlite.error.Error → ErrRoot) (inst : FromSql T)
    (hget : ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql inst.column_result
      (Row.get Usize.Insts.RusqliteRowRowIndex inst))
    (index : Std.Usize) (row : Row) (v : rusqlite.types.value_ref.ValueRef) (f : Error)
    (hcell : cell row index = some v)
    (hconv : inst.column_result v = fail f) :
    SqlField.get inst (index, row) = fail f := by
  unfold SqlField.get
  exact ((hget row index).2 v hcell).2.2.2.2.2.1 f hconv

end Keystore2Verify.DatabaseUtils

namespace keystore2.database.utils.SqlField
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals
open keystore2.rusqlite.row
open rusqlite.types.from_sql

/-- **Spec theorem for
`keystore2::database::utils::{keystore2::database::utils::SqlField<'a>}::new`**

exact: `new` never fails and returns the pair of the column index and the row. It does not
check that the index is a column of the row.
Intent: doc comment database/utils.rs:60 (creates a new `SqlField` with the given index and
row). -/
@[step]
theorem new_spec (index : Std.Usize) (row : Row) :
    new index row ⦃ (result : SqlField) =>
      result = (index, row) ⦄ := by
  unfold new
  step*

/-- **Spec theorem for
`keystore2::database::utils::{keystore2::database::utils::SqlField<'a>}::get`**

`self` is the pair `(index, row)`. `get` reads the column `index` of `row` with `Row::get` and
converts its value with the `column_result` of `T`. If the index is not a column of the row, it
returns an error of class `other` whose cause chain can be walked (`walksSql`). Otherwise it reads
the value `v` of the column: when `column_result v` returns `Ok x`, `get` returns `Ok x`; when it
returns a conversion error `fe`, `get` returns an error, which for the kinds `invalidType` and
`outOfRange` is of class `other` and has a cause chain that can be walked. For the kind `other`
(`FromSqlError::Other`, for example `String` on text that is not UTF-8, and `InvalidBlobSize`, for
example `[u8; 16]` on a blob of another length) the error is `FromSqlConversionFailure`, which gives
the wrapped conversion error through `source()`; its cause chain and root cause are not stated. It
adds no context. The pre-condition `hconv` leaves out the runs that fail: `column_result` fails on
the value (the equation `sql_field_get_conversion_fails`), or returns an `invalidType` error at a
column whose name, seen through `colName`, is not valid UTF-8, where rusqlite panics while it builds
the error (the equation `sql_field_get_invalid_type_panics`). Hypothesis: `RowGetAssumption` at the
instance `inst`, which the caller supplies; for the seven instances that `RowGetSpec` lists it is a
conjunct of `RowGetSpec` (not `String`, whose assumption is `DatabaseKeystoreDb.RowGetStringSpec`).
Intent: doc comment database/utils.rs:64 (returns the column value from the row, when the type is
known); rusqlite 0.32.1 `Row::get` (src/row.rs:285-301) documents the errors of a failed
conversion. -/
@[step]
theorem get_spec {T : Type} (cell : ExternalsMore.RowCells)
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
            (fsk fe ≠ .other → walksSql e ∧ rootSql e = ErrRoot.other) ⦄ := by
  unfold get
  cases hc : cell row index with
  | none =>
    obtain ⟨e, he, hw, hr⟩ := (hget row index).1 hc
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr he as ⟨x, hx⟩
    subst hx
    exact Or.inl ⟨hw, hr⟩
  | some v =>
    obtain ⟨r, hr, hok⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp (hconv v hc)
    cases r with
    | Ok x =>
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (((hget row index).2 v hc).1 x hr)
        as ⟨y, hy⟩
      subst hy
      exact ⟨v, rfl, hr⟩
    | Err fe =>
      cases hkind : fsk fe with
      | invalidType =>
        obtain ⟨e, he, hw, hr'⟩ := ((hget row index).2 v hc).2.1 fe hr hkind (hok hkind)
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr he as ⟨y, hy⟩
        subst hy
        exact Or.inr ⟨v, fe, rfl, hr, fun _ => ⟨hw, hr'⟩⟩
      | outOfRange n =>
        obtain ⟨e, he, hw, hr'⟩ := ((hget row index).2 v hc).2.2.2.1 fe n hr hkind
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr he as ⟨y, hy⟩
        subst hy
        exact Or.inr ⟨v, fe, rfl, hr, fun _ => ⟨hw, hr'⟩⟩
      | other =>
        obtain ⟨e, he⟩ := ((hget row index).2 v hc).2.2.2.2.1 fe hr hkind
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr he as ⟨y, hy⟩
        subst hy
        exact Or.inr ⟨v, fe, rfl, hr, fun hne => absurd hkind hne⟩

end keystore2.database.utils.SqlField
