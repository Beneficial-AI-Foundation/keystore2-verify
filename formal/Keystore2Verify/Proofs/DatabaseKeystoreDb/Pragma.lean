/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::database::KeystoreDB::pragma`

`pragma` reads the value of one PRAGMA of the persistent database. It builds the query
`PRAGMA persistent.{name}` and reads column 0 of the first row at the requested type.

`pragma` builds the query `PRAGMA persistent.{name}` with `to_owned` and `push_str` (translation
patch `05`), passes it to `query_row` with no parameters and the row reader of column 0, and adds a
context to an error. `name` holds the text `pname`, and `sv` is the query text `pragmaSql pname`.
The statements observe what SQLite gives for the query through `foundU` (one read; `some` of the
outcome, as the work of `query_row` outside the row reader returns), at the names and types that
keystore2 reads (`PragmaRead`), and the column of the row through `cell` and `vref`. The value of a
PRAGMA is SQLite state that the model does not represent.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeystoreDB.pragma.closure.Insts
namespace CoreOpsFunctionFnOnceTupleShared0RowResultTError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open rusqlite.types.from_sql renaming FromSql → FromSqlTrait

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::pragma::{impl
core::ops::function::FnOnce<(&'_0 rusqlite::row::Row<'_1>,), core::result::Result<T,
rusqlite::error::Error>> for
keystore2::database::{keystore2::database::KeystoreDB}::pragma::{closure}<T>}::call_once`**

conditional: the row reader of `pragma` reads column 0 of the row with `Row::get` at the `FromSql`
instance `inst` of `T` (`pragma_row_reads_column_zero`). If column 0 holds `v` and `column_result`
of `inst` returns `Ok x` on it, the result is `Ok x`. If column 0 is missing, the result is an
`Err x` whose root cause is of class `other` (`InvalidColumnIndex`, which has no source). If
`column_result` returns an error `fe` on column 0, the result is an `Err x`; when the kind of `fe`
is not `other` (`InvalidColumnType` or `IntegralValueOutOfRange`, which have no source), the root
cause of `x` is of class `other`; for the kind `other` (`FromSqlConversionFailure`, which wraps the
conversion error) the root cause of `x` is not stated. With `RowGetSpec` and the assumption about
`FromSql` of `i32` (the `i32` reads of maintenance.rs:490-497), an integer column `i` in the range
of `i32` gives `Ok` of the value `i`, and a column that is missing, is an integer outside the range
of `i32`, or is not an integer gives an error of class `other`. With `RowGetStringSpec` and the
assumption about `FromSql` of `String` (`journal_mode`, maintenance.rs:483-489), text that is the
UTF-8 encoding of `s` gives `Ok s`, a column that is missing or is not text gives an error of class
`other`, and text that is not valid UTF-8 gives an error.
Hypotheses: `Row::get` at `inst` with a `usize` index is `ExternalsMore.RowGetAssumption` for the
`column_result` of `inst` (`RowGetSpec` states it at `i32`, `RowGetStringSpec` at `String`); if
column 0 holds `v`, `column_result` returns on it, and if it returns an error of the kind
`invalidType`, the name of column 0 is valid UTF-8.
Intent: the code database.rs:3128 (`|row| row.get(0)`) and the caller maintenance.rs:490-497, which
prints the integer value of the PRAGMA.
Intent: the code database.rs:3128 and rusqlite 0.32.1 `src/row.rs:285-302` (the errors of
`Row::get`); the caller maintenance.rs:490-497 prints `-1` when the read fails.
Intent: the code database.rs:3128 (`|row| row.get(0)`) and the caller maintenance.rs:483-489, which
prints the text value of the PRAGMA (`journal_mode`).
Intent: the code database.rs:3128 and rusqlite 0.32.1 `src/row.rs:285-302`; the caller
maintenance.rs:483-489 prints "unknown value" when the read fails. -/
@[step]
theorem call_once_spec {T : Type} (inst : FromSqlTrait T)
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot) (row : rusqlite.row.Row)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql inst.column_result
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex inst))
    (hcr : ∀ v, cell row 0#usize = some v → inst.column_result v ⦃
      (r : core.result.Result T rusqlite.types.from_sql.FromSqlError) =>
        ∀ fe, r = .Err fe → fsk fe = .invalidType →
          ExternalsMore.Utf8Ok (colName row 0#usize) ⦄) :
    call_once inst () row ⦃ (result : core.result.Result T rusqlite.error.Error) =>
      match result with
      | .Ok x => ∃ v, cell row 0#usize = some v ∧ inst.column_result v = ok (.Ok x)
      | .Err x =>
          (cell row 0#usize = none ∧ rootSql x = ErrRoot.other) ∨
          (∃ v fe, cell row 0#usize = some v ∧ inst.column_result v = ok (.Err fe) ∧
            (fsk fe ≠ .other → rootSql x = ErrRoot.other)) ⦄ := by
  unfold call_once
  have hg := hrg row 0#usize
  cases hc : cell row 0#usize with
  | none =>
    obtain ⟨e, he, -, hr⟩ := hg.1 hc
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr he
    subst_vars
    exact Or.inl hr
  | some v =>
    obtain ⟨r, hr, hp⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp (hcr v hc)
    have hv := hg.2 v hc
    cases r with
    | Ok x =>
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hv.1 x hr)
      subst_vars
      exact ⟨v, rfl, hr⟩
    | Err fe =>
      cases hk : fsk fe with
      | invalidType =>
        obtain ⟨e, he, -, hroot⟩ := hv.2.1 fe hr hk (hp fe rfl hk)
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr he
        subst_vars
        exact Or.inr ⟨v, fe, rfl, hr, fun _ => hroot⟩
      | outOfRange n =>
        obtain ⟨e, he, -, hroot⟩ := hv.2.2.2.1 fe n hr hk
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr he
        subst_vars
        exact Or.inr ⟨v, fe, rfl, hr, fun _ => hroot⟩
      | other =>
        obtain ⟨e, he⟩ := hv.2.2.2.2.1 fe hr hk
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr he
        subst_vars
        exact Or.inr ⟨v, fe, rfl, hr, fun h => (h hk).elim⟩

end CoreOpsFunctionFnOnceTupleShared0RowResultTError
end keystore2.database.KeystoreDB.pragma.closure.Insts

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open rusqlite.types.from_sql renaming FromSql → FromSqlTrait

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::pragma`**

boundary(rusqlite::Connection::query_row): the statement pins what SQLite gives for the query
`PRAGMA persistent.{pname}` with no parameters (the observation `foundU`, one read); the value of a
PRAGMA is SQLite state that the model does not represent.
conditional: the database is returned unchanged. If SQLite gives a first row on which the row
reader (column 0 at `T`) returns `Ok v`, the result is `Ok v`; with the spec theorem of the row
reader, `v` is the value of column 0. If the row reader returns an error `x` on that row (column 0
missing, or a value that `T` does not accept), the result is an `Err e` whose root cause is the root
cause of `x` (`rootSql x`). If the query gives no row, the result is an `Err e` whose root cause is
of class `other` (`QueryReturnedNoRows`, which has no source). If SQLite gives an error `x` before a
row is read (the text does not prepare, or the first step fails), the result is an `Err e` whose
root cause is the root cause of `x`.
Hypotheses: the PRAGMA is one that keystore2 reads at `T` (`PragmaRead`: `i32` for `auto_vacuum`,
`journal_size_limit`, `synchronous`, `schema_version` and `user_version`, `String` for
`journal_mode`); `to_owned` and `push_str` build the text (`StrToOwnedSpec`, `StringPushStrSpec`)
and `deref` views it (`StringDerefSpec`); `format` of the context message does not panic;
`QueryRowSpec`, and the connection of `self` is one of keystore2 (`KeystoreConn stock`); the work of
`query_row` outside the row reader returns (`foundU` is not `none`); the `context` assumption for a
`rusqlite` error (with the observation `walksSql`). Only when SQLite gives a row: the reader returns
on it, and the cause chain of an error `x` that it returns can be walked (`walksSql x`,
idealisation I3). Only when SQLite gives no row: the cause chain of `noRows` can be walked. Only
when SQLite gives an error `x`: its cause chain can be walked.
message text not specified (idealisation I6)
Intent: the callers in maintenance.rs:483-503 print the value of the PRAGMA with the requested
name, so the query must name it; doc comment database.rs:3125 ("Retrieve a database PRAGMA config
value"); the code database.rs:3128 (`|row| row.get(0)`).
Intent: the code database.rs:3128-3129 (`query_row` returns the error of the reader, and the context
is added); the callers in maintenance.rs:483-497 print "unknown value" when the read fails.
Intent: rusqlite 0.32.1 `src/row.rs:101-106` (`QueryReturnedNoRows` for an empty result) and the
callers in maintenance.rs:483-497, which print "unknown value" when the read fails.
Intent: the callers in maintenance.rs:483-497 print "unknown value" when the read fails;
database.rs:3129 adds the context "failed to read pragma". -/
@[step]
theorem pragma_spec (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) {T : Type} (inst : FromSqlTrait T) (names : List String)
    (self : database.KeystoreDB) («name» : Str) (pname : String) (sv : Str)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (hread : PragmaRead inst names) (hpn : pname ∈ names)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec) (hsd : ExternalsMore.StringDerefSpec)
    (hfmt : AllocFmtFormatSpec)
    (hnm : ExternalsMore.utf8Bytes pname = «name».val)
    (hsv : sv.val = ExternalsMore.utf8Bytes (pragmaSql pname))
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock self.conn)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteCtxSpec walksSql rootSql root T)
    (hfound : foundU self.conn sv ≠ none)
    (hrow : ∀ row, foundU self.conn sv = some (.row row) →
      pragma.closure.Insts.CoreOpsFunctionFnOnceTupleShared0RowResultTError.call_once inst ()
        row ⦃ (r : core.result.Result T rusqlite.error.Error) =>
          ∀ x, r = .Err x → walksSql x ⦄)
    (hnorow : foundU self.conn sv = some .noRow → walksSql noRows)
    (hfail : ∀ x, foundU self.conn sv = some (.failed x) → walksSql x) :
    pragma inst self «name» ⦃
        ((res : core.result.Result T anyhow.Error), (db1 : database.KeystoreDB)) =>
      db1 = self ∧
      match res with
      | .Ok v => ∃ row, foundU self.conn sv = some (.row row) ∧
          pragma.closure.Insts.CoreOpsFunctionFnOnceTupleShared0RowResultTError.call_once inst ()
            row = ok (.Ok v)
      | .Err e =>
          (∃ row x, foundU self.conn sv = some (.row row) ∧
            pragma.closure.Insts.CoreOpsFunctionFnOnceTupleShared0RowResultTError.call_once inst ()
              row = ok (.Err x) ∧
            root e = rootSql x) ∨
          (foundU self.conn sv = some .noRow ∧ root e = ErrRoot.other) ∨
          (∃ x, foundU self.conn sv = some (.failed x) ∧ root e = rootSql x) ⦄ := by
  have hlen : (ExternalsMore.utf8Bytes (pragmaSql pname)).length ≤ Std.Usize.max := by
    rw [← hsv]
    exact sv.property
  let read := pragma.closure.Insts.CoreOpsFunctionFnOnceTupleShared0RowResultTError inst
  let query :=
    rusqlite.Connection.query_row Tuple.Insts.RusqliteParamsParams read self.conn sv () ()
  have hq' :
      (∀ row, foundU self.conn sv = some (.row row) → query = read.call_once () row) ∧
      (∀ x, foundU self.conn sv = some (.failed x) → query = ok (.Err x)) ∧
      (foundU self.conn sv = some .noRow → query = ok (.Err noRows)) := by
    cases hread with
    | i32 =>
      have hh := hq.2.2.2.1 self.conn sv () () ⟨hconn, pname, hpn, hsv⟩
      exact ⟨hh.1, hh.2.1 .captureless, hh.2.2.1 .captureless⟩
    | string =>
      have hh := hq.2.2.2.2 self.conn sv () () ⟨hconn, pname, hpn, hsv⟩
      exact ⟨hh.1, hh.2.1 .captureless, hh.2.2.1 .captureless⟩
  have hr :
      ∃ r, query = ok r ∧ match r with
        | .Ok v => ∃ row, foundU self.conn sv = some (.row row) ∧ read.call_once () row = ok (.Ok v)
        | .Err x => walksSql x ∧
            ((∃ row, foundU self.conn sv = some (.row row) ∧ read.call_once () row = ok (.Err x)) ∨
              (foundU self.conn sv = some .noRow ∧ x = noRows) ∨
              foundU self.conn sv = some (.failed x)) := by
    cases hs : foundU self.conn sv with
    | none => exact False.elim (hfound hs)
    | some rowOutcome =>
      cases rowOutcome with
      | row row =>
        obtain ⟨r, hr, hw⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp (hrow row hs)
        have h := (hq'.1 row hs).trans hr
        cases r with
        | Ok v => exact ⟨.Ok v, h, row, rfl, hr⟩
        | Err x => exact ⟨.Err x, h, hw x rfl, Or.inl ⟨row, rfl, hr⟩⟩
      | noRow => exact ⟨.Err noRows, hq'.2.2 hs, hnorow hs, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      | failed x => exact ⟨.Err x, hq'.2.1 x hs, hfail x hs, Or.inr (Or.inr rfl)⟩
  obtain ⟨r, hr, hp⟩ := hr
  dsimp only [query, read] at hr
  unfold pragma
  step as ⟨s0, hs0⟩
  subst hs0
  step with Keystore2Verify.StepAdapters.string_push_str_spec hpush "PRAGMA persistent." pname
    «name» hnm as ⟨s1, hs1⟩
  subst hs1
  step as ⟨sql, hsql⟩
  · exact hlen
  have heq : sql = sv := Slice.ext sql sv (hsql.trans hsv.symm)
  subst sql
  simp only [hr]
  step*
  cases r with
  | Ok v =>
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hctx.1 (Or.inl rfl) v s2)
    subst_vars
    exact hp
  | Err x =>
    obtain ⟨e, he, hre⟩ := hctx.2 x s2 hp.1
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr he
    subst_vars
    rcases hp.2 with ⟨row, hs, hread⟩ | ⟨hs, rfl⟩ | hs
    · exact Or.inl ⟨row, x, hs, hread, hre⟩
    · exact Or.inr (Or.inl ⟨hs, hre.trans hq.1⟩)
    · exact Or.inr (Or.inr ⟨x, hs, hre⟩)

end keystore2.database.KeystoreDB

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open rusqlite.types.from_sql renaming FromSql → FromSqlTrait
open database.KeystoreDB.pragma.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultTError → pragmaRow

/-- exact: the row reader that `pragma` passes to `query_row` reads column 0 of the row with
`Row::get` at the `FromSql` instance of `T`, and returns what it returns.
Intent: the code database.rs:3128 (`|row| row.get(0)`): a PRAGMA query gives its value in the
first column. -/
theorem pragma_row_reads_column_zero {T : Type _} (inst : FromSqlTrait T)
    (row : rusqlite.row.Row) :
    (pragmaRow inst).call_once () row =
      rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex inst row 0#usize := by
  rfl

end Keystore2Verify.DatabaseKeystoreDb
