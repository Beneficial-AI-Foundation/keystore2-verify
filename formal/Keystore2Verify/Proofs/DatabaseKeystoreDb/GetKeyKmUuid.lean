/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::database::KeystoreDB::get_key_km_uuid`

`get_key_km_uuid` reads the `km_uuid` column of a key entry with `query_row`. Its row reader reads
column 0 of the row as a `Uuid`.

`get_key_km_uuid` asks `query_row` for the `km_uuid` column of the key entry `key_id` and reads
column 0 of the row as a `Uuid`. The statements observe what SQLite gives for the query through
`foundS` (one read; `some` of the outcome, as the work of `query_row` outside the row reader
returns), the columns of the row through `cell`, `colName` and `vref`, and use the assumptions
about `query_row` (`QueryRowSpec`), `Row::get` (`RowGetSpec`) and the keystore2 contract for
`FromSql` of `Uuid` (`Database.UuidFromSqlContract`).

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeystoreDB.get_key_km_uuid.closure.Insts
namespace CoreOpsFunctionFnOnceTupleShared0RowResultUuidError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb

private theorem callOnceWithWalks (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (hu : Database.UuidFromSqlContract vref fsk)
    (hname : ∀ v, cell row 0#usize = some v → (¬ ∃ bs, vref v = .blob bs) →
      ExternalsMore.Utf8Ok (colName row 0#usize)) :
    call_once () row ⦃ (result : core.result.Result database.Uuid rusqlite.error.Error) =>
      match result with
      | .Ok u => ∃ v bs, cell row 0#usize = some v ∧ vref v = .blob bs ∧ bs.length = 16 ∧
          u.val = bs
      | .Err x =>
          (∀ v, cell row 0#usize = some v → ∀ bs, vref v = .blob bs → bs.length ≠ 16) ∧
          rootSql x = ErrRoot.other ∧ walksSql x ⦄ := by
  unfold call_once
  have hg := hrg.2.2.2.2.1 row 0#usize
  cases hc : cell row 0#usize with
  | none =>
    obtain ⟨e, he, hw, hr⟩ := hg.1 hc
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr he as ⟨r, hr'⟩
    subst hr'
    exact ⟨(fun _ h => by cases h), hr, hw⟩
  | some v =>
    have hv := hg.2 v hc
    by_cases hblob : ∃ bs, vref v = .blob bs
    · obtain ⟨bs, hbs⟩ := hblob
      by_cases hlen : bs.length = 16
      · obtain ⟨u, hcu, huv⟩ := (hu.2.2 v).1 bs hbs hlen
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hv.1 u hcu) as ⟨r, hr'⟩
        subst hr'
        exact ⟨v, bs, rfl, hbs, hlen, huv⟩
      · obtain ⟨fe, hfe, hk⟩ := (hu.2.2 v).2.1 bs hbs hlen
        obtain ⟨e, he, hw, hr⟩ := hv.2.2.2.1 fe bs.length hfe hk
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr he as ⟨r, hr'⟩
        subst hr'
        refine ⟨?_, hr, hw⟩
        intro w hw cs hcs
        have h := Option.some.inj hw
        subst w
        have h := ExternalsMore.SqlValue.blob.inj (hbs.symm.trans hcs)
        simpa [← h] using hlen
    · obtain ⟨fe, hfe, hk⟩ := (hu.2.2 v).2.2 hblob
      obtain ⟨e, he, hw, hr⟩ := hv.2.1 fe hfe hk (hname v hc hblob)
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr he as ⟨r, hr'⟩
      subst hr'
      refine ⟨?_, hr, hw⟩
      intro w hw cs hcs
      have h := Option.some.inj hw
      subst w
      exact False.elim (hblob ⟨cs, hcs⟩)

/-- **Spec theorem for
`keystore2::database::{keystore2::database::KeystoreDB}::get_key_km_uuid::{impl
core::ops::function::FnOnce<(&'_0 rusqlite::row::Row<'_1>,),
core::result::Result<keystore2::database::Uuid, rusqlite::error::Error>> for
keystore2::database::{keystore2::database::KeystoreDB}::get_key_km_uuid::{closure}}::call_once`**

conditional: the row reader of `get_key_km_uuid`, on a row whose column 0 holds a blob of 16
bytes, returns `Ok u` where `u` holds those bytes. On a row whose column 0 is missing or is not a
blob of 16 bytes, it returns an error that is its own root cause, of class `other`.
Hypotheses: `RowGetSpec`; the contract for `FromSql` of `Uuid`; if column 0 of `row` is not a blob
at all, its name is valid UTF-8 (the name `km_uuid` of the query).
Intent: the code database.rs:2528 (`|row| row.get(0)`) and the length check of `FromSql for Uuid`
(database.rs:347-353); the test `test_set_blob` (database/tests.rs:468) reads a stored uuid back.
Intent: the length check of `FromSql for Uuid` (database.rs:347-353) rejects a blob of another
length; `Row::get` rejects a missing column or another type. -/
@[step]
theorem call_once_spec (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (hu : Database.UuidFromSqlContract vref fsk)
    (hname : ∀ v, cell row 0#usize = some v → (¬ ∃ bs, vref v = .blob bs) →
      ExternalsMore.Utf8Ok (colName row 0#usize)) :
    call_once () row ⦃ (result : core.result.Result database.Uuid rusqlite.error.Error) =>
      match result with
      | .Ok u => ∃ v bs, cell row 0#usize = some v ∧ vref v = .blob bs ∧ bs.length = 16 ∧
          u.val = bs
      | .Err x =>
          (∀ v, cell row 0#usize = some v → ∀ bs, vref v = .blob bs → bs.length ≠ 16) ∧
          rootSql x = ErrRoot.other ⦄ := by
  step with callOnceWithWalks cell colName fsk rootSql vref row walksSql hrg hu hname as ⟨r, hr⟩
  cases r with
  | Ok u => exact hr
  | Err x => exact ⟨hr.1, hr.2.1⟩

end CoreOpsFunctionFnOnceTupleShared0RowResultUuidError
end keystore2.database.KeystoreDB.get_key_km_uuid.closure.Insts

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::get_key_km_uuid`**

boundary(rusqlite::Connection::query_row): `foundS` observes one SQLite lookup on `conn tx`.
The query selects `km_uuid` from `persistent.keyentry` by `key_id`. The table contents
are outside the model.
conditional: if the query for the key entry `key_id` gives a first row whose column 0 holds a blob
of 16 bytes, the result is `Ok u` where `u` holds those bytes. If it gives a first row whose column
0 holds a value that is not a blob of 16 bytes (a value of another type, such as text, an integer
or `NULL`, or a blob of another length, such as 15 bytes), the result is an `Err e` of root class
`other`. The query selects one column, so a row that SQLite gives for it has a column 0 (perhaps
`NULL`), and a table without the column `km_uuid` makes the query fail before there is a row; a
row without a column 0 is a boundary case of the row reader, which its spec theorem covers. If it
gives no row (no key entry has this id), the result is an `Err e` of root class `other` (the error
`QueryReturnedNoRows`). If SQLite gives an error `x` for the query (it does not prepare, or the step
fails), the result is an `Err e` whose root cause is the root cause of `x` (`rootSql x`).
Hypotheses: `TxDerefSpec conn`; `QueryRowSpec`, and `conn tx` is a connection of keystore2
(`KeystoreConn stock`); `format` and `from_str_nonconst` do not panic; the `context` assumption for
a `rusqlite` error; for the query `SELECT km_uuid FROM persistent.keyentry WHERE id = ?` with the
parameter `key_id` on the connection `conn tx`, the work of `query_row` outside the row reader
returns (`foundS` is not `none`). Only when SQLite gives a row `row`: `RowGetSpec` (which gives that
the cause chain of the error of the reader can be walked, `walksSql`: the errors of `Row::get` at
`Uuid` have no source), the contract for `FromSql` of `Uuid`, and the name of column 0 is valid
UTF-8 if it is not a blob. Only when SQLite gives no row: the cause chain of `QueryReturnedNoRows`
can be walked (`walksSql noRows`: it has no source). Only when SQLite gives an error `x`: its cause
chain can be walked (`walksSql x`: the walk ends and gives the same causes every time, idealisation
I3).
message text not specified (idealisation I6)
Intent: the caller `load_key_components` (database.rs:2771) puts the uuid of the key entry into the
loaded `KeyEntry`; the tests `test_insert_and_load_full_keyentry_domain_app`
(database/tests.rs:508) compare it with the uuid that was stored.
Intent: `query_row` returns `QueryReturnedNoRows` for an empty result (rusqlite
`src/row.rs:101-106`), and the caller `load_key_components` (database.rs:2771) fails the load.
Intent: the caller `load_key_components` (database.rs:2771) propagates the error with a context.
Intent: the length check of `FromSql for Uuid` (database.rs:347-353); the caller
`load_key_components` (database.rs:2771) fails the load. -/
@[step]
theorem get_key_km_uuid_spec (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (walksSql : rusqlite.error.Error → Prop)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : RusqliteCtxSpec walksSql rootSql root database.Uuid)
    (hfound : foundS (conn tx) kmUuidSql (i64Params key_id) ≠ none)
    (hrow : ∀ row, foundS (conn tx) kmUuidSql (i64Params key_id) = some (.row row) →
      ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql ∧
      Database.UuidFromSqlContract vref fsk ∧
      ∀ v, cell row 0#usize = some v → (¬ ∃ bs, vref v = .blob bs) →
        ExternalsMore.Utf8Ok (colName row 0#usize))
    (hnorow : foundS (conn tx) kmUuidSql (i64Params key_id) = some .noRow → walksSql noRows)
    (hfail : ∀ x, foundS (conn tx) kmUuidSql (i64Params key_id) = some (.failed x) →
      walksSql x) :
    get_key_km_uuid tx key_id ⦃ (result : core.result.Result database.Uuid anyhow.Error) =>
      match result with
      | .Ok u => ∃ row v bs, foundS (conn tx) kmUuidSql (i64Params key_id) = some (.row row) ∧
          cell row 0#usize = some v ∧ vref v = .blob bs ∧ bs.length = 16 ∧ u.val = bs
      | .Err e =>
          (foundS (conn tx) kmUuidSql (i64Params key_id) = some .noRow ∧
            root e = ErrRoot.other) ∨
          (∃ x, foundS (conn tx) kmUuidSql (i64Params key_id) = some (.failed x) ∧
            root e = rootSql x) ∨
          (∃ row, foundS (conn tx) kmUuidSql (i64Params key_id) = some (.row row) ∧
            (∀ v, cell row 0#usize = some v → ∀ bs, vref v = .blob bs → bs.length ≠ 16) ∧
            root e = ErrRoot.other) ⦄ := by
  let read :=
    get_key_km_uuid.closure.Insts.CoreOpsFunctionFnOnceTupleShared0RowResultUuidError
  let query := rusqlite.Connection.query_row Shared0SliceShared1P.Insts.RusqliteParamsParams
    read (conn tx) kmUuidSql (i64Params key_id) ()
  have hq' := hq.2.1 (conn tx) kmUuidSql key_id () ⟨hconn, rfl⟩
  have hr :
      ∃ r, query = ok r ∧ match r with
        | .Ok u => ∃ row v bs, foundS (conn tx) kmUuidSql (i64Params key_id) = some (.row row) ∧
            cell row 0#usize = some v ∧ vref v = .blob bs ∧ bs.length = 16 ∧ u.val = bs
        | .Err x => walksSql x ∧
            ((foundS (conn tx) kmUuidSql (i64Params key_id) = some .noRow ∧
              rootSql x = ErrRoot.other) ∨
            (∃ e, foundS (conn tx) kmUuidSql (i64Params key_id) = some (.failed e) ∧ x = e) ∨
            (∃ row, foundS (conn tx) kmUuidSql (i64Params key_id) = some (.row row) ∧
              (∀ v, cell row 0#usize = some v → ∀ bs, vref v = .blob bs → bs.length ≠ 16) ∧
              rootSql x = ErrRoot.other)) := by
    cases hs : foundS (conn tx) kmUuidSql (i64Params key_id) with
    | none => exact False.elim (hfound hs)
    | some rowOutcome =>
      cases rowOutcome with
      | row row =>
        obtain ⟨hg, hu, hn⟩ := hrow row hs
        obtain ⟨r, hr, hp⟩ :=
          open get_key_km_uuid.closure.Insts in
          Keystore2Verify.SpecStyle.spec_iff_ok.mp
            (CoreOpsFunctionFnOnceTupleShared0RowResultUuidError.callOnceWithWalks
              cell colName fsk rootSql vref row walksSql hg hu hn)
        have h := (hq'.1 row hs).trans hr
        cases r with
        | Ok u =>
          obtain ⟨v, bs, hv, hb, hl, hu⟩ := hp
          exact ⟨.Ok u, h, row, v, bs, rfl, hv, hb, hl, hu⟩
        | Err x =>
          exact ⟨.Err x, h, hp.2.2, Or.inr (Or.inr ⟨row, rfl, hp.1, hp.2.1⟩)⟩
      | noRow => exact ⟨.Err noRows, hq'.2.2.1 .captureless hs, hnorow hs, Or.inl ⟨rfl, hq.1⟩⟩
      | failed x =>
        exact ⟨.Err x, hq'.2.1 .captureless x hs, hfail x hs, Or.inr (Or.inl ⟨x, rfl, rfl⟩)⟩
  obtain ⟨r, hr, hp⟩ := hr
  dsimp only [query, read, kmUuidSql, i64Params] at hr
  unfold get_key_km_uuid
  step as ⟨c, hc⟩
  subst c
  simp only [hr]
  step as ⟨fmt⟩
  step as ⟨msg⟩
  step as ⟨s1, hs1⟩
  subst s1
  cases r with
  | Ok u =>
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hctx.1 (Or.inl rfl) u msg)
      as ⟨res, hres⟩
    subst res
    exact hp
  | Err x =>
    obtain ⟨e, he, hre⟩ := hctx.2 x msg hp.1
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr he as ⟨res, hres⟩
    subst res
    rcases hp.2 with ⟨hs, hroot⟩ | ⟨x', hs, rfl⟩ | ⟨row, hs, hb, hroot⟩
    · exact Or.inl ⟨hs, hre.trans hroot⟩
    · exact Or.inr (Or.inl ⟨x, hs, hre⟩)
    · exact Or.inr (Or.inr ⟨row, hs, hb, hre.trans hroot⟩)

end keystore2.database.KeystoreDB
