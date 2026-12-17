import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Database.EncryptedBy
import Keystore2Verify.Proofs.Database.Uuid
import Keystore2Verify.Proofs.DatabaseUtils.SqlField

/-!
# Spec theorems for `BlobMetaEntry`

`BlobMetaEntry` is one entry of the blob metadata of a key: an `EncryptedBy` tag, a salt, an
IV, an AEAD tag, a KeyMint uuid, a public key or a maximum boot level. The statements cover
`db_tag`, the construction from an SQL column `new_from_sql`, and the derived `eq`, `cmp` and
`partial_cmp`. The spec theorem of `new_from_sql` leaves out the runs that panic, which its
callers do not reach.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.BlobMetaEntry
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Database Keystore2Verify.Externals

/-- **Spec theorem for `keystore2::database::{keystore2::database::BlobMetaEntry}::db_tag`**

exact: `db_tag` never fails. It returns the number of the variant, in the order of the
declaration: `EncryptedBy` 0, `Salt` 1, `Iv` 2, `AeadTag` 3, `KmUuid` 4, `PublicKey` 5,
`MaxBootLevel` 6. The payload is ignored. -/
@[step]
theorem db_tag_spec (self : database.BlobMetaEntry) :
    db_tag self ⦃ (result : Std.I64) =>
      result.val = blobMetaEntryRank self ⦄ := by
  unfold db_tag
  cases self <;>
    simp [database.BlobMetaData.EncryptedBy, database.BlobMetaData.Salt,
      database.BlobMetaData.Iv, database.BlobMetaData.AeadTag,
      database.BlobMetaData.KmUuid, database.BlobMetaData.PublicKey,
      database.BlobMetaData.MaxBootLevel, blobMetaEntryRank] <;>
    step*

private lemma meta_msg_ok (hfs : CoreFmtArgumentsFromStrNonconstSpec)
    (hfmt : AllocFmtFormatSpec) (field : MetadataMessage) :
    ∃ s, field.inst.call_once () () = ok s := by
  have hstep : ∀ (t : Str),
      ∃ s, (do
        let a ← core.fmt.Arguments.from_str_nonconst t
        let s ← alloc.fmt.format a
        core.hint.must_use s) = ok s := fun t => by
    obtain ⟨a, ha⟩ := hfs t
    obtain ⟨s, hs⟩ := hfmt a
    exact ⟨s, by simp [ha, hs, core.hint.must_use]⟩
  cases field <;>
  · dsimp only [MetadataMessage.inst]
    first
    | unfold database.KeyMetaEntry.new_from_sql.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once
    | unfold database.KeyMetaEntry.new_from_sql.closure_1.Insts.CoreOpsFunctionFnOnceTupleString.call_once
    | unfold database.KeyMetaEntry.new_from_sql.closure_2.Insts.CoreOpsFunctionFnOnceTupleString.call_once
    | unfold database.KeyMetaEntry.new_from_sql.closure_3.Insts.CoreOpsFunctionFnOnceTupleString.call_once
    | unfold database.KeyMetaEntry.new_from_sql.closure_4.Insts.CoreOpsFunctionFnOnceTupleString.call_once
    | unfold database.BlobMetaEntry.new_from_sql.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once
    | unfold database.BlobMetaEntry.new_from_sql.closure_1.Insts.CoreOpsFunctionFnOnceTupleString.call_once
    | unfold database.BlobMetaEntry.new_from_sql.closure_2.Insts.CoreOpsFunctionFnOnceTupleString.call_once
    | unfold database.BlobMetaEntry.new_from_sql.closure_3.Insts.CoreOpsFunctionFnOnceTupleString.call_once
    | unfold database.BlobMetaEntry.new_from_sql.closure_4.Insts.CoreOpsFunctionFnOnceTupleString.call_once
    | unfold database.BlobMetaEntry.new_from_sql.closure_5.Insts.CoreOpsFunctionFnOnceTupleString.call_once
    | unfold database.BlobMetaEntry.new_from_sql.closure_6.Insts.CoreOpsFunctionFnOnceTupleString.call_once
    exact hstep _

private lemma branch_ok {T : Type} {f : T → database.BlobMetaEntry} {v : T}
    {inst : rusqlite.types.from_sql.FromSql T} {field : MetadataMessage}
    {data : database.utils.SqlField}
    (hget : database.utils.SqlField.get inst data = ok (.Ok v))
    (hkeeps : MetadataContextKeepsOk inst field data) :
    (do
      let r ← database.utils.SqlField.get inst data
      let r1 ← core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay field.inst r ()
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (f val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          database.BlobMetaEntry (core.convert.FromSame anyhow.Error) residual) =
      ok (.Ok (f v)) := by
  have hctx := hkeeps v hget
  simp only [hget, bind_ok]
  erw [hctx]
  simp [core.result.Result.Insts.CoreOpsTry.branch]

private lemma branch_err {T : Type} {f : T → database.BlobMetaEntry}
    {inst : rusqlite.types.from_sql.FromSql T} {field : MetadataMessage}
    {data : database.utils.SqlField}
    {walksSql : rusqlite.error.Error → Prop} {rootSql : rusqlite.error.Error → ErrRoot}
    {root : anyhow.Error → ErrRoot} {eSql : rusqlite.error.Error}
    (hget : database.utils.SqlField.get inst data = ok (.Err eSql))
    (hw : walksSql eSql) (hroot : rootSql eSql = ErrRoot.other)
    (hctx : RusqliteWithContextAssumption (T := T) walksSql rootSql root field)
    (hfs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec) :
    ∃ e, (do
      let r ← database.utils.SqlField.get inst data
      let r1 ← core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay field.inst r ()
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (f val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          database.BlobMetaEntry (core.convert.FromSame anyhow.Error) residual) =
      ok (.Err e) ∧ root e = ErrRoot.other := by
  obtain ⟨msg, hmsg⟩ := meta_msg_ok hfs hfmt field
  obtain ⟨e, he, hre⟩ := hctx.2 eSql msg hw hmsg
  dsimp only at he
  refine ⟨e, ?_, by rw [hre, hroot]⟩
  simp only [hget, bind_ok]
  erw [he]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

private lemma vec_tag_branch {f : alloc.vec.Vec Std.U8 → database.BlobMetaEntry}
    {field : MetadataMessage} {cell : ExternalsMore.RowCells}
    {vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue}
    {fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind}
    {colName : ExternalsMore.ColNames}
    {walksSql : rusqlite.error.Error → Prop} {rootSql : rusqlite.error.Error → ErrRoot}
    {root : anyhow.Error → ErrRoot} {data : database.utils.SqlField}
    (hrow : ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
      alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql.column_result
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
        alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql))
    (hfrom : sqlColumn cell vref data ≠ none → ExternalsMore.VecU8FromSqlSpec vref fsk)
    (hkeeps : MetadataContextKeepsOk alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql field data)
    (hctx : (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
      RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root field)
    (hfs : (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
      CoreFmtArgumentsFromStrNonconstSpec)
    (hfmt : (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) → AllocFmtFormatSpec)
    (hname : ∀ c, sqlColumn cell vref data = some c →
      ¬ ExternalsMore.Utf8Ok (colName data.2 data.1) → ∃ bs, c = .blob bs) :
    (do
      let r ← database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql data
      let r1 ← core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay field.inst r ()
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (f val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          database.BlobMetaEntry (core.convert.FromSame anyhow.Error) residual) ⦃
      (result : core.result.Result database.BlobMetaEntry anyhow.Error) =>
        match result with
        | .Ok entry => ∃ bs v, sqlColumn cell vref data = some (.blob bs) ∧
            entry = f v ∧ v.val = bs
        | .Err e => root e = ErrRoot.other ∧ ∀ bs, sqlColumn cell vref data ≠ some (.blob bs) ⦄ := by
  cases hcell : cell data.2 data.1 with
  | none =>
    have hcol : sqlColumn cell vref data = none := by simp [sqlColumn, hcell]
    have hnob : ∀ bs, sqlColumn cell vref data ≠ some (.blob bs) := by simp [hcol]
    obtain ⟨eSql, heSql, hw, hroot⟩ := (hrow data.2 data.1).1 hcell
    have hget : database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql
        data = ok (.Err eSql) := by
      unfold database.utils.SqlField.get; exact heSql
    obtain ⟨msg, hmsg⟩ := meta_msg_ok (hfs hnob) (hfmt hnob) field
    obtain ⟨e, he, hre⟩ := (hctx hnob).2 eSql msg hw hmsg
    dsimp only at he
    simp only [hget, bind_ok]
    erw [he]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, hre, hroot, hnob]
  | some v =>
    have hne : sqlColumn cell vref data ≠ none := by simp [sqlColumn, hcell]
    cases hv : vref v with
    | blob bs =>
      obtain ⟨x, hx, hxval⟩ := (hfrom hne v).1 bs hv
      have hget : database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql
          data = ok (.Ok x) := by
        unfold database.utils.SqlField.get
        exact ((hrow data.2 data.1).2 v hcell).1 x hx
      have hwc := hkeeps x hget
      simp only [hget, bind_ok]
      erw [hwc]
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok]
      exact ⟨bs, x, by simp [sqlColumn, hcell, hv], rfl, hxval⟩
    | null | integer _ | real | text _ =>
      have hnob' : ¬ ∃ bs, vref v = .blob bs := by simp [hv]
      have hnob : ∀ bs, sqlColumn cell vref data ≠ some (.blob bs) := by
        simp [sqlColumn, hcell, hv]
      have hutf : ExternalsMore.Utf8Ok (colName data.2 data.1) := by
        by_contra hnu
        obtain ⟨bs, hbs⟩ := hname (vref v) (by simp [sqlColumn, hcell]) hnu
        exact hnob' ⟨bs, hbs⟩
      obtain ⟨fe, hfe, hfsk⟩ := (hfrom hne v).2 hnob'
      obtain ⟨eSql, heSql, hw, hroot⟩ :=
        ((hrow data.2 data.1).2 v hcell).2.1 fe hfe hfsk hutf
      have hget : database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql
          data = ok (.Err eSql) := by
        unfold database.utils.SqlField.get; exact heSql
      obtain ⟨msg, hmsg⟩ := meta_msg_ok (hfs hnob) (hfmt hnob) field
      obtain ⟨e, he, hre⟩ := (hctx hnob).2 eSql msg hw hmsg
      dsimp only at he
      simp only [hget, bind_ok]
      erw [he]
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, hre, hroot, hnob]

/-- **Spec theorem for `keystore2::database::{keystore2::database::BlobMetaEntry}::new_from_sql`**

conditional: `new_from_sql` builds the entry whose number is `db_tag` from the column of `data`.
For the number 0 (`EncryptedBy`) a `NULL` column gives `Ok (EncryptedBy(Password))` and an
integer column `i` gives `Ok (EncryptedBy(KeyId(i)))`. For the numbers 1 (`Salt`), 2 (`Iv`), 3
(`AeadTag`) and 5 (`PublicKey`) a blob column gives `Ok` of the entry with `v` holding the bytes
of the blob. For the number 4 (`KmUuid`) a blob column of 16 bytes gives `Ok (KmUuid(u))` with
`u` holding those bytes. For the number 6 (`MaxBootLevel`) an integer column `i` in the range of
`i32` gives `Ok (MaxBootLevel(i))`. Otherwise it returns an error, and the statement gives the
class `other` of its root cause, not the error itself. In the Rust source that root cause is, for
a number of a variant, the `rusqlite` error of the read (`InvalidColumnIndex` for an index that
is not a column of the row, `InvalidColumnType` for a column of another kind,
`IntegralValueOutOfRange` for a blob of another length (`KmUuid`) or an integer out of the range
of `i32` (`MaxBootLevel`)), and, for a number that is not the number of a variant (below 0 or
above 6), the message of `anyhow!`: that branch does not read the column. The pre-condition
`hname` leaves out the runs where `Row::get` panics, before `with_context`: a column of another
kind whose name, seen through `colName`, is not valid UTF-8. The private decoder is called only on
column 1 of `SELECT tag, data` (ASCII column name `data`, database.rs:244, 256), so the panic of
`SqlField::get` on a column name that is not valid UTF-8 is unreachable on its callers (see the
generic `sql_field_get_invalid_type_panics` in `DatabaseUtils/SqlField.lean`).
Hypotheses, each only on the runs that make the call, grouped in three bundles: `hread`
(`BlobMetaRowReadContract`) holds, for the number of a variant, the component of `RowGetSpec` for
opaque `rusqlite::Row::get` at the type of the read (the errors that `Row::get` builds at this type
have no source, so their cause chain can be walked: `walksSql`) and, when the index is a column of
the row, the contract for the opaque `FromSql::column_result` decoder of that type
(`EncryptedByFromSqlContract` for tag 0 `EncryptedBy::column_result`, `VecU8FromSqlSpec`,
`UuidFromSqlContract` for tag 4 `Uuid::column_result`, or `I32FromSqlSpec`), from which the
per-column decoding results come;
`hctx` holds, when the read returns `Ok v`, that `with_context` returns `Ok v`
(`MetadataContextKeepsOk`; the closure is not called), and, when the read fails (the conditions of
the `Err` case below), `RusqliteWithContextAssumption` at its call of `with_context` with the same
`walksSql`; `hfmt` holds `CoreFmtArgumentsFromStrNonconstSpec` and `AllocFmtFormatSpec` for the
closure that builds the context message when the read fails (`BlobMetaColumnRejected`), and,
for any other number, `AllocFmtFormatSpec`, `AnyhowAdhocNewSpec` and `AnyhowMustUseSpec`.
message text not specified (idealisation I6).
Intent: doc comment database/utils.rs:109-110 (`new_from_sql` builds the entry of the given tag from
the field); the tests `test_set_blob` (database/tests.rs:468) and
`test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) load blob metadata back
unchanged. Doc comment database.rs:367-371 (`Password` is stored as `NULL`) and database.rs:231-233
(the boot level is an `i32`). -/
@[step]
theorem new_from_sql_spec (db_tag : Std.I64) (data : database.utils.SqlField)
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (walksSql : rusqlite.error.Error → Prop)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames)
    (hread : BlobMetaRowReadContract cell vref fsk colName walksSql rootSql db_tag data)
    (hctx : BlobMetaContextContract cell vref walksSql rootSql root db_tag data)
    (hfmt : BlobMetaFormatContract cell vref root db_tag data)
    (hname : ∀ c, sqlColumn cell vref data = some c →
      ¬ ExternalsMore.Utf8Ok (colName data.2 data.1) →
      (db_tag = 0#i64 → c = .null ∨ ∃ i, c = .integer i) ∧
      (db_tag = 1#i64 ∨ db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 4#i64 ∨
        db_tag = 5#i64 → ∃ bs, c = .blob bs) ∧
      (db_tag = 6#i64 → ∃ i, c = .integer i)) :
    new_from_sql db_tag data
      ⦃ (result : core.result.Result database.BlobMetaEntry anyhow.Error) =>
      match result with
      | .Ok entry =>
          0 ≤ db_tag.val ∧ db_tag.val ≤ 6 ∧
          (db_tag = 0#i64 →
            (sqlColumn cell vref data = some .null ∧ entry = .EncryptedBy .Password) ∨
            ∃ i, sqlColumn cell vref data = some (.integer i) ∧
              entry = .EncryptedBy (.KeyId i)) ∧
          (db_tag = 1#i64 → ∃ bs v, sqlColumn cell vref data = some (.blob bs) ∧
            entry = .Salt v ∧ v.val = bs) ∧
          (db_tag = 2#i64 → ∃ bs v, sqlColumn cell vref data = some (.blob bs) ∧
            entry = .Iv v ∧ v.val = bs) ∧
          (db_tag = 3#i64 → ∃ bs v, sqlColumn cell vref data = some (.blob bs) ∧
            entry = .AeadTag v ∧ v.val = bs) ∧
          (db_tag = 4#i64 → ∃ bs u, sqlColumn cell vref data = some (.blob bs) ∧
            bs.length = 16 ∧ entry = .KmUuid u ∧ u.val = bs) ∧
          (db_tag = 5#i64 → ∃ bs v, sqlColumn cell vref data = some (.blob bs) ∧
            entry = .PublicKey v ∧ v.val = bs) ∧
          (db_tag = 6#i64 → ∃ (i : Std.I64) (x : Std.I32),
            sqlColumn cell vref data = some (.integer i) ∧ Std.I32.min ≤ i.val ∧
            i.val ≤ Std.I32.max ∧ entry = .MaxBootLevel x ∧ x.val = i.val)
      | .Err e =>
          root e = ErrRoot.other ∧
          (db_tag = 0#i64 → sqlColumn cell vref data ≠ some .null ∧
            ∀ i, sqlColumn cell vref data ≠ some (.integer i)) ∧
          (db_tag = 1#i64 ∨ db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 5#i64 →
            ∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) ∧
          (db_tag = 4#i64 → ∀ bs, sqlColumn cell vref data = some (.blob bs) →
            bs.length ≠ 16) ∧
          (db_tag = 6#i64 → ∀ i : Std.I64, sqlColumn cell vref data = some (.integer i) →
            i.val < Std.I32.min ∨ Std.I32.max < i.val) ⦄ := by
  unfold new_from_sql
  split
  · -- tag 0: EncryptedBy
    have htag : (0#i64 : Std.I64) = 0#i64 := rfl
    have hrow := hread.1 htag
    have hfrom := hread.2.2.2.2.1 htag
    have hkeeps := hctx.1 htag
    cases hcell : cell data.2 data.1 with
    | none =>
      have hcol : sqlColumn cell vref data = none := by simp [sqlColumn, hcell]
      have hnn : sqlColumn cell vref data ≠ some .null := by simp [hcol]
      have hni : ∀ i, sqlColumn cell vref data ≠ some (.integer i) := by simp [hcol]
      have hrej : BlobMetaColumnRejected cell vref 0#i64 data :=
        Or.inl ⟨htag, hnn, hni⟩
      obtain ⟨eSql, heSql, hw, hroot⟩ := (hrow data.2 data.1).1 hcell
      have hget : database.utils.SqlField.get database.EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql
          data = ok (.Err eSql) := by
        unfold database.utils.SqlField.get; exact heSql
      obtain ⟨msg, hmsg⟩ := meta_msg_ok (hfmt.1 hrej) (hfmt.2.1 (Or.inl hrej)) .encryptedBy
      obtain ⟨e, he, hre⟩ := (hctx.2.2.2.2.2.2.2.1 htag hnn hni).2 eSql msg hw hmsg
      dsimp only at he
      simp only [hget, bind_ok]
      erw [he]
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, hre, hroot, hnn, hni]
      repeat' apply And.intro
      all_goals first | (rintro (h | h | h | h) <;> cases h)
    | some v =>
      have hne : sqlColumn cell vref data ≠ none := by simp [sqlColumn, hcell]
      cases hv : vref v with
      | null =>
        have hcr := ((hfrom hne).2 v).1 hv
        have hget : database.utils.SqlField.get
            database.EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql data =
            ok (.Ok .Password) := by
          unfold database.utils.SqlField.get
          exact ((hrow data.2 data.1).2 v hcell).1 .Password hcr
        have hwc := hkeeps .Password hget
        simp only [hget, bind_ok]
        erw [hwc]
        simp [core.result.Result.Insts.CoreOpsTry.branch, sqlColumn, hcell, hv]; decide
      | integer i =>
        have hcr := ((hfrom hne).2 v).2.1 i hv
        have hget : database.utils.SqlField.get
            database.EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql data =
            ok (.Ok (.KeyId i)) := by
          unfold database.utils.SqlField.get
          exact ((hrow data.2 data.1).2 v hcell).1 (.KeyId i) hcr
        have hwc := hkeeps (.KeyId i) hget
        simp only [hget, bind_ok]
        erw [hwc]
        simp [core.result.Result.Insts.CoreOpsTry.branch, sqlColumn, hcell, hv]; decide
      | real | text _ | blob _ =>
        have hnn : sqlColumn cell vref data ≠ some .null := by simp [sqlColumn, hcell, hv]
        have hni : ∀ i, sqlColumn cell vref data ≠ some (.integer i) := by
          simp [sqlColumn, hcell, hv]
        have hbad : ¬ (vref v = .null ∨ ∃ i, vref v = .integer i) := by simp [hv]
        have hutf : ExternalsMore.Utf8Ok (colName data.2 data.1) := by
          by_contra hnu
          exact hbad ((hname (vref v) (by simp [sqlColumn, hcell]) hnu).1 htag)
        obtain ⟨fe, hfe, hfsk⟩ := ((hfrom hne).2 v).2.2 hbad
        obtain ⟨eSql, heSql, hw, hroot⟩ :=
          ((hrow data.2 data.1).2 v hcell).2.1 fe hfe hfsk hutf
        have hget : database.utils.SqlField.get
            database.EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql data = ok (.Err eSql) := by
          unfold database.utils.SqlField.get; exact heSql
        have hrej : BlobMetaColumnRejected cell vref 0#i64 data :=
          Or.inl ⟨htag, hnn, hni⟩
        obtain ⟨msg, hmsg⟩ := meta_msg_ok (hfmt.1 hrej) (hfmt.2.1 (Or.inl hrej)) .encryptedBy
        obtain ⟨e, he, hre⟩ := (hctx.2.2.2.2.2.2.2.1 htag hnn hni).2 eSql msg hw hmsg
        dsimp only at he
        simp only [hget, bind_ok]
        erw [he]
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, hre, hroot, hnn, hni]
        repeat' apply And.intro
        all_goals first | (rintro (h | h | h | h) <;> cases h)
  · -- tag 1: Salt
    have htag : (1#i64 : Std.I64) = 1#i64 := rfl
    have hv := vec_tag_branch (f := .Salt) (field := .salt)
      (hread.2.1 (Or.inl htag)) (hread.2.2.2.2.2.1 (Or.inl htag)) (hctx.2.1 htag)
      (hctx.2.2.2.2.2.2.2.2.1 htag)
      (fun h => hfmt.1 (Or.inr (Or.inl ⟨Or.inl htag, h⟩)))
      (fun h => hfmt.2.1 (Or.inl (Or.inr (Or.inl ⟨Or.inl htag, h⟩))))
      (fun c hc hnu => (hname c hc hnu).2.1 (Or.inl htag))
    refine WP.spec_mono hv ?_
    rintro (entry | e) h
    · obtain ⟨bs, v, hcol, rfl, hval⟩ := h
      refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro _; exact ⟨bs, v, hcol, rfl, hval⟩
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
    · obtain ⟨hre, hnob⟩ := h
      refine ⟨hre, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro _; exact hnob
      · intro h; cases h
      · intro h; cases h
  · -- tag 2: Iv
    have htag : (2#i64 : Std.I64) = 2#i64 := rfl
    have hv := vec_tag_branch (f := .Iv) (field := .iv)
      (hread.2.1 (Or.inr (Or.inl htag))) (hread.2.2.2.2.2.1 (Or.inr (Or.inl htag)))
      (hctx.2.2.1 htag) (hctx.2.2.2.2.2.2.2.2.2.1 htag)
      (fun h => hfmt.1 (Or.inr (Or.inl ⟨Or.inr (Or.inl htag), h⟩)))
      (fun h => hfmt.2.1 (Or.inl (Or.inr (Or.inl ⟨Or.inr (Or.inl htag), h⟩))))
      (fun c hc hnu => (hname c hc hnu).2.1 (Or.inr (Or.inl htag)))
    refine WP.spec_mono hv ?_
    rintro (entry | e) h
    · obtain ⟨bs, v, hcol, rfl, hval⟩ := h
      refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro h; cases h
      · intro _; exact ⟨bs, v, hcol, rfl, hval⟩
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
    · obtain ⟨hre, hnob⟩ := h
      refine ⟨hre, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro _; exact hnob
      · intro h; cases h
      · intro h; cases h
  · -- tag 3: AeadTag
    have htag : (3#i64 : Std.I64) = 3#i64 := rfl
    have hv := vec_tag_branch (f := .AeadTag) (field := .aeadTag)
      (hread.2.1 (Or.inr (Or.inr (Or.inl htag))))
      (hread.2.2.2.2.2.1 (Or.inr (Or.inr (Or.inl htag))))
      (hctx.2.2.2.1 htag) (hctx.2.2.2.2.2.2.2.2.2.2.1 htag)
      (fun h => hfmt.1 (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl htag)), h⟩)))
      (fun h => hfmt.2.1 (Or.inl (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl htag)), h⟩))))
      (fun c hc hnu => (hname c hc hnu).2.1 (Or.inr (Or.inr (Or.inl htag))))
    refine WP.spec_mono hv ?_
    rintro (entry | e) h
    · obtain ⟨bs, v, hcol, rfl, hval⟩ := h
      refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro _; exact ⟨bs, v, hcol, rfl, hval⟩
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
    · obtain ⟨hre, hnob⟩ := h
      refine ⟨hre, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro _; exact hnob
      · intro h; cases h
      · intro h; cases h
  · -- tag 4: KmUuid
    have htag : (4#i64 : Std.I64) = 4#i64 := rfl
    have hrow := hread.2.2.1 htag
    have hfrom := hread.2.2.2.2.2.2.1 htag
    have hkeeps := hctx.2.2.2.2.1 htag
    cases hcell : cell data.2 data.1 with
    | none =>
      have hcol : sqlColumn cell vref data = none := by simp [sqlColumn, hcell]
      have hnob : ∀ bs, sqlColumn cell vref data = some (.blob bs) → bs.length ≠ 16 := by
        simp [hcol]
      have hrej : BlobMetaColumnRejected cell vref 4#i64 data :=
        Or.inr (Or.inr (Or.inl ⟨htag, hnob⟩))
      obtain ⟨eSql, heSql, hw, hroot⟩ := (hrow data.2 data.1).1 hcell
      have hget : database.utils.SqlField.get database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql
          data = ok (.Err eSql) := by
        unfold database.utils.SqlField.get; exact heSql
      obtain ⟨msg, hmsg⟩ := meta_msg_ok (hfmt.1 hrej) (hfmt.2.1 (Or.inl hrej)) .kmUuid
      obtain ⟨e, he, hre⟩ := (hctx.2.2.2.2.2.2.2.2.2.2.2.1 htag hnob).2 eSql msg hw hmsg
      dsimp only at he
      simp only [hget, bind_ok]
      erw [he]
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, hre, hroot]
      repeat' apply And.intro
      all_goals first | (intro _; exact hnob) | (rintro (h | h | h | h) <;> cases h)
    | some v =>
      have hne : sqlColumn cell vref data ≠ none := by simp [sqlColumn, hcell]
      cases hv : vref v with
      | blob bs =>
        by_cases hlen : bs.length = 16
        · obtain ⟨u, hu, huval⟩ := ((hfrom hne).2.2 v).1 bs hv hlen
          have hget : database.utils.SqlField.get
              database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql data = ok (.Ok u) := by
            unfold database.utils.SqlField.get
            exact ((hrow data.2 data.1).2 v hcell).1 u hu
          have hwc := hkeeps u hget
          simp only [hget, bind_ok]
          erw [hwc]
          simp [core.result.Result.Insts.CoreOpsTry.branch, sqlColumn, hcell, hv, hlen, huval]
          decide
        · have hnob : ∀ bs', sqlColumn cell vref data = some (.blob bs') → bs'.length ≠ 16 := by
            intro bs' hbs'
            simp [sqlColumn, hcell, hv] at hbs'
            subst hbs'; exact hlen
          obtain ⟨fe, hfe, hfsk⟩ := ((hfrom hne).2.2 v).2.1 bs hv hlen
          obtain ⟨eSql, heSql, hw, hroot⟩ :=
            ((hrow data.2 data.1).2 v hcell).2.2.2.1 fe bs.length hfe hfsk
          have hget : database.utils.SqlField.get
              database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql data = ok (.Err eSql) := by
            unfold database.utils.SqlField.get; exact heSql
          have hrej : BlobMetaColumnRejected cell vref 4#i64 data :=
            Or.inr (Or.inr (Or.inl ⟨htag, hnob⟩))
          obtain ⟨msg, hmsg⟩ := meta_msg_ok (hfmt.1 hrej) (hfmt.2.1 (Or.inl hrej)) .kmUuid
          obtain ⟨e, he, hre⟩ := (hctx.2.2.2.2.2.2.2.2.2.2.2.1 htag hnob).2 eSql msg hw hmsg
          dsimp only at he
          simp only [hget, bind_ok]
          erw [he]
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, hre, hroot]
          repeat' apply And.intro
          all_goals first | (intro _; exact hnob) | (rintro (h | h | h | h) <;> cases h)
      | null | integer _ | real | text _ =>
        have hnob' : ¬ ∃ bs, vref v = .blob bs := by simp [hv]
        have hnob : ∀ bs, sqlColumn cell vref data = some (.blob bs) → bs.length ≠ 16 := by
          simp [sqlColumn, hcell, hv]
        have hutf : ExternalsMore.Utf8Ok (colName data.2 data.1) := by
          by_contra hnu
          exact hnob' ((hname (vref v) (by simp [sqlColumn, hcell]) hnu).2.1
            (Or.inr (Or.inr (Or.inr (Or.inl htag)))))
        obtain ⟨fe, hfe, hfsk⟩ := ((hfrom hne).2.2 v).2.2 hnob'
        obtain ⟨eSql, heSql, hw, hroot⟩ :=
          ((hrow data.2 data.1).2 v hcell).2.1 fe hfe hfsk hutf
        have hget : database.utils.SqlField.get
            database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql data = ok (.Err eSql) := by
          unfold database.utils.SqlField.get; exact heSql
        have hrej : BlobMetaColumnRejected cell vref 4#i64 data :=
          Or.inr (Or.inr (Or.inl ⟨htag, hnob⟩))
        obtain ⟨msg, hmsg⟩ := meta_msg_ok (hfmt.1 hrej) (hfmt.2.1 (Or.inl hrej)) .kmUuid
        obtain ⟨e, he, hre⟩ := (hctx.2.2.2.2.2.2.2.2.2.2.2.1 htag hnob).2 eSql msg hw hmsg
        dsimp only at he
        simp only [hget, bind_ok]
        erw [he]
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, hre, hroot]
        repeat' apply And.intro
        all_goals first | (intro _; exact hnob) | (rintro (h | h | h | h) <;> cases h)
  · -- tag 5: PublicKey
    have htag : (5#i64 : Std.I64) = 5#i64 := rfl
    have hv := vec_tag_branch (f := .PublicKey) (field := .publicKey)
      (hread.2.1 (Or.inr (Or.inr (Or.inr htag))))
      (hread.2.2.2.2.2.1 (Or.inr (Or.inr (Or.inr htag))))
      (hctx.2.2.2.2.2.1 htag) (hctx.2.2.2.2.2.2.2.2.2.2.2.2.1 htag)
      (fun h => hfmt.1 (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr htag)), h⟩)))
      (fun h => hfmt.2.1 (Or.inl (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr htag)), h⟩))))
      (fun c hc hnu => (hname c hc hnu).2.1 (Or.inr (Or.inr (Or.inr (Or.inr htag)))))
    refine WP.spec_mono hv ?_
    rintro (entry | e) h
    · obtain ⟨bs, v, hcol, rfl, hval⟩ := h
      refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro _; exact ⟨bs, v, hcol, rfl, hval⟩
      · intro h; cases h
    · obtain ⟨hre, hnob⟩ := h
      refine ⟨hre, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro _; exact hnob
      · intro h; cases h
      · intro h; cases h
  · -- tag 6: MaxBootLevel
    have htag : (6#i64 : Std.I64) = 6#i64 := rfl
    have hrow := hread.2.2.2.1 htag
    have hfrom := hread.2.2.2.2.2.2.2 htag
    have hkeeps := hctx.2.2.2.2.2.2.1 htag
    cases hcell : cell data.2 data.1 with
    | none =>
      have hcol : sqlColumn cell vref data = none := by simp [sqlColumn, hcell]
      have hnoi : ∀ i : Std.I64, sqlColumn cell vref data = some (.integer i) →
          i.val < Std.I32.min ∨ Std.I32.max < i.val := by simp [hcol]
      have hrej : BlobMetaColumnRejected cell vref 6#i64 data :=
        Or.inr (Or.inr (Or.inr ⟨htag, hnoi⟩))
      obtain ⟨eSql, heSql, hw, hroot⟩ := (hrow data.2 data.1).1 hcell
      have hget : database.utils.SqlField.get I32.Insts.RusqliteTypesFrom_sqlFromSql data =
          ok (.Err eSql) := by
        unfold database.utils.SqlField.get; exact heSql
      obtain ⟨msg, hmsg⟩ := meta_msg_ok (hfmt.1 hrej) (hfmt.2.1 (Or.inl hrej)) .maxBootLevel
      obtain ⟨e, he, hre⟩ := (hctx.2.2.2.2.2.2.2.2.2.2.2.2.2 htag hnoi).2 eSql msg hw hmsg
      dsimp only at he
      simp only [hget, bind_ok]
      erw [he]
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, hre, hroot]
      repeat' apply And.intro
      all_goals first | (intro _; exact hnoi) | (rintro (h | h | h | h) <;> cases h)
    | some v =>
      have hne : sqlColumn cell vref data ≠ none := by simp [sqlColumn, hcell]
      cases hv : vref v with
      | integer i =>
        by_cases hrange : Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max
        · obtain ⟨x, hx, hxval⟩ := (hfrom hne v).1 i hv hrange.1 hrange.2
          have hget : database.utils.SqlField.get I32.Insts.RusqliteTypesFrom_sqlFromSql data =
              ok (.Ok x) := by
            unfold database.utils.SqlField.get
            exact ((hrow data.2 data.1).2 v hcell).1 x hx
          have hwc := hkeeps x hget
          simp only [hget, bind_ok]
          erw [hwc]
          simp [core.result.Result.Insts.CoreOpsTry.branch, sqlColumn, hcell, hv, hrange.1,
            hrange.2, hxval]; decide
        · have hout : i.val < Std.I32.min ∨ Std.I32.max < i.val := by omega
          have hnoi : ∀ i' : Std.I64, sqlColumn cell vref data = some (.integer i') →
              i'.val < Std.I32.min ∨ Std.I32.max < i'.val := by
            intro i' hi'
            simp [sqlColumn, hcell, hv] at hi'
            subst hi'; exact hout
          obtain ⟨fe, hfe, hfsk⟩ := (hfrom hne v).2.1 i hv hout
          obtain ⟨eSql, heSql, hw, hroot⟩ :=
            ((hrow data.2 data.1).2 v hcell).2.2.2.1 fe i.val hfe hfsk
          have hget : database.utils.SqlField.get I32.Insts.RusqliteTypesFrom_sqlFromSql data =
              ok (.Err eSql) := by
            unfold database.utils.SqlField.get; exact heSql
          have hrej : BlobMetaColumnRejected cell vref 6#i64 data :=
            Or.inr (Or.inr (Or.inr ⟨htag, hnoi⟩))
          obtain ⟨msg, hmsg⟩ := meta_msg_ok (hfmt.1 hrej) (hfmt.2.1 (Or.inl hrej)) .maxBootLevel
          obtain ⟨e, he, hre⟩ := (hctx.2.2.2.2.2.2.2.2.2.2.2.2.2 htag hnoi).2 eSql msg hw hmsg
          dsimp only at he
          simp only [hget, bind_ok]
          erw [he]
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, hre, hroot]
          repeat' apply And.intro
          all_goals first | (intro _; exact hnoi) | (rintro (h | h | h | h) <;> cases h)
      | null | real | text _ | blob _ =>
        have hnoi' : ¬ ∃ i, vref v = .integer i := by simp [hv]
        have hnoi : ∀ i : Std.I64, sqlColumn cell vref data = some (.integer i) →
            i.val < Std.I32.min ∨ Std.I32.max < i.val := by simp [sqlColumn, hcell, hv]
        have hutf : ExternalsMore.Utf8Ok (colName data.2 data.1) := by
          by_contra hnu
          exact hnoi' ((hname (vref v) (by simp [sqlColumn, hcell]) hnu).2.2 htag)
        obtain ⟨fe, hfe, hfsk⟩ := (hfrom hne v).2.2 hnoi'
        obtain ⟨eSql, heSql, hw, hroot⟩ :=
          ((hrow data.2 data.1).2 v hcell).2.1 fe hfe hfsk hutf
        have hget : database.utils.SqlField.get I32.Insts.RusqliteTypesFrom_sqlFromSql data =
            ok (.Err eSql) := by
          unfold database.utils.SqlField.get; exact heSql
        have hrej : BlobMetaColumnRejected cell vref 6#i64 data :=
          Or.inr (Or.inr (Or.inr ⟨htag, hnoi⟩))
        obtain ⟨msg, hmsg⟩ := meta_msg_ok (hfmt.1 hrej) (hfmt.2.1 (Or.inl hrej)) .maxBootLevel
        obtain ⟨e, he, hre⟩ := (hctx.2.2.2.2.2.2.2.2.2.2.2.2.2 htag hnoi).2 eSql msg hw hmsg
        dsimp only at he
        simp only [hget, bind_ok]
        erw [he]
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, hre, hroot]
        repeat' apply And.intro
        all_goals first | (intro _; exact hnoi) | (rintro (h | h | h | h) <;> cases h)
  · -- unknown tag
    rename_i h0 h1 h2 h3 h4 h5 h6
    have h0' : db_tag ≠ 0#i64 := h0
    have h1' : db_tag ≠ 1#i64 := h1
    have h2' : db_tag ≠ 2#i64 := h2
    have h3' : db_tag ≠ 3#i64 := h3
    have h4' : db_tag ≠ 4#i64 := h4
    have h5' : db_tag ≠ 5#i64 := h5
    have h6' : db_tag ≠ 6#i64 := h6
    have hout : db_tag.val < 0 ∨ 6 < db_tag.val := by
      by_contra h
      push Not at h
      have : db_tag.val = 0 ∨ db_tag.val = 1 ∨ db_tag.val = 2 ∨ db_tag.val = 3 ∨
          db_tag.val = 4 ∨ db_tag.val = 5 ∨ db_tag.val = 6 := by omega
      rcases this with hv | hv | hv | hv | hv | hv | hv
      · exact h0' (Std.IScalar.val_eq_imp _ _ hv)
      · exact h1' (Std.IScalar.val_eq_imp _ _ hv)
      · exact h2' (Std.IScalar.val_eq_imp _ _ hv)
      · exact h3' (Std.IScalar.val_eq_imp _ _ hv)
      · exact h4' (Std.IScalar.val_eq_imp _ _ hv)
      · exact h5' (Std.IScalar.val_eq_imp _ _ hv)
      · exact h6' (Std.IScalar.val_eq_imp _ _ hv)
    have hnd : ∀ {T : Type} (i : core.fmt.Display T) (x : T),
        core.fmt.rt.Argument.new_display i x = ok (id () : core.fmt.rt.Argument) :=
      fun _ _ => rfl
    have han : ∀ {N M : Usize} (x : Array U8 N) (y : Array core.fmt.rt.Argument M),
        core.fmt.Arguments.new x y = ok (id () : core.fmt.Arguments) :=
      fun _ _ => rfl
    obtain ⟨s, hs⟩ := hfmt.2.1 (Or.inr hout) (id () : core.fmt.Arguments)
    obtain ⟨e, he, hre⟩ := hfmt.2.2.1 hout () s
    have hmu := hfmt.2.2.2 hout e
    simp only [hnd, han, bind_ok, hs, core.hint.must_use,
      anyhow.kind.AdhocKind.anyhow_kind.default, he, hmu, WP.spec_ok]
    exact ⟨hre, fun h => absurd h h0',
      fun h => by rcases h with h | h | h | h <;> first | exact absurd h h1' | exact absurd h h2' | exact absurd h h3' | exact absurd h h5',
      fun h => absurd h h4', fun h => absurd h h6'⟩

end keystore2.database.BlobMetaEntry

namespace keystore2.database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry
open Aeneas Aeneas.Std Result

private lemma allM_u8_eq (l1 l2 : List Std.U8) (hlen : l1.length = l2.length) :
    List.allM (fun (p : Std.U8 × Std.U8) => core.cmp.PartialEqU8.eq p.1 p.2) (List.zip l1 l2) =
      ok (decide (l1 = l2)) := by
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons _ _ => simp at hlen
  | cons a l1 ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b l2 =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.allM, core.cmp.impls.PartialEqU8.eq, bind_tc_ok]
      by_cases hab : a = b
      · subst hab; simp [ih l2 hlen]
      · simp [hab]; rfl

private lemma allM_u8_ne (l1 l2 : List Std.U8) (hlen : l1.length = l2.length) :
    List.allM (fun (x : Std.U8 × Std.U8) => do
        let b ← liftFun2 core.cmp.impls.PartialEqU8.ne x.1 x.2; ok (decide (¬ b = true)))
        (List.zip l1 l2) =
      ok (decide (l1 = l2)) := by
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons _ _ => simp at hlen
  | cons a l1 ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b l2 =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.allM]
      by_cases hab : a = b
      · subst hab
        have h1 : (do let b ← liftFun2 core.cmp.impls.PartialEqU8.ne a a; ok (decide (¬ b = true))) =
            ok true := by simp [liftFun2, core.cmp.impls.PartialEqU8.ne]
        rw [h1]
        simp only [bind_tc_ok, List.cons.injEq, true_and]
        exact ih l2 hlen
      · have h1 : (do let b ← liftFun2 core.cmp.impls.PartialEqU8.ne a b; ok (decide (¬ b = true))) =
            ok false := by simp [liftFun2, core.cmp.impls.PartialEqU8.ne, hab]
        rw [h1]
        simp only [bind_tc_ok, List.cons.injEq, hab, false_and, decide_false]
        rfl

private lemma vec_u8_eq_spec (a b : alloc.vec.Vec Std.U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b ⦃ (r : Bool) =>
      r = true ↔ a = b ⦄ := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  by_cases hlen : a.length = b.length
  · simp only [hlen, ↓reduceIte]
    rw [allM_u8_eq a.val b.val hlen]
    simp [alloc.vec.Vec.eq_iff]
  · simp only [hlen, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
    intro h; subst h; exact hlen rfl

private lemma listN_ext {α : Type} {n : Nat} {a b : Data.ListN.ListN α n}
    (h : a.toList = b.toList) : a = b := by
  induction a with
  | nil => cases b; rfl
  | cons x xs ih =>
    cases b with
    | cons y ys =>
      simp only [Data.ListN.ListN.toList, List.cons.injEq] at h
      obtain ⟨rfl, htail⟩ := h
      exact congrArg (Data.ListN.ListN.cons x) (ih htail)

private lemma array_u8_eq_spec {N : Usize} (a b : Array Std.U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b ⦃ (r : Bool) =>
      r = true ↔ a = b ⦄ := by
  unfold core.array.equality.PartialEqArray.eq
  have hlen : a.length = b.length := by simp [a.property, b.property]
  simp only [hlen, ↓reduceIte]
  change List.allM (fun (x : Std.U8 × Std.U8) => do
      let b ← liftFun2 core.cmp.impls.PartialEqU8.ne x.1 x.2; ok (decide (¬ b = true)))
      (List.zip a.val b.val) ⦃ _ ⦄
  rw [allM_u8_ne a.val b.val hlen]
  simp only [WP.spec_ok, decide_eq_true_eq]
  exact ⟨fun h => by
      cases a; cases b; congr; exact listN_ext h,
    fun h => by rw [h]⟩

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialEq<keystore2::database::BlobMetaEntry> for keystore2::database::BlobMetaEntry}::eq`**

exact: `eq` never fails. It returns `true` exactly when the two entries are the same variant
with equal payloads. -/
@[step]
theorem eq_spec (self other : database.BlobMetaEntry) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  unfold eq
  cases self <;> cases other <;> try (simp [read_discriminant]; done)
  · rename_i a b
    simp only [read_discriminant, ↓reduceIte, database.BlobMetaEntry.EncryptedBy.injEq]
    unfold database.EncryptedBy.Insts.CoreCmpPartialEqEncryptedBy.eq
    cases a <;> cases b <;>
      simp [database.EncryptedBy.read_discriminant, core.cmp.impls.PartialEqI64.eq, lift]
  · rename_i a b
    simp only [read_discriminant, ↓reduceIte, database.BlobMetaEntry.Salt.injEq]
    exact vec_u8_eq_spec a b
  · rename_i a b
    simp only [read_discriminant, ↓reduceIte, database.BlobMetaEntry.Iv.injEq]
    exact vec_u8_eq_spec a b
  · rename_i a b
    simp only [read_discriminant, ↓reduceIte, database.BlobMetaEntry.AeadTag.injEq]
    exact vec_u8_eq_spec a b
  · rename_i a b
    simp only [read_discriminant, ↓reduceIte, database.BlobMetaEntry.KmUuid.injEq]
    unfold database.Uuid.Insts.CoreCmpPartialEqUuid.eq
    exact array_u8_eq_spec a b
  · rename_i a b
    simp only [read_discriminant, ↓reduceIte, database.BlobMetaEntry.PublicKey.injEq]
    exact vec_u8_eq_spec a b
  · simp [read_discriminant, core.cmp.impls.PartialEqI32.eq, lift]

end keystore2.database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry

namespace keystore2.database.BlobMetaEntry.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for `keystore2::database::{impl core::cmp::Ord for keystore2::database::BlobMetaEntry}::cmp`**

conditional: `cmp` never fails. It returns the order of the variants, and for equal variants the
order of the payloads (numbers as signed numbers, byte sequences lexicographically). When the two
entries are different variants (the positions of the variants differ) it compares only the
positions, and two `EncryptedBy` (position 0) or two `MaxBootLevel` (position 6) entries are
compared as variants and signed numbers, so no assumption about an external function is needed.
Hypotheses, each only for two entries of the same variant whose payload uses it: `VecU8CmpSpec`
for `Salt`, `Iv`, `AeadTag` and `PublicKey` (positions 1, 2, 3 and 5), and `ArrayU8Cmp16Spec`
for `KmUuid` (position 4, a 16-byte array). -/
@[step]
theorem cmp_spec (self other : database.BlobMetaEntry)
    (h : blobMetaEntryRank self = blobMetaEntryRank other →
      blobMetaEntryRank self ∈ [1, 2, 3, 5] → VecU8CmpSpec)
    (harr : blobMetaEntryRank self = blobMetaEntryRank other → blobMetaEntryRank self = 4 →
      ArrayU8Cmp16Spec) :
    cmp self other ⦃ (result : Ordering) =>
      result = blobMetaEntryCmp self other ⦄ := by
  unfold cmp
  cases self <;> cases other <;>
    try (simp [read_discriminant, core.cmp.impls.OrdIsize.cmp, lift, blobMetaEntryCmp,
      blobMetaEntryRank, compare, compareOfLessAndEq]; done)
  · rename_i a b
    simp [read_discriminant, core.cmp.impls.OrdIsize.cmp, lift, blobMetaEntryCmp,
      compare, compareOfLessAndEq]
    unfold database.EncryptedBy.Insts.CoreCmpOrd.cmp
    cases a <;> cases b <;>
      simp [database.EncryptedBy.read_discriminant, core.cmp.impls.OrdIsize.cmp,
        core.cmp.impls.OrdI64.cmp, lift, encryptedByRank, compare, compareOfLessAndEq]
  · rename_i a b
    obtain ⟨o, ho, rfl⟩ := h rfl (by simp [blobMetaEntryRank]) a b
    simp [read_discriminant, core.cmp.impls.OrdIsize.cmp, lift, ho, blobMetaEntryCmp]
  · rename_i a b
    obtain ⟨o, ho, rfl⟩ := h rfl (by simp [blobMetaEntryRank]) a b
    simp [read_discriminant, core.cmp.impls.OrdIsize.cmp, lift, ho, blobMetaEntryCmp]
  · rename_i a b
    obtain ⟨o, ho, rfl⟩ := h rfl (by simp [blobMetaEntryRank]) a b
    simp [read_discriminant, core.cmp.impls.OrdIsize.cmp, lift, ho, blobMetaEntryCmp]
  · rename_i a b
    obtain ⟨o, ho, rfl⟩ := harr rfl rfl a b
    unfold database.Uuid.Insts.CoreCmpOrd.cmp
    simp [read_discriminant, core.cmp.impls.OrdIsize.cmp, lift, ho, blobMetaEntryCmp]
  · rename_i a b
    obtain ⟨o, ho, rfl⟩ := h rfl (by simp [blobMetaEntryRank]) a b
    simp [read_discriminant, core.cmp.impls.OrdIsize.cmp, lift, ho, blobMetaEntryCmp]

end keystore2.database.BlobMetaEntry.Insts.CoreCmpOrd

namespace keystore2.database.BlobMetaEntry.Insts.CoreCmpPartialOrdBlobMetaEntry
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialOrd<keystore2::database::BlobMetaEntry> for keystore2::database::BlobMetaEntry}::partial_cmp`**

conditional: `partial_cmp` never fails and returns `Some` of the derived order of the two
entries: the variants first, then the payloads. Hypotheses, as for `cmp`, each only for two
entries of the same variant whose payload uses it: `VecU8CmpSpec` (positions 1, 2, 3 and 5) and
`ArrayU8Cmp16Spec` (position 4).
Intent: database.rs:215 (`#[derive(... Ord, PartialOrd)]` on `BlobMetaEntry`: the derived
`partial_cmp` is `Some(cmp)`). -/
@[step]
theorem partial_cmp_spec (self other : database.BlobMetaEntry)
    (h : blobMetaEntryRank self = blobMetaEntryRank other →
      blobMetaEntryRank self ∈ [1, 2, 3, 5] → VecU8CmpSpec)
    (harr : blobMetaEntryRank self = blobMetaEntryRank other → blobMetaEntryRank self = 4 →
      ArrayU8Cmp16Spec) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (blobMetaEntryCmp self other) ⦄ := by
  unfold partial_cmp
  step with CoreCmpOrd.cmp_spec self other h harr
  simp [o_post]

end keystore2.database.BlobMetaEntry.Insts.CoreCmpPartialOrdBlobMetaEntry
