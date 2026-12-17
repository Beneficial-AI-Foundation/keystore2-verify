/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.Database.DateTime
import Keystore2Verify.Proofs.DatabaseUtils.SqlField

/-!
# Spec theorems for `KeyMetaEntry`

`KeyMetaEntry` is one entry of the metadata of a key: a creation date, an attestation
expiration date, a MACed public key, a raw public key or a SEC1 public key. The statements
cover `db_tag`, the construction from an SQL column `new_from_sql`, and the derived `eq`, `cmp`
and `partial_cmp`. The spec theorem of `new_from_sql` leaves out the runs that panic, which its
callers do not reach.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeyMetaEntry
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Database Keystore2Verify.Externals

private lemma sqlField_get_dateTime_spec (data : database.utils.SqlField)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames)
    (walksSql : rusqlite.error.Error → Prop) (rootSql : rusqlite.error.Error → ErrRoot)
    (hrow : ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
      database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql.column_result
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
        database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql))
    (hfs : sqlColumn cell vref data ≠ none → DateTimeFromSqlContract vref fsk)
    (hname : ∀ c, sqlColumn cell vref data = some c →
      ¬ ExternalsMore.Utf8Ok (colName data.2 data.1) → ∃ i, c = .integer i) :
    database.utils.SqlField.get database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql data
      ⦃ (r : core.result.Result database.DateTime rusqlite.error.Error) =>
        match r with
        | .Ok i =>
          database.utils.SqlField.get database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql data =
            ok (.Ok i) ∧ sqlColumn cell vref data = some (.integer i)
        | .Err e =>
          (∀ i, sqlColumn cell vref data ≠ some (.integer i)) ∧
          walksSql e ∧ rootSql e = ErrRoot.other ⦄ := by
  rcases data with ⟨idx, row⟩
  have hcell := hrow row idx
  cases hc : cell row idx with
  | none =>
    obtain ⟨e, he, hw, hr⟩ := hcell.1 hc
    have hget : database.utils.SqlField.get
        database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql (idx, row) = ok (.Err e) := he
    exact Keystore2Verify.SpecStyle.spec_of_ok hget
      ⟨fun i hi => by simp only [sqlColumn, hc, Option.map_none, reduceCtorEq] at hi, hw, hr⟩
  | some v =>
    have hcol : sqlColumn cell vref (idx, row) = some (vref v) := by
      simp only [sqlColumn, hc, Option.map_some]
    have hdt := (hfs (by simp only [hcol, ne_eq, reduceCtorEq, not_false_eq_true])).2 v
    cases hv : vref v with
    | integer i =>
      have hget : database.utils.SqlField.get
          database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql (idx, row) = ok (.Ok i) :=
        (hcell.2 v hc).1 i (hdt.1 i hv)
      exact Keystore2Verify.SpecStyle.spec_of_ok hget ⟨hget, by simp only [hcol, hv]⟩
    | null | real | text _ | blob _ =>
      have hnot : ∀ i, sqlColumn cell vref (idx, row) ≠ some (.integer i) := by
        intro i hi; simp only [hcol, hv, Option.some.injEq, reduceCtorEq] at hi
      have hno : ¬ ∃ i, vref v = .integer i := by
        rintro ⟨i, hi⟩; simp only [hv, reduceCtorEq] at hi
      obtain ⟨fe, hfe, hkind⟩ := hdt.2 hno
      have hutf8 : ExternalsMore.Utf8Ok (colName row idx) := by
        by_contra hbad
        obtain ⟨i, hi⟩ := hname (vref v) hcol hbad
        exact hno ⟨i, hi⟩
      obtain ⟨e, he, hw, hr⟩ := (hcell.2 v hc).2.1 fe hfe hkind hutf8
      have hget : database.utils.SqlField.get
          database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql (idx, row) = ok (.Err e) := he
      exact Keystore2Verify.SpecStyle.spec_of_ok hget ⟨hnot, hw, hr⟩

private lemma sqlField_get_vecU8_spec (data : database.utils.SqlField)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames)
    (walksSql : rusqlite.error.Error → Prop) (rootSql : rusqlite.error.Error → ErrRoot)
    (hrow : ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
      alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql.column_result
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
        alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql))
    (hfs : sqlColumn cell vref data ≠ none → ExternalsMore.VecU8FromSqlSpec vref fsk)
    (hname : ∀ c, sqlColumn cell vref data = some c →
      ¬ ExternalsMore.Utf8Ok (colName data.2 data.1) → ∃ bs, c = .blob bs) :
    database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql data
      ⦃ (r : core.result.Result (alloc.vec.Vec Std.U8) rusqlite.error.Error) =>
        match r with
        | .Ok x =>
          database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql data =
            ok (.Ok x) ∧ ∃ bs, sqlColumn cell vref data = some (.blob bs) ∧ x.val = bs
        | .Err e =>
          (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) ∧
          walksSql e ∧ rootSql e = ErrRoot.other ⦄ := by
  rcases data with ⟨idx, row⟩
  have hcell := hrow row idx
  cases hc : cell row idx with
  | none =>
    obtain ⟨e, he, hw, hr⟩ := hcell.1 hc
    have hget : database.utils.SqlField.get
        alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql (idx, row) = ok (.Err e) := he
    exact Keystore2Verify.SpecStyle.spec_of_ok hget
      ⟨fun bs hbs => by simp only [sqlColumn, hc, Option.map_none, reduceCtorEq] at hbs, hw, hr⟩
  | some v =>
    have hcol : sqlColumn cell vref (idx, row) = some (vref v) := by
      simp only [sqlColumn, hc, Option.map_some]
    have hvec := hfs (by simp only [hcol, ne_eq, reduceCtorEq, not_false_eq_true]) v
    cases hv : vref v with
    | blob bs =>
      obtain ⟨x, hcr, hxval⟩ := hvec.1 bs hv
      have hget : database.utils.SqlField.get
          alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql (idx, row) = ok (.Ok x) :=
        (hcell.2 v hc).1 x hcr
      exact Keystore2Verify.SpecStyle.spec_of_ok hget ⟨hget, bs, by simp only [hcol, hv], hxval⟩
    | null | integer _ | real | text _ =>
      have hnot : ∀ bs, sqlColumn cell vref (idx, row) ≠ some (.blob bs) := by
        intro bs hbs; simp only [hcol, hv, Option.some.injEq, reduceCtorEq] at hbs
      have hno : ¬ ∃ bs, vref v = .blob bs := by
        rintro ⟨bs, hbs⟩; simp only [hv, reduceCtorEq] at hbs
      obtain ⟨fe, hfe, hkind⟩ := hvec.2 hno
      have hutf8 : ExternalsMore.Utf8Ok (colName row idx) := by
        by_contra hbad
        obtain ⟨bs, hbs⟩ := hname (vref v) hcol hbad
        exact hno ⟨bs, hbs⟩
      obtain ⟨e, he, hw, hr⟩ := (hcell.2 v hc).2.1 fe hfe hkind hutf8
      have hget : database.utils.SqlField.get
          alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql (idx, row) = ok (.Err e) := he
      exact Keystore2Verify.SpecStyle.spec_of_ok hget ⟨hnot, hw, hr⟩

@[local step]
private theorem result_branch_ok_spec {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E)
      ⦃ cf => cf = .Continue v ⦄ := by
  simp only [core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok]

@[local step]
private theorem result_branch_err_spec {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E)
      ⦃ cf => cf = .Break (.Err e) ⦄ := by
  simp only [core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok]

@[local step]
private theorem from_residual_same_spec {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) ⦃ (r : core.result.Result T E) => r = .Err e ⦄ := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
    core.convert.FromSame core.convert.FromSame.from
  step*

@[local step]
private theorem adhoc_kind_default_spec {T : Type} (x : T) :
    anyhow.kind.AdhocKind.anyhow_kind.default x ⦃ _ => True ⦄ := by
  unfold anyhow.kind.AdhocKind.anyhow_kind.default
  step*

@[local step]
private theorem adhoc_new_spec {root : anyhow.Error → ErrRoot} (h : AnyhowAdhocNewSpec root)
    (a : anyhow.kind.Adhoc) (s : String) :
    anyhow.kind.Adhoc.new alloc.string.String.Insts.CoreFmtDisplay
      alloc.string.String.Insts.CoreFmtDebug a s ⦃ (e : anyhow.Error) =>
        root e = ErrRoot.other ⦄ := by
  obtain ⟨e, he, hroot⟩ := h a s
  exact Keystore2Verify.SpecStyle.spec_of_ok he hroot

private theorem with_context_ok_spec {T : Type} {inst : rusqlite.types.from_sql.FromSql T}
    {field : MetadataMessage} {data : database.utils.SqlField} {v : T}
    (hok : MetadataContextKeepsOk inst field data)
    (hget : database.utils.SqlField.get inst data = ok (.Ok v)) :
    core.result.Result.Insts.AnyhowContext.with_context
      (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
      alloc.string.String.Insts.CoreFmtDisplay field.inst (.Ok v) ()
      ⦃ (r : core.result.Result T anyhow.Error) => r = .Ok v ⦄ :=
  Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hok v hget)

private theorem with_context_err_spec {T : Type} {walksSql : rusqlite.error.Error → Prop}
    {rootSql : rusqlite.error.Error → ErrRoot} {root : anyhow.Error → ErrRoot}
    {field : MetadataMessage} {e0 : rusqlite.error.Error}
    (hctx : RusqliteWithContextAssumption (T := T) walksSql rootSql root field)
    (hw0 : walksSql e0) (hmsg : field.inst.call_once () () ⦃ _ => True ⦄) :
    core.result.Result.Insts.AnyhowContext.with_context
      (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
      alloc.string.String.Insts.CoreFmtDisplay field.inst (.Err e0) ()
      ⦃ (r : core.result.Result T anyhow.Error) =>
        ∃ e, r = .Err e ∧ root e = rootSql e0 ⦄ := by
  obtain ⟨s, hs, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hmsg
  obtain ⟨e, he, hroot⟩ := hctx.2 e0 s hw0 hs
  exact Keystore2Verify.SpecStyle.spec_of_ok he ⟨e, rfl, hroot⟩

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyMetaEntry}::db_tag`**

exact: `db_tag` never fails. It returns the number of the variant, in the order of the
declaration: `CreationDate` 0, `AttestationExpirationDate` 1, `AttestationMacedPublicKey` 2,
`AttestationRawPubKey` 3, `Sec1PublicKey` 4. The payload is ignored. -/
@[step]
theorem db_tag_spec (self : database.KeyMetaEntry) :
    db_tag self ⦃ (result : Std.I64) =>
      result.val = keyMetaEntryRank self ⦄ := by
  unfold db_tag
  split
  · unfold database.KeyMetaData.CreationDate
    step*
    rfl
  · unfold database.KeyMetaData.AttestationExpirationDate
    step*
    simp only [keyMetaEntryRank]; omega
  · unfold database.KeyMetaData.AttestationMacedPublicKey
    step*
    simp only [keyMetaEntryRank]; omega
  · unfold database.KeyMetaData.AttestationRawPubKey
    step*
    simp only [keyMetaEntryRank]; omega
  · unfold database.KeyMetaData.Sec1PublicKey
    step*
    simp only [keyMetaEntryRank]; omega

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyMetaEntry}::new_from_sql`**

conditional: `new_from_sql` builds the entry whose number is `db_tag` from the column of `data`.
For the numbers 0 (`CreationDate`) and 1 (`AttestationExpirationDate`) an integer column `i`
gives `Ok` of the entry with the date `i`. For the numbers 2 (`AttestationMacedPublicKey`), 3
(`AttestationRawPubKey`) and 4 (`Sec1PublicKey`) a blob column gives `Ok` of the entry with `v`
holding the bytes of the blob. Otherwise it returns an error, and the statement gives the class
`other` of its root cause, not the error itself. In the Rust source that root cause is, for a
number of a variant, the `rusqlite` error of the read (`InvalidColumnIndex` for an index that is
not a column of the row, `InvalidColumnType` for a column of another kind), and, for a number
that is not the number of a variant (below 0 or above 4), the message of `anyhow!`: that branch
does not read the column. The pre-condition `hname` leaves out the runs where `Row::get` panics,
before `with_context`: a column of another kind whose name, seen through `colName`, is not valid
UTF-8. The private decoder is called only on column 1 of `SELECT tag, data` (ASCII column name
`data`, database.rs:168, 182), so the panic of `SqlField::get` on a column name that is not valid
UTF-8 is unreachable on its callers (see the generic `sql_field_get_invalid_type_panics` in
`DatabaseUtils/SqlField.lean`).
Hypotheses, each only on the runs that make the call, grouped in three bundles: `hread`
(`KeyMetaRowReadContract`) holds, for the number of a variant, the component of `RowGetSpec` for
opaque `rusqlite::Row::get` at the type of the read (the errors that `Row::get` builds at this type
have no source, so their cause chain can be walked: `walksSql`) and, when the index is a column of
the row, the contract for the opaque `FromSql::column_result` decoder of that type
(`DateTimeFromSqlContract` for `DateTime::column_result` or `VecU8FromSqlSpec`), from which the
per-column decoding results come;
`hctx` holds, when the read returns `Ok v`, that `with_context` returns `Ok v`
(`MetadataContextKeepsOk`; the closure is not called), and, when the read fails (the conditions of
the `Err` case below), `RusqliteWithContextAssumption` at its call of `with_context` with the same
`walksSql`; `hfmt` holds `CoreFmtArgumentsFromStrNonconstSpec` and `AllocFmtFormatSpec` for the
closure that builds the context message when the read fails (`KeyMetaColumnRejected`), and,
for any other number, `AllocFmtFormatSpec`, `AnyhowAdhocNewSpec` and `AnyhowMustUseSpec`.
message text not specified (idealisation I6).
Intent: doc comment database/utils.rs:109-110 (`new_from_sql` builds the entry of the given tag from
the field); the test `test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) loads
key metadata back unchanged. -/
@[step]
theorem new_from_sql_spec (db_tag : Std.I64) (data : database.utils.SqlField)
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (walksSql : rusqlite.error.Error → Prop)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames)
    (hread : KeyMetaRowReadContract cell vref fsk colName walksSql rootSql db_tag data)
    (hctx : KeyMetaContextContract cell vref walksSql rootSql root db_tag data)
    (hfmt : KeyMetaFormatContract cell vref root db_tag data)
    (hname : ∀ c, sqlColumn cell vref data = some c →
      ¬ ExternalsMore.Utf8Ok (colName data.2 data.1) →
      (db_tag = 0#i64 ∨ db_tag = 1#i64 → ∃ i, c = .integer i) ∧
      (db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 4#i64 → ∃ bs, c = .blob bs)) :
    new_from_sql db_tag data
      ⦃ (result : core.result.Result database.KeyMetaEntry anyhow.Error) =>
      match result with
      | .Ok entry =>
          0 ≤ db_tag.val ∧ db_tag.val ≤ 4 ∧
          (db_tag = 0#i64 → ∃ i, sqlColumn cell vref data = some (.integer i) ∧
            entry = .CreationDate i) ∧
          (db_tag = 1#i64 → ∃ i, sqlColumn cell vref data = some (.integer i) ∧
            entry = .AttestationExpirationDate i) ∧
          (db_tag = 2#i64 → ∃ bs v, sqlColumn cell vref data = some (.blob bs) ∧
            entry = .AttestationMacedPublicKey v ∧ v.val = bs) ∧
          (db_tag = 3#i64 → ∃ bs v, sqlColumn cell vref data = some (.blob bs) ∧
            entry = .AttestationRawPubKey v ∧ v.val = bs) ∧
          (db_tag = 4#i64 → ∃ bs v, sqlColumn cell vref data = some (.blob bs) ∧
            entry = .Sec1PublicKey v ∧ v.val = bs)
      | .Err e =>
          root e = ErrRoot.other ∧
          (db_tag = 0#i64 ∨ db_tag = 1#i64 →
            ∀ i, sqlColumn cell vref data ≠ some (.integer i)) ∧
          (db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 4#i64 →
            ∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) ⦄ := by
  unfold new_from_sql
  split
  · step with sqlField_get_dateTime_spec data cell vref fsk colName walksSql rootSql
        (hread.1 (Or.inl rfl)) (fun hne => hread.2.2.1 (Or.inl rfl) hne)
        (fun c hc hu => (hname c hc hu).1 (Or.inl rfl)) as ⟨r, hr⟩
    cases r with
    | Ok i =>
      have hw := with_context_ok_spec (hctx.1 rfl) hr.1
      dsimp only [MetadataMessage.inst] at hw
      step with hw as ⟨r1, hr1⟩
      subst hr1
      step as ⟨cf, hcf⟩
      subst hcf
      step*
      exact ⟨by decide, by decide, fun _ => ⟨i, hr.2, rfl⟩,
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    | Err e0 =>
      have hrej : KeyMetaColumnRejected cell vref 0#i64 data := Or.inl ⟨Or.inl rfl, hr.1⟩
      have hmsg : MetadataMessage.creationDate.inst.call_once () () ⦃ _ => True ⦄ := by
        have := hfmt.1 hrej; have := hfmt.2.1 (Or.inl hrej)
        dsimp only [MetadataMessage.inst]
        unfold new_from_sql.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once
        step*
      have hw := with_context_err_spec (hctx.2.2.2.2.2.1 rfl hr.1) hr.2.1 hmsg
      dsimp only [MetadataMessage.inst] at hw
      step with hw as ⟨r1, e, hr1, he⟩
      subst hr1
      step as ⟨cf, hcf⟩
      subst hcf
      step*
      subst result_post
      exact ⟨he.trans hr.2.2, fun _ => hr.1, by rintro (h | h | h) <;> cases h⟩
  · step with sqlField_get_dateTime_spec data cell vref fsk colName walksSql rootSql
        (hread.1 (Or.inr rfl)) (fun hne => hread.2.2.1 (Or.inr rfl) hne)
        (fun c hc hu => (hname c hc hu).1 (Or.inr rfl)) as ⟨r, hr⟩
    cases r with
    | Ok i =>
      have hw := with_context_ok_spec (hctx.2.1 rfl) hr.1
      dsimp only [MetadataMessage.inst] at hw
      step with hw as ⟨r1, hr1⟩
      subst hr1
      step as ⟨cf, hcf⟩
      subst hcf
      step*
      exact ⟨by decide, by decide, fun h => absurd h (by decide),
        fun _ => ⟨i, hr.2, rfl⟩, fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    | Err e0 =>
      have hrej : KeyMetaColumnRejected cell vref 1#i64 data := Or.inl ⟨Or.inr rfl, hr.1⟩
      have hmsg : MetadataMessage.attestationExpirationDate.inst.call_once () ()
          ⦃ _ => True ⦄ := by
        have := hfmt.1 hrej; have := hfmt.2.1 (Or.inl hrej)
        dsimp only [MetadataMessage.inst]
        unfold new_from_sql.closure_1.Insts.CoreOpsFunctionFnOnceTupleString.call_once
        step*
      have hw := with_context_err_spec (hctx.2.2.2.2.2.2.1 rfl hr.1) hr.2.1 hmsg
      dsimp only [MetadataMessage.inst] at hw
      step with hw as ⟨r1, e, hr1, he⟩
      subst hr1
      step as ⟨cf, hcf⟩
      subst hcf
      step*
      subst result_post
      exact ⟨he.trans hr.2.2, fun _ => hr.1, by rintro (h | h | h) <;> cases h⟩
  · step with sqlField_get_vecU8_spec data cell vref fsk colName walksSql rootSql
        (hread.2.1 (Or.inl rfl)) (fun hne => hread.2.2.2 (Or.inl rfl) hne)
        (fun c hc hu => (hname c hc hu).2 (Or.inl rfl)) as ⟨r, hr⟩
    cases r with
    | Ok x =>
      have hw := with_context_ok_spec (hctx.2.2.1 rfl) hr.1
      dsimp only [MetadataMessage.inst] at hw
      step with hw as ⟨r1, hr1⟩
      subst hr1
      step as ⟨cf, hcf⟩
      subst hcf
      step*
      exact ⟨by decide, by decide, fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun _ => ⟨x.val, x, hr.2, rfl, rfl⟩,
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    | Err e0 =>
      have hrej : KeyMetaColumnRejected cell vref 2#i64 data := Or.inr ⟨Or.inl rfl, hr.1⟩
      have hmsg : MetadataMessage.attestationMacedPublicKey.inst.call_once () ()
          ⦃ _ => True ⦄ := by
        have := hfmt.1 hrej; have := hfmt.2.1 (Or.inl hrej)
        dsimp only [MetadataMessage.inst]
        unfold new_from_sql.closure_2.Insts.CoreOpsFunctionFnOnceTupleString.call_once
        step*
      have hw := with_context_err_spec (hctx.2.2.2.2.2.2.2.1 rfl hr.1) hr.2.1 hmsg
      dsimp only [MetadataMessage.inst] at hw
      step with hw as ⟨r1, e, hr1, he⟩
      subst hr1
      step as ⟨cf, hcf⟩
      subst hcf
      step*
      subst result_post
      exact ⟨he.trans hr.2.2, fun h => absurd h (by decide), fun _ => hr.1⟩
  · step with sqlField_get_vecU8_spec data cell vref fsk colName walksSql rootSql
        (hread.2.1 (Or.inr (Or.inl rfl))) (fun hne => hread.2.2.2 (Or.inr (Or.inl rfl)) hne)
        (fun c hc hu => (hname c hc hu).2 (Or.inr (Or.inl rfl))) as ⟨r, hr⟩
    cases r with
    | Ok x =>
      have hw := with_context_ok_spec (hctx.2.2.2.1 rfl) hr.1
      dsimp only [MetadataMessage.inst] at hw
      step with hw as ⟨r1, hr1⟩
      subst hr1
      step as ⟨cf, hcf⟩
      subst hcf
      step*
      exact ⟨by decide, by decide, fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => ⟨x.val, x, hr.2, rfl, rfl⟩, fun h => absurd h (by decide)⟩
    | Err e0 =>
      have hrej : KeyMetaColumnRejected cell vref 3#i64 data :=
        Or.inr ⟨Or.inr (Or.inl rfl), hr.1⟩
      have hmsg : MetadataMessage.attestationRawPubKey.inst.call_once () () ⦃ _ => True ⦄ := by
        have := hfmt.1 hrej; have := hfmt.2.1 (Or.inl hrej)
        dsimp only [MetadataMessage.inst]
        unfold new_from_sql.closure_3.Insts.CoreOpsFunctionFnOnceTupleString.call_once
        step*
      have hw := with_context_err_spec (hctx.2.2.2.2.2.2.2.2.1 rfl hr.1) hr.2.1 hmsg
      dsimp only [MetadataMessage.inst] at hw
      step with hw as ⟨r1, e, hr1, he⟩
      subst hr1
      step as ⟨cf, hcf⟩
      subst hcf
      step*
      subst result_post
      exact ⟨he.trans hr.2.2, fun h => absurd h (by decide), fun _ => hr.1⟩
  · step with sqlField_get_vecU8_spec data cell vref fsk colName walksSql rootSql
        (hread.2.1 (Or.inr (Or.inr rfl))) (fun hne => hread.2.2.2 (Or.inr (Or.inr rfl)) hne)
        (fun c hc hu => (hname c hc hu).2 (Or.inr (Or.inr rfl))) as ⟨r, hr⟩
    cases r with
    | Ok x =>
      have hw := with_context_ok_spec (hctx.2.2.2.2.1 rfl) hr.1
      dsimp only [MetadataMessage.inst] at hw
      step with hw as ⟨r1, hr1⟩
      subst hr1
      step as ⟨cf, hcf⟩
      subst hcf
      step*
      exact ⟨by decide, by decide, fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun _ => ⟨x.val, x, hr.2, rfl, rfl⟩⟩
    | Err e0 =>
      have hrej : KeyMetaColumnRejected cell vref 4#i64 data :=
        Or.inr ⟨Or.inr (Or.inr rfl), hr.1⟩
      have hmsg : MetadataMessage.sec1PublicKey.inst.call_once () () ⦃ _ => True ⦄ := by
        have := hfmt.1 hrej; have := hfmt.2.1 (Or.inl hrej)
        dsimp only [MetadataMessage.inst]
        unfold new_from_sql.closure_4.Insts.CoreOpsFunctionFnOnceTupleString.call_once
        step*
      have hw := with_context_err_spec (hctx.2.2.2.2.2.2.2.2.2 rfl hr.1) hr.2.1 hmsg
      dsimp only [MetadataMessage.inst] at hw
      step with hw as ⟨r1, e, hr1, he⟩
      subst hr1
      step as ⟨cf, hcf⟩
      subst hcf
      step*
      subst result_post
      exact ⟨he.trans hr.2.2, fun h => absurd h (by decide), fun _ => hr.1⟩
  · next h0 h1 h2 h3 h4 =>
    have hout : db_tag.val < 0 ∨ 4 < db_tag.val := by
      have hne0 : db_tag.val ≠ 0 := fun h => h0 (by apply IScalar.val_eq_imp; exact h)
      have hne1 : db_tag.val ≠ 1 := fun h => h1 (by apply IScalar.val_eq_imp; exact h)
      have hne2 : db_tag.val ≠ 2 := fun h => h2 (by apply IScalar.val_eq_imp; exact h)
      have hne3 : db_tag.val ≠ 3 := fun h => h3 (by apply IScalar.val_eq_imp; exact h)
      have hne4 : db_tag.val ≠ 4 := fun h => h4 (by apply IScalar.val_eq_imp; exact h)
      omega
    have := hfmt.2.1 (Or.inr hout)
    have := hfmt.2.2.1 hout
    have := hfmt.2.2.2 hout
    step*
    subst e_post
    refine ⟨‹_›, ?_, ?_⟩
    · rintro (rfl | rfl) <;> [exact absurd rfl h0; exact absurd rfl h1]
    · rintro (rfl | rfl | rfl) <;>
        [exact absurd rfl h2; exact absurd rfl h3; exact absurd rfl h4]

end keystore2.database.KeyMetaEntry

namespace keystore2.database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry
open Aeneas Aeneas.Std Result

private lemma list_allM_u8_eq : ∀ (l1 l2 : List Std.U8), l1.length = l2.length →
    List.allM (fun (x : Std.U8 × Std.U8) => core.cmp.PartialEqU8.eq x.1 x.2) (List.zip l1 l2) =
      ok (decide (l1 = l2))
  | [], [], _ => by simp [pure]
  | a :: xs, b :: ys, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.zip_cons_cons, List.allM]
    by_cases hab : a = b
    · subst hab
      simp [list_allM_u8_eq xs ys hlen]
    · simp [hab, pure]
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

private lemma vecU8_eq_decide (a b : alloc.vec.Vec Std.U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  by_cases hlen : a.length = b.length
  · simp only [hlen, ↓reduceIte]
    have hval : a.val.length = b.val.length := by simpa [alloc.vec.Vec.length] using hlen
    rw [list_allM_u8_eq a.val b.val hval]
    congr 1
    simp [alloc.vec.Vec.eq_iff]
  · simp only [hlen, ↓reduceIte]
    have hne : a ≠ b := fun h => hlen (by rw [h])
    simp [hne]

@[local step]
private theorem vecU8_eq_spec (a b : alloc.vec.Vec Std.U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b
      ⦃ (r : Bool) => r = true ↔ a = b ⦄ := by
  rw [vecU8_eq_decide a b, WP.spec_ok, decide_eq_true_eq]

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialEq<keystore2::database::KeyMetaEntry> for
keystore2::database::KeyMetaEntry}::eq`**

exact: `eq` never fails. It returns `true` exactly when the two entries are the same variant
with equal payloads. -/
@[step]
theorem eq_spec (self other : database.KeyMetaEntry) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  unfold eq
  cases self <;> cases other <;>
    (simp only [database.KeyMetaEntry.read_discriminant]; step*
     try simp only [result_post, database.KeyMetaEntry.CreationDate.injEq,
       database.KeyMetaEntry.AttestationExpirationDate.injEq])

end keystore2.database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry

namespace keystore2.database.KeyMetaEntry.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

@[local step]
private theorem vecU8_cmp_spec (h : VecU8CmpSpec) (a b : alloc.vec.Vec Std.U8) :
    alloc.vec.Vec.Insts.CoreCmpOrd.cmp alloc.alloc.Global core.cmp.OrdU8 a b
      ⦃ (o : Ordering) => o = lexCmp a.val b.val ⦄ := by
  obtain ⟨o, ho, hval⟩ := h a b
  exact Keystore2Verify.SpecStyle.spec_of_ok ho hval

@[local step]
private theorem lift_ord_isize_cmp_spec (a b : Std.Isize) :
    lift (core.cmp.impls.OrdIsize.cmp a b)
      ⦃ (o : Ordering) => o = compare a.val b.val ⦄ := by
  simp only [lift, core.cmp.impls.OrdIsize.cmp, compare, compareOfLessAndEq, WP.spec_ok]

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::Ord for keystore2::database::KeyMetaEntry}::cmp`**

conditional: `cmp` never fails. It returns the order of the variants, and for equal variants the
order of the payloads (numbers as signed numbers, byte sequences lexicographically). When the two
entries are different variants (the positions of the variants differ) it compares only the
positions, and two dates (positions 0 and 1) are compared as signed numbers, so no assumption about
an external function is needed. Hypothesis, only for two entries of the same variant that holds a
byte vector (`AttestationMacedPublicKey`, `AttestationRawPubKey` or `Sec1PublicKey`, positions 2
to 4): `VecU8CmpSpec`. -/
@[step]
theorem cmp_spec (self other : database.KeyMetaEntry)
    (h : keyMetaEntryRank self = keyMetaEntryRank other → 2 ≤ keyMetaEntryRank self →
      VecU8CmpSpec) :
    cmp self other ⦃ (result : Ordering) =>
      result = keyMetaEntryCmp self other ⦄ := by
  unfold cmp
  cases self <;> cases other <;> (
    simp only [database.KeyMetaEntry.read_discriminant]
    step as ⟨o, ho⟩
    subst ho
    simp only [compare, compareOfLessAndEq, keyMetaEntryCmp, keyMetaEntryRank]
    try (have := h rfl (by simp only [keyMetaEntryRank]; decide))
    step*
    try simp only [result_post, compare, compareOfLessAndEq])

end keystore2.database.KeyMetaEntry.Insts.CoreCmpOrd

namespace keystore2.database.KeyMetaEntry.Insts.CoreCmpPartialOrdKeyMetaEntry
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialOrd<keystore2::database::KeyMetaEntry> for
keystore2::database::KeyMetaEntry}::partial_cmp`**

conditional: `partial_cmp` never fails and returns `Some` of the derived order of the two
entries: the variants first, then the payloads (signed dates, bytes in lexicographic order).
Hypothesis, only for two entries of the same variant that holds a byte vector (positions 2 to 4),
as for `cmp`: `VecU8CmpSpec`.
Intent: database.rs:144 (`#[derive(... Ord, PartialOrd)]` on `KeyMetaEntry`: the derived
`partial_cmp` is `Some(cmp)`). -/
@[step]
theorem partial_cmp_spec (self other : database.KeyMetaEntry)
    (h : keyMetaEntryRank self = keyMetaEntryRank other → 2 ≤ keyMetaEntryRank self →
      VecU8CmpSpec) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (keyMetaEntryCmp self other) ⦄ := by
  unfold partial_cmp
  step with CoreCmpOrd.cmp_spec self other h
  simp_all

end keystore2.database.KeyMetaEntry.Insts.CoreCmpPartialOrdKeyMetaEntry
