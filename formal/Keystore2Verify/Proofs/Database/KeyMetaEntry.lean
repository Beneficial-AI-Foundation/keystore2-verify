import Keystore2Verify.Specs.Defs.Database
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

private lemma i64_add_eq (a b c : Std.I64) (h : a.val + b.val = c.val) : a + b = ok c := by
  have hs : (a + b) ⦃ r => r = c ⦄ := by
    step
    apply IScalar.val_eq_imp
    omega
  cases h_eq : a + b with
  | ret r =>
    rw [h_eq, WP.spec_ok] at hs
    rw [hs]
  | vis _ _ => simp [h_eq] at hs
  | div => simp [h_eq] at hs

private lemma sqlField_get_dateTime (data : database.utils.SqlField)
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
    (∃ i, sqlColumn cell vref data = some (.integer i) ∧
      database.utils.SqlField.get database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok i)) ∨
    ((∀ i, sqlColumn cell vref data ≠ some (.integer i)) ∧
      ∃ e, database.utils.SqlField.get database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Err e) ∧ walksSql e ∧ rootSql e = ErrRoot.other) := by
  rcases data with ⟨idx, row⟩
  have hcell := hrow row idx
  cases hc : cell row idx with
  | none =>
    right
    refine ⟨?_, ?_⟩
    · intro i hi
      simp [sqlColumn, hc] at hi
    · obtain ⟨e, he, hw, hr⟩ := hcell.1 hc
      exact ⟨e, by simp [database.utils.SqlField.get, he], hw, hr⟩
  | some v =>
    have hcol : sqlColumn cell vref (idx, row) = some (vref v) := by
      simp [sqlColumn, hc]
    have hdt := (hfs (by simp [hcol])).2 v
    cases hv : vref v with
    | integer i =>
      left
      refine ⟨i, by simp [hcol, hv], ?_⟩
      have hcr := hdt.1 i hv
      have hget := (hcell.2 v hc).1 i hcr
      simp [database.utils.SqlField.get, hget]
    | null | real | text _ | blob _ =>
      right
      have hnot : ∀ i, sqlColumn cell vref (idx, row) ≠ some (.integer i) := by
        intro i hi
        simp [hcol, hv] at hi
      refine ⟨hnot, ?_⟩
      have hno : ¬ ∃ i, vref v = .integer i := by
        rintro ⟨i, hi⟩; simp [hv] at hi
      obtain ⟨fe, hfe, hkind⟩ := hdt.2 hno
      have hutf8 : ExternalsMore.Utf8Ok (colName row idx) := by
        by_contra hbad
        obtain ⟨i, hi⟩ := hname (vref v) hcol hbad
        exact hno ⟨i, hi⟩
      obtain ⟨e, he, hw, hr⟩ := (hcell.2 v hc).2.1 fe hfe hkind hutf8
      exact ⟨e, by simp [database.utils.SqlField.get, he], hw, hr⟩

private lemma sqlField_get_vecU8 (data : database.utils.SqlField)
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
    (∃ bs x, sqlColumn cell vref data = some (.blob bs) ∧ x.val = bs ∧
      database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok x)) ∨
    ((∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) ∧
      ∃ e, database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Err e) ∧ walksSql e ∧ rootSql e = ErrRoot.other) := by
  rcases data with ⟨idx, row⟩
  have hcell := hrow row idx
  cases hc : cell row idx with
  | none =>
    right
    refine ⟨?_, ?_⟩
    · intro bs hbs
      simp [sqlColumn, hc] at hbs
    · obtain ⟨e, he, hw, hr⟩ := hcell.1 hc
      exact ⟨e, by simp [database.utils.SqlField.get, he], hw, hr⟩
  | some v =>
    have hcol : sqlColumn cell vref (idx, row) = some (vref v) := by
      simp [sqlColumn, hc]
    have hvec := hfs (by simp [hcol]) v
    cases hv : vref v with
    | blob bs =>
      left
      obtain ⟨x, hcr, hxval⟩ := hvec.1 bs hv
      have hget := (hcell.2 v hc).1 x hcr
      exact ⟨bs, x, by simp [hcol, hv], hxval, by simp [database.utils.SqlField.get, hget]⟩
    | null | integer _ | real | text _ =>
      right
      have hnot : ∀ bs, sqlColumn cell vref (idx, row) ≠ some (.blob bs) := by
        intro bs hbs
        simp [hcol, hv] at hbs
      refine ⟨hnot, ?_⟩
      have hno : ¬ ∃ bs, vref v = .blob bs := by
        rintro ⟨bs, hbs⟩; simp [hv] at hbs
      obtain ⟨fe, hfe, hkind⟩ := hvec.2 hno
      have hutf8 : ExternalsMore.Utf8Ok (colName row idx) := by
        by_contra hbad
        obtain ⟨bs, hbs⟩ := hname (vref v) hcol hbad
        exact hno ⟨bs, hbs⟩
      obtain ⟨e, he, hw, hr⟩ := (hcell.2 v hc).2.1 fe hfe hkind hutf8
      exact ⟨e, by simp [database.utils.SqlField.get, he], hw, hr⟩

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyMetaEntry}::db_tag`**

exact: `db_tag` never fails. It returns the number of the variant, in the order of the
declaration: `CreationDate` 0, `AttestationExpirationDate` 1, `AttestationMacedPublicKey` 2,
`AttestationRawPubKey` 3, `Sec1PublicKey` 4. The payload is ignored. -/
@[step]
theorem db_tag_spec (self : database.KeyMetaEntry) :
    db_tag self ⦃ (result : Std.I64) =>
      result.val = keyMetaEntryRank self ⦄ := by
  have h1 : database.KeyMetaData.AttestationExpirationDate = ok 1#i64 := by
    unfold database.KeyMetaData.AttestationExpirationDate
    exact i64_add_eq 0#i64 1#i64 1#i64 (by decide)
  have h2 : database.KeyMetaData.AttestationMacedPublicKey = ok 2#i64 := by
    unfold database.KeyMetaData.AttestationMacedPublicKey
    rw [i64_add_eq 0#i64 1#i64 1#i64 (by decide), bind_ok]
    exact i64_add_eq 1#i64 1#i64 2#i64 (by decide)
  have h3 : database.KeyMetaData.AttestationRawPubKey = ok 3#i64 := by
    unfold database.KeyMetaData.AttestationRawPubKey
    rw [i64_add_eq 0#i64 1#i64 1#i64 (by decide), bind_ok,
        i64_add_eq 1#i64 1#i64 2#i64 (by decide), bind_ok]
    exact i64_add_eq 2#i64 1#i64 3#i64 (by decide)
  have h4 : database.KeyMetaData.Sec1PublicKey = ok 4#i64 := by
    unfold database.KeyMetaData.Sec1PublicKey
    rw [i64_add_eq 0#i64 1#i64 1#i64 (by decide), bind_ok,
        i64_add_eq 1#i64 1#i64 2#i64 (by decide), bind_ok,
        i64_add_eq 2#i64 1#i64 3#i64 (by decide), bind_ok]
    exact i64_add_eq 3#i64 1#i64 4#i64 (by decide)
  cases self <;>
    simp [db_tag, database.KeyMetaData.CreationDate, h1, h2, h3, h4, keyMetaEntryRank]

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
  · rcases sqlField_get_dateTime data cell vref fsk colName walksSql rootSql
        (hread.1 (Or.inl rfl)) (fun hne => hread.2.2.1 (Or.inl rfl) hne)
        (fun c hc hu => (hname c hc hu).1 (Or.inl rfl)) with
      ⟨i, hcol, hget⟩ | ⟨hnot, e0, hget, hw0, hr0⟩
    · have hok := hctx.1 rfl i hget
      dsimp [MetadataMessage.inst] at hok
      simp [hget, hok, core.result.Result.Insts.CoreOpsTry.branch, hcol]
      decide
    · have hrej : KeyMetaColumnRejected cell vref 0#i64 data := Or.inl ⟨Or.inl rfl, hnot⟩
      obtain ⟨a, ha⟩ := hfmt.1 hrej
        (toStr "In KeyMetaEntry::new_from_sql: Unable to get CreationDate.")
      obtain ⟨s, hs⟩ := hfmt.2.1 (Or.inl hrej) a
      have hmsg : MetadataMessage.creationDate.inst.call_once () () = ok s := by
        simp [MetadataMessage.inst,
          new_from_sql.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once,
          ha, hs, core.hint.must_use]
      obtain ⟨e, he, hroot⟩ := (hctx.2.2.2.2.2.1 rfl hnot).2 e0 s hw0 hmsg
      dsimp [MetadataMessage.inst] at he
      simp [hget, he, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, hroot, hr0]
      exact ⟨fun _ => hnot, by intro h; rcases h with h | h | h <;> cases h⟩
  · rcases sqlField_get_dateTime data cell vref fsk colName walksSql rootSql
        (hread.1 (Or.inr rfl)) (fun hne => hread.2.2.1 (Or.inr rfl) hne)
        (fun c hc hu => (hname c hc hu).1 (Or.inr rfl)) with
      ⟨i, hcol, hget⟩ | ⟨hnot, e0, hget, hw0, hr0⟩
    · have hok := hctx.2.1 rfl i hget
      dsimp [MetadataMessage.inst] at hok
      simp [hget, hok, core.result.Result.Insts.CoreOpsTry.branch, hcol]
      decide
    · have hrej : KeyMetaColumnRejected cell vref 1#i64 data := Or.inl ⟨Or.inr rfl, hnot⟩
      obtain ⟨a, ha⟩ := hfmt.1 hrej
        (toStr "In KeyMetaEntry::new_from_sql: Unable to get AttestationExpirationDate.")
      obtain ⟨s, hs⟩ := hfmt.2.1 (Or.inl hrej) a
      have hmsg : MetadataMessage.attestationExpirationDate.inst.call_once () () = ok s := by
        simp [MetadataMessage.inst,
          new_from_sql.closure_1.Insts.CoreOpsFunctionFnOnceTupleString.call_once,
          ha, hs, core.hint.must_use]
      obtain ⟨e, he, hroot⟩ := (hctx.2.2.2.2.2.2.1 rfl hnot).2 e0 s hw0 hmsg
      dsimp [MetadataMessage.inst] at he
      simp [hget, he, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, hroot, hr0]
      exact ⟨fun _ => hnot, by intro h; rcases h with h | h | h <;> cases h⟩
  · rcases sqlField_get_vecU8 data cell vref fsk colName walksSql rootSql
        (hread.2.1 (Or.inl rfl)) (fun hne => hread.2.2.2 (Or.inl rfl) hne)
        (fun c hc hu => (hname c hc hu).2 (Or.inl rfl)) with
      ⟨bs, x, hcol, hxval, hget⟩ | ⟨hnot, e0, hget, hw0, hr0⟩
    · have hok := hctx.2.2.1 rfl x hget
      dsimp [MetadataMessage.inst] at hok
      simp [hget, hok, core.result.Result.Insts.CoreOpsTry.branch, hcol, hxval]
      decide
    · have hrej : KeyMetaColumnRejected cell vref 2#i64 data := Or.inr ⟨Or.inl rfl, hnot⟩
      obtain ⟨a, ha⟩ := hfmt.1 hrej
        (toStr "In KeyMetaEntry::new_from_sql: Unable to get AttestationMacedPublicKey.")
      obtain ⟨s, hs⟩ := hfmt.2.1 (Or.inl hrej) a
      have hmsg : MetadataMessage.attestationMacedPublicKey.inst.call_once () () = ok s := by
        simp [MetadataMessage.inst,
          new_from_sql.closure_2.Insts.CoreOpsFunctionFnOnceTupleString.call_once,
          ha, hs, core.hint.must_use]
      obtain ⟨e, he, hroot⟩ := (hctx.2.2.2.2.2.2.2.1 rfl hnot).2 e0 s hw0 hmsg
      dsimp [MetadataMessage.inst] at he
      simp [hget, he, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, hroot, hr0]
      exact ⟨(by intro h; rcases h with h | h <;> cases h), fun _ => hnot⟩
  · rcases sqlField_get_vecU8 data cell vref fsk colName walksSql rootSql
        (hread.2.1 (Or.inr (Or.inl rfl))) (fun hne => hread.2.2.2 (Or.inr (Or.inl rfl)) hne)
        (fun c hc hu => (hname c hc hu).2 (Or.inr (Or.inl rfl))) with
      ⟨bs, x, hcol, hxval, hget⟩ | ⟨hnot, e0, hget, hw0, hr0⟩
    · have hok := hctx.2.2.2.1 rfl x hget
      dsimp [MetadataMessage.inst] at hok
      simp [hget, hok, core.result.Result.Insts.CoreOpsTry.branch, hcol, hxval]
      decide
    · have hrej : KeyMetaColumnRejected cell vref 3#i64 data := Or.inr ⟨Or.inr (Or.inl rfl), hnot⟩
      obtain ⟨a, ha⟩ := hfmt.1 hrej
        (toStr "In KeyMetaEntry::new_from_sql: Unable to get AttestationRawPubKey.")
      obtain ⟨s, hs⟩ := hfmt.2.1 (Or.inl hrej) a
      have hmsg : MetadataMessage.attestationRawPubKey.inst.call_once () () = ok s := by
        simp [MetadataMessage.inst,
          new_from_sql.closure_3.Insts.CoreOpsFunctionFnOnceTupleString.call_once,
          ha, hs, core.hint.must_use]
      obtain ⟨e, he, hroot⟩ := (hctx.2.2.2.2.2.2.2.2.1 rfl hnot).2 e0 s hw0 hmsg
      dsimp [MetadataMessage.inst] at he
      simp [hget, he, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, hroot, hr0]
      exact ⟨(by intro h; rcases h with h | h <;> cases h), fun _ => hnot⟩
  · rcases sqlField_get_vecU8 data cell vref fsk colName walksSql rootSql
        (hread.2.1 (Or.inr (Or.inr rfl))) (fun hne => hread.2.2.2 (Or.inr (Or.inr rfl)) hne)
        (fun c hc hu => (hname c hc hu).2 (Or.inr (Or.inr rfl))) with
      ⟨bs, x, hcol, hxval, hget⟩ | ⟨hnot, e0, hget, hw0, hr0⟩
    · have hok := hctx.2.2.2.2.1 rfl x hget
      dsimp [MetadataMessage.inst] at hok
      simp [hget, hok, core.result.Result.Insts.CoreOpsTry.branch, hcol, hxval]
      decide
    · have hrej : KeyMetaColumnRejected cell vref 4#i64 data := Or.inr ⟨Or.inr (Or.inr rfl), hnot⟩
      obtain ⟨a, ha⟩ := hfmt.1 hrej
        (toStr "In KeyMetaEntry::new_from_sql: Unable to get Sec1PublicKey.")
      obtain ⟨s, hs⟩ := hfmt.2.1 (Or.inl hrej) a
      have hmsg : MetadataMessage.sec1PublicKey.inst.call_once () () = ok s := by
        simp [MetadataMessage.inst,
          new_from_sql.closure_4.Insts.CoreOpsFunctionFnOnceTupleString.call_once,
          ha, hs, core.hint.must_use]
      obtain ⟨e, he, hroot⟩ := (hctx.2.2.2.2.2.2.2.2.2 rfl hnot).2 e0 s hw0 hmsg
      dsimp [MetadataMessage.inst] at he
      simp [hget, he, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, hroot, hr0]
      exact ⟨(by intro h; rcases h with h | h <;> cases h), fun _ => hnot⟩
  · next h0 h1 h2 h3 h4 =>
    have hout : db_tag.val < 0 ∨ 4 < db_tag.val := by
      have hne0 : db_tag.val ≠ 0 := fun h => h0 (by apply IScalar.val_eq_imp; exact h)
      have hne1 : db_tag.val ≠ 1 := fun h => h1 (by apply IScalar.val_eq_imp; exact h)
      have hne2 : db_tag.val ≠ 2 := fun h => h2 (by apply IScalar.val_eq_imp; exact h)
      have hne3 : db_tag.val ≠ 3 := fun h => h3 (by apply IScalar.val_eq_imp; exact h)
      have hne4 : db_tag.val ≠ 4 := fun h => h4 (by apply IScalar.val_eq_imp; exact h)
      omega
    obtain ⟨s, hs⟩ := hfmt.2.1 (Or.inr hout) ()
    obtain ⟨e, he, hroot⟩ := hfmt.2.2.1 hout () s
    have hmu := hfmt.2.2.2 hout e
    simp [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, core.hint.must_use,
      anyhow.kind.AdhocKind.anyhow_kind.default]
    erw [bind_ok, bind_ok]
    simp [hs, he, hmu, hroot]
    refine ⟨?_, ?_⟩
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

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialEq<keystore2::database::KeyMetaEntry> for keystore2::database::KeyMetaEntry}::eq`**

exact: `eq` never fails. It returns `true` exactly when the two entries are the same variant
with equal payloads. -/
@[step]
theorem eq_spec (self other : database.KeyMetaEntry) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  cases self <;> cases other <;>
    simp [eq, database.KeyMetaEntry.read_discriminant,
      database.DateTime.Insts.CoreCmpPartialEqDateTime.eq, vecU8_eq_decide]

end keystore2.database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry

namespace keystore2.database.KeyMetaEntry.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for `keystore2::database::{impl core::cmp::Ord for keystore2::database::KeyMetaEntry}::cmp`**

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
  cases self with
  | CreationDate x =>
    cases other <;>
      simp [cmp, database.KeyMetaEntry.read_discriminant, lift,
        core.cmp.impls.OrdIsize.cmp, keyMetaEntryCmp, keyMetaEntryRank,
        database.DateTime.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdI64.cmp,
        compare, compareOfLessAndEq]
  | AttestationExpirationDate x =>
    cases other <;>
      simp [cmp, database.KeyMetaEntry.read_discriminant, lift,
        core.cmp.impls.OrdIsize.cmp, keyMetaEntryCmp, keyMetaEntryRank,
        database.DateTime.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdI64.cmp,
        compare, compareOfLessAndEq]
  | AttestationMacedPublicKey x =>
    cases other with
    | AttestationMacedPublicKey y =>
      obtain ⟨o, ho, rfl⟩ := h rfl (by simp [keyMetaEntryRank]) x y
      simp [cmp, database.KeyMetaEntry.read_discriminant, lift,
        core.cmp.impls.OrdIsize.cmp, keyMetaEntryCmp, ho]
    | _ =>
      simp [cmp, database.KeyMetaEntry.read_discriminant, lift,
        core.cmp.impls.OrdIsize.cmp, keyMetaEntryCmp, keyMetaEntryRank,
        compare, compareOfLessAndEq]
  | AttestationRawPubKey x =>
    cases other with
    | AttestationRawPubKey y =>
      obtain ⟨o, ho, rfl⟩ := h rfl (by simp [keyMetaEntryRank]) x y
      simp [cmp, database.KeyMetaEntry.read_discriminant, lift,
        core.cmp.impls.OrdIsize.cmp, keyMetaEntryCmp, ho]
    | _ =>
      simp [cmp, database.KeyMetaEntry.read_discriminant, lift,
        core.cmp.impls.OrdIsize.cmp, keyMetaEntryCmp, keyMetaEntryRank,
        compare, compareOfLessAndEq]
  | Sec1PublicKey x =>
    cases other with
    | Sec1PublicKey y =>
      obtain ⟨o, ho, rfl⟩ := h rfl (by simp [keyMetaEntryRank]) x y
      simp [cmp, database.KeyMetaEntry.read_discriminant, lift,
        core.cmp.impls.OrdIsize.cmp, keyMetaEntryCmp, ho]
    | _ =>
      simp [cmp, database.KeyMetaEntry.read_discriminant, lift,
        core.cmp.impls.OrdIsize.cmp, keyMetaEntryCmp, keyMetaEntryRank,
        compare, compareOfLessAndEq]

end keystore2.database.KeyMetaEntry.Insts.CoreCmpOrd

namespace keystore2.database.KeyMetaEntry.Insts.CoreCmpPartialOrdKeyMetaEntry
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialOrd<keystore2::database::KeyMetaEntry> for keystore2::database::KeyMetaEntry}::partial_cmp`**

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
