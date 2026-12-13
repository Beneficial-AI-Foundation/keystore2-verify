import Keystore2Verify.Specs.Defs.Database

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

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeyMetaEntry}::db_tag`**

exact: `db_tag` never fails. It returns the number of the variant, in the order of the
declaration: `CreationDate` 0, `AttestationExpirationDate` 1, `AttestationMacedPublicKey` 2,
`AttestationRawPubKey` 3, `Sec1PublicKey` 4. The payload is ignored. -/
@[step]
theorem db_tag_spec (self : database.KeyMetaEntry) :
    db_tag self ⦃ (result : Std.I64) =>
      result.val = keyMetaEntryRank self ⦄ := by
  sorry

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
Hypotheses, each only on the runs that make the call: for the number of a variant, the
component of `RowGetSpec` at the type of the read (`hgetD`, `hgetV`; the errors that `Row::get`
builds at this type have no source, so their cause chain can be walked: `walksSql`) and, when the
index is a column of the row, the assumption about the `column_result` of that type
(`DateTimeFromSqlContract` or `VecU8FromSqlSpec`); when the read returns `Ok v`, that
`with_context` returns `Ok v` (`hok0` to `hok4`; the closure is not called); when the read
fails (the conditions of the `Err` case below), `RusqliteWithContextAssumption` at its call of
`with_context` with the same `walksSql`, and `CoreFmtArgumentsFromStrNonconstSpec` and
`AllocFmtFormatSpec` for the closure that builds the context message; for any other number,
`AllocFmtFormatSpec`, `AnyhowAdhocNewSpec` and `AnyhowMustUseSpec`.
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
    (hgetD : db_tag = 0#i64 ∨ db_tag = 1#i64 →
      ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
        database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql.column_result
        (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
          database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql))
    (hgetV : db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 4#i64 →
      ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
        alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql.column_result
        (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
          alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql))
    (hcolD : db_tag = 0#i64 ∨ db_tag = 1#i64 → sqlColumn cell vref data ≠ none →
      DateTimeFromSqlContract vref fsk)
    (hcolV : db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 4#i64 → sqlColumn cell vref data ≠ none →
      ExternalsMore.VecU8FromSqlSpec vref fsk)
    (hok0 : db_tag = 0#i64 → ∀ v,
      database.utils.SqlField.get database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.creationDate.inst (.Ok v) () =
        ok (.Ok v))
    (hok1 : db_tag = 1#i64 → ∀ v,
      database.utils.SqlField.get database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.attestationExpirationDate.inst
        (.Ok v) () = ok (.Ok v))
    (hok2 : db_tag = 2#i64 → ∀ v,
      database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.attestationMacedPublicKey.inst
        (.Ok v) () = ok (.Ok v))
    (hok3 : db_tag = 3#i64 → ∀ v,
      database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.attestationRawPubKey.inst
        (.Ok v) () = ok (.Ok v))
    (hok4 : db_tag = 4#i64 → ∀ v,
      database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.sec1PublicKey.inst
        (.Ok v) () = ok (.Ok v))
    (hctx0 : db_tag = 0#i64 → (∀ i, sqlColumn cell vref data ≠ some (.integer i)) →
      RusqliteWithContextAssumption (T := database.DateTime) walksSql rootSql root .creationDate)
    (hctx1 : db_tag = 1#i64 → (∀ i, sqlColumn cell vref data ≠ some (.integer i)) →
      RusqliteWithContextAssumption (T := database.DateTime) walksSql rootSql root
        .attestationExpirationDate)
    (hctx2 : db_tag = 2#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
      RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root
        .attestationMacedPublicKey)
    (hctx3 : db_tag = 3#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
      RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root
        .attestationRawPubKey)
    (hctx4 : db_tag = 4#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
      RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root
        .sec1PublicKey)
    (hargs : ((db_tag = 0#i64 ∨ db_tag = 1#i64) ∧
        ∀ i, sqlColumn cell vref data ≠ some (.integer i)) ∨
      ((db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 4#i64) ∧
        ∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
      CoreFmtArgumentsFromStrNonconstSpec)
    (hfmt : ((db_tag = 0#i64 ∨ db_tag = 1#i64) ∧
        ∀ i, sqlColumn cell vref data ≠ some (.integer i)) ∨
      ((db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 4#i64) ∧
        ∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) ∨
      db_tag.val < 0 ∨ 4 < db_tag.val → AllocFmtFormatSpec)
    (hnew : db_tag.val < 0 ∨ 4 < db_tag.val → AnyhowAdhocNewSpec root)
    (hmu : db_tag.val < 0 ∨ 4 < db_tag.val → AnyhowMustUseSpec)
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
  sorry

end keystore2.database.KeyMetaEntry

namespace keystore2.database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialEq<keystore2::database::KeyMetaEntry> for keystore2::database::KeyMetaEntry}::eq`**

exact: `eq` never fails. It returns `true` exactly when the two entries are the same variant
with equal payloads. -/
@[step]
theorem eq_spec (self other : database.KeyMetaEntry) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  sorry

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
  sorry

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
  sorry

end keystore2.database.KeyMetaEntry.Insts.CoreCmpPartialOrdKeyMetaEntry
