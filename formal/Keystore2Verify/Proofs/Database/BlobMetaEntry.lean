import Keystore2Verify.Specs.Defs.Database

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
  sorry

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
Hypotheses, each only on the runs that make the call: for the number of a variant, the
component of `RowGetSpec` at the type of the read (`hget0`, `hgetV`, `hget4`, `hget6`; the errors
that `Row::get` builds at this type have no source, so their cause chain can be walked:
`walksSql`) and, when the index is a column of the row, the assumption about the `column_result`
of that type (`EncryptedByFromSqlContract`, `VecU8FromSqlSpec`, `UuidFromSqlContract` or
`I32FromSqlSpec`); when the read returns `Ok v`, that `with_context` returns `Ok v` (`hok0` to
`hok6`; the closure is not called); when the read fails (the conditions of the `Err` case below),
`RusqliteWithContextAssumption` at its call of `with_context` with the same `walksSql`, and
`CoreFmtArgumentsFromStrNonconstSpec` and `AllocFmtFormatSpec` for the closure that builds the
context message; for any other number, `AllocFmtFormatSpec`, `AnyhowAdhocNewSpec` and
`AnyhowMustUseSpec`.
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
    (hget0 : db_tag = 0#i64 →
      ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
        database.EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql.column_result
        (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
          database.EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql))
    (hgetV : db_tag = 1#i64 ∨ db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 5#i64 →
      ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
        alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql.column_result
        (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
          alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql))
    (hget4 : db_tag = 4#i64 →
      ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
        database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql.column_result
        (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
          database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql))
    (hget6 : db_tag = 6#i64 →
      ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
        I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result
        (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
          I32.Insts.RusqliteTypesFrom_sqlFromSql))
    (hcol0 : db_tag = 0#i64 → sqlColumn cell vref data ≠ none →
      EncryptedByFromSqlContract vref fsk)
    (hcolV : db_tag = 1#i64 ∨ db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 5#i64 →
      sqlColumn cell vref data ≠ none → ExternalsMore.VecU8FromSqlSpec vref fsk)
    (hcol4 : db_tag = 4#i64 → sqlColumn cell vref data ≠ none → UuidFromSqlContract vref fsk)
    (hcol6 : db_tag = 6#i64 → sqlColumn cell vref data ≠ none →
      ExternalsMore.I32FromSqlSpec vref fsk)
    (hok0 : db_tag = 0#i64 → ∀ v,
      database.utils.SqlField.get database.EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.encryptedBy.inst
        (.Ok v) () = ok (.Ok v))
    (hok1 : db_tag = 1#i64 → ∀ v,
      database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.salt.inst
        (.Ok v) () = ok (.Ok v))
    (hok2 : db_tag = 2#i64 → ∀ v,
      database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.iv.inst
        (.Ok v) () = ok (.Ok v))
    (hok3 : db_tag = 3#i64 → ∀ v,
      database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.aeadTag.inst
        (.Ok v) () = ok (.Ok v))
    (hok4 : db_tag = 4#i64 → ∀ v,
      database.utils.SqlField.get database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.kmUuid.inst
        (.Ok v) () = ok (.Ok v))
    (hok5 : db_tag = 5#i64 → ∀ v,
      database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.publicKey.inst
        (.Ok v) () = ok (.Ok v))
    (hok6 : db_tag = 6#i64 → ∀ v,
      database.utils.SqlField.get I32.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.maxBootLevel.inst
        (.Ok v) () = ok (.Ok v))
    (hctx0 : db_tag = 0#i64 → sqlColumn cell vref data ≠ some .null →
      (∀ i, sqlColumn cell vref data ≠ some (.integer i)) →
      RusqliteWithContextAssumption (T := database.EncryptedBy) walksSql rootSql root .encryptedBy)
    (hctx1 : db_tag = 1#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
      RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root .salt)
    (hctx2 : db_tag = 2#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
      RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root .iv)
    (hctx3 : db_tag = 3#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
      RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root .aeadTag)
    (hctx4 : db_tag = 4#i64 →
      (∀ bs, sqlColumn cell vref data = some (.blob bs) → bs.length ≠ 16) →
      RusqliteWithContextAssumption (T := database.Uuid) walksSql rootSql root .kmUuid)
    (hctx5 : db_tag = 5#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
      RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root .publicKey)
    (hctx6 : db_tag = 6#i64 →
      (∀ i : Std.I64, sqlColumn cell vref data = some (.integer i) →
        i.val < Std.I32.min ∨ Std.I32.max < i.val) →
      RusqliteWithContextAssumption (T := Std.I32) walksSql rootSql root .maxBootLevel)
    (hargs : (db_tag = 0#i64 ∧ sqlColumn cell vref data ≠ some .null ∧
        ∀ i, sqlColumn cell vref data ≠ some (.integer i)) ∨
      ((db_tag = 1#i64 ∨ db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 5#i64) ∧
        ∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) ∨
      (db_tag = 4#i64 ∧ ∀ bs, sqlColumn cell vref data = some (.blob bs) → bs.length ≠ 16) ∨
      (db_tag = 6#i64 ∧ ∀ i : Std.I64, sqlColumn cell vref data = some (.integer i) →
          i.val < Std.I32.min ∨ Std.I32.max < i.val) →
      CoreFmtArgumentsFromStrNonconstSpec)
    (hfmt : (db_tag = 0#i64 ∧ sqlColumn cell vref data ≠ some .null ∧
        ∀ i, sqlColumn cell vref data ≠ some (.integer i)) ∨
      ((db_tag = 1#i64 ∨ db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 5#i64) ∧
        ∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) ∨
      (db_tag = 4#i64 ∧ ∀ bs, sqlColumn cell vref data = some (.blob bs) → bs.length ≠ 16) ∨
      (db_tag = 6#i64 ∧ ∀ i : Std.I64, sqlColumn cell vref data = some (.integer i) →
          i.val < Std.I32.min ∨ Std.I32.max < i.val) ∨
      db_tag.val < 0 ∨ 6 < db_tag.val → AllocFmtFormatSpec)
    (hnew : db_tag.val < 0 ∨ 6 < db_tag.val → AnyhowAdhocNewSpec root)
    (hmu : db_tag.val < 0 ∨ 6 < db_tag.val → AnyhowMustUseSpec)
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
  sorry

end keystore2.database.BlobMetaEntry

namespace keystore2.database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialEq<keystore2::database::BlobMetaEntry> for keystore2::database::BlobMetaEntry}::eq`**

exact: `eq` never fails. It returns `true` exactly when the two entries are the same variant
with equal payloads. -/
@[step]
theorem eq_spec (self other : database.BlobMetaEntry) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  sorry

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
  sorry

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
  sorry

end keystore2.database.BlobMetaEntry.Insts.CoreCmpPartialOrdBlobMetaEntry
