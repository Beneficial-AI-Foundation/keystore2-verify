import Keystore2Verify.Specs.Defs.Database

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.BlobMetaEntry renaming db_tag → blobMetaEntryDbTag
open database.BlobMetaEntry renaming new_from_sql → blobMetaEntryNewFromSql
open database.utils.SqlField renaming get → sqlFieldGet
open database.EncryptedBy.Insts renaming RusqliteTypesFrom_sqlFromSql → encryptedByFromSql
open I32.Insts renaming RusqliteTypesFrom_sqlFromSql → i32FromSql
open database.Uuid.Insts renaming RusqliteTypesFrom_sqlFromSql → uuidFromSql
open alloc.vec.VecU8.Insts renaming RusqliteTypesFrom_sqlFromSql → vecU8FromSql
open database.BlobMetaEntry.new_from_sql.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleString → fnOnce0
open database.BlobMetaEntry.new_from_sql.closure_1.Insts renaming
  CoreOpsFunctionFnOnceTupleString → fnOnce1
open database.BlobMetaEntry.new_from_sql.closure_2.Insts renaming
  CoreOpsFunctionFnOnceTupleString → fnOnce2
open database.BlobMetaEntry.new_from_sql.closure_3.Insts renaming
  CoreOpsFunctionFnOnceTupleString → fnOnce3
open database.BlobMetaEntry.new_from_sql.closure_4.Insts renaming
  CoreOpsFunctionFnOnceTupleString → fnOnce4
open database.BlobMetaEntry.new_from_sql.closure_5.Insts renaming
  CoreOpsFunctionFnOnceTupleString → fnOnce5
open database.BlobMetaEntry.new_from_sql.closure_6.Insts renaming
  CoreOpsFunctionFnOnceTupleString → fnOnce6
open database.BlobMetaEntry.Insts
open CoreCmpPartialEqBlobMetaEntry renaming eq → blobMetaEntryEq
open CoreCmpOrd renaming cmp → blobMetaEntryCmpFn
open CoreCmpPartialOrdBlobMetaEntry renaming partial_cmp → blobMetaEntryPartialCmp

/-- exact: `db_tag` never fails. It returns the number of the variant, in the order of the
declaration: `EncryptedBy` 0, `Salt` 1, `Iv` 2, `AeadTag` 3, `KmUuid` 4, `PublicKey` 5,
`MaxBootLevel` 6. The payload is ignored. -/
theorem blob_meta_entry_db_tag :
    (∀ x, blobMetaEntryDbTag (database.BlobMetaEntry.EncryptedBy x) = ok 0#i64) ∧
    (∀ x, blobMetaEntryDbTag (database.BlobMetaEntry.Salt x) = ok 1#i64) ∧
    (∀ x, blobMetaEntryDbTag (database.BlobMetaEntry.Iv x) = ok 2#i64) ∧
    (∀ x, blobMetaEntryDbTag (database.BlobMetaEntry.AeadTag x) = ok 3#i64) ∧
    (∀ x, blobMetaEntryDbTag (database.BlobMetaEntry.KmUuid x) = ok 4#i64) ∧
    (∀ x, blobMetaEntryDbTag (database.BlobMetaEntry.PublicKey x) = ok 5#i64) ∧
    (∀ x, blobMetaEntryDbTag (database.BlobMetaEntry.MaxBootLevel x) = ok 6#i64) := by
  sorry

/-- conditional: `new_from_sql` for the number 0 (`EncryptedBy`) reads the column of `data`. A
`NULL` column gives `Ok (EncryptedBy(Password))` and an integer column `i` gives
`Ok (EncryptedBy(KeyId(i)))`. An index that is not a column of the row gives an error whose root
cause is the `rusqlite` error of the read, of class `other`, and so does a column of any other kind
whose name, seen through `colName`, is valid UTF-8; for a column of another kind whose name is not
valid UTF-8, `Row::get` panics and `new_from_sql` fails with that panic, before `with_context`.
Hypotheses: `RowGetSpec` (the errors that `Row::get` builds at this type have no source, so their
cause chain can be walked: `walksSql`), `RusqliteWithContextAssumption` at this call of
`with_context` with the same `walksSql`, `AllocFmtFormatSpec` and
`CoreFmtArgumentsFromStrNonconstSpec` (the closure that builds the context message calls both) and
`EncryptedByFromSqlContract`.
message text not specified (idealisation I6).
Intent: doc comment database/utils.rs:109-110 (`new_from_sql` builds the entry of the given tag from
the field); the tests `test_set_blob` (database/tests.rs:468) and
`test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) load blob metadata back
unchanged. Doc comment database.rs:367-371 (`Password` is stored as `NULL`). -/
theorem blob_meta_entry_new_from_sql_encrypted_by
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteWithContextAssumption (T := database.EncryptedBy) walksSql rootSql root
      fnOnce0)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames)
    (hget : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (hcol : EncryptedByFromSqlContract vref fsk)
    (data : database.utils.SqlField) :
    (sqlColumn cell vref data = some .null →
      blobMetaEntryNewFromSql 0#i64 data = ok (.Ok (.EncryptedBy .Password))) ∧
    (∀ i, sqlColumn cell vref data = some (.integer i) →
      blobMetaEntryNewFromSql 0#i64 data = ok (.Ok (.EncryptedBy (.KeyId i)))) ∧
    (sqlColumn cell vref data = none →
      ∃ e, blobMetaEntryNewFromSql 0#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) ∧
    (∀ c, sqlColumn cell vref data = some c → (¬ (c = .null ∨ ∃ i, c = .integer i)) →
      (ExternalsMore.Utf8Ok (colName data.2 data.1) →
        ∃ e, blobMetaEntryNewFromSql 0#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) ∧
      (¬ ExternalsMore.Utf8Ok (colName data.2 data.1) →
        blobMetaEntryNewFromSql 0#i64 data = fail .panic)) := by
  sorry

/-- conditional: `new_from_sql` for the number 1 (`Salt`) reads the column of `data`. A blob column
gives `Ok (Salt(v))` with `v` holding the bytes of the blob. An index that is not a column of the
row gives an error whose root cause is the `rusqlite` error of the read, of class `other`, and so
does a column of any other kind whose name, seen through `colName`, is valid UTF-8; for a column of
another kind whose name is not valid UTF-8, `Row::get` panics and `new_from_sql` fails with that
panic, before `with_context`.
Hypotheses: `RowGetSpec` (the errors that `Row::get` builds at this type have no source, so their
cause chain can be walked: `walksSql`), `RusqliteWithContextAssumption` at this call of
`with_context` with the same `walksSql`, `AllocFmtFormatSpec` and
`CoreFmtArgumentsFromStrNonconstSpec` (the closure that builds the context message calls both) and
`VecU8FromSqlSpec`.
message text not specified (idealisation I6).
Intent: doc comment database/utils.rs:109-110 (`new_from_sql` builds the entry of the given tag from
the field); the tests `test_set_blob` (database/tests.rs:468) and
`test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) load blob metadata back
unchanged. -/
theorem blob_meta_entry_new_from_sql_salt
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root
      fnOnce1)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames)
    (hget : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (hcol : ExternalsMore.VecU8FromSqlSpec vref fsk)
    (data : database.utils.SqlField) :
    (∀ bs, sqlColumn cell vref data = some (.blob bs) →
      ∃ v, blobMetaEntryNewFromSql 1#i64 data = ok (.Ok (.Salt v)) ∧ v.val = bs) ∧
    (sqlColumn cell vref data = none →
      ∃ e, blobMetaEntryNewFromSql 1#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) ∧
    (∀ c, sqlColumn cell vref data = some c → (¬ ∃ bs, c = .blob bs) →
      (ExternalsMore.Utf8Ok (colName data.2 data.1) →
        ∃ e, blobMetaEntryNewFromSql 1#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) ∧
      (¬ ExternalsMore.Utf8Ok (colName data.2 data.1) →
        blobMetaEntryNewFromSql 1#i64 data = fail .panic)) := by
  sorry

/-- conditional: `new_from_sql` for the number 2 (`Iv`) reads the column of `data`. A blob column
gives `Ok (Iv(v))` with `v` holding the bytes of the blob. An index that is not a column of the row
gives an error whose root cause is the `rusqlite` error of the read, of class `other`, and so does a
column of any other kind whose name, seen through `colName`, is valid UTF-8; for a column of another
kind whose name is not valid UTF-8, `Row::get` panics and `new_from_sql` fails with that panic,
before `with_context`.
Hypotheses: `RowGetSpec` (the errors that `Row::get` builds at this type have no source, so their
cause chain can be walked: `walksSql`), `RusqliteWithContextAssumption` at this call of
`with_context` with the same `walksSql`, `AllocFmtFormatSpec` and
`CoreFmtArgumentsFromStrNonconstSpec` (the closure that builds the context message calls both) and
`VecU8FromSqlSpec`.
message text not specified (idealisation I6).
Intent: doc comment database/utils.rs:109-110 (`new_from_sql` builds the entry of the given tag from
the field); the tests `test_set_blob` (database/tests.rs:468) and
`test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) load blob metadata back
unchanged. -/
theorem blob_meta_entry_new_from_sql_iv
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root
      fnOnce2)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames)
    (hget : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (hcol : ExternalsMore.VecU8FromSqlSpec vref fsk)
    (data : database.utils.SqlField) :
    (∀ bs, sqlColumn cell vref data = some (.blob bs) →
      ∃ v, blobMetaEntryNewFromSql 2#i64 data = ok (.Ok (.Iv v)) ∧ v.val = bs) ∧
    (sqlColumn cell vref data = none →
      ∃ e, blobMetaEntryNewFromSql 2#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) ∧
    (∀ c, sqlColumn cell vref data = some c → (¬ ∃ bs, c = .blob bs) →
      (ExternalsMore.Utf8Ok (colName data.2 data.1) →
        ∃ e, blobMetaEntryNewFromSql 2#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) ∧
      (¬ ExternalsMore.Utf8Ok (colName data.2 data.1) →
        blobMetaEntryNewFromSql 2#i64 data = fail .panic)) := by
  sorry

/-- conditional: `new_from_sql` for the number 3 (`AeadTag`) reads the column of `data`. A blob
column gives `Ok (AeadTag(v))` with `v` holding the bytes of the blob. An index that is not a column
of the row gives an error whose root cause is the `rusqlite` error of the read, of class `other`,
and so does a column of any other kind whose name, seen through `colName`, is valid UTF-8; for a
column of another kind whose name is not valid UTF-8, `Row::get` panics and `new_from_sql` fails
with that panic, before `with_context`.
Hypotheses: `RowGetSpec` (the errors that `Row::get` builds at this type have no source, so their
cause chain can be walked: `walksSql`), `RusqliteWithContextAssumption` at this call of
`with_context` with the same `walksSql`, `AllocFmtFormatSpec` and
`CoreFmtArgumentsFromStrNonconstSpec` (the closure that builds the context message calls both) and
`VecU8FromSqlSpec`.
message text not specified (idealisation I6).
Intent: doc comment database/utils.rs:109-110 (`new_from_sql` builds the entry of the given tag from
the field); the tests `test_set_blob` (database/tests.rs:468) and
`test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) load blob metadata back
unchanged. -/
theorem blob_meta_entry_new_from_sql_aead_tag
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root
      fnOnce3)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames)
    (hget : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (hcol : ExternalsMore.VecU8FromSqlSpec vref fsk)
    (data : database.utils.SqlField) :
    (∀ bs, sqlColumn cell vref data = some (.blob bs) →
      ∃ v, blobMetaEntryNewFromSql 3#i64 data = ok (.Ok (.AeadTag v)) ∧ v.val = bs) ∧
    (sqlColumn cell vref data = none →
      ∃ e, blobMetaEntryNewFromSql 3#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) ∧
    (∀ c, sqlColumn cell vref data = some c → (¬ ∃ bs, c = .blob bs) →
      (ExternalsMore.Utf8Ok (colName data.2 data.1) →
        ∃ e, blobMetaEntryNewFromSql 3#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) ∧
      (¬ ExternalsMore.Utf8Ok (colName data.2 data.1) →
        blobMetaEntryNewFromSql 3#i64 data = fail .panic)) := by
  sorry

/-- conditional: `new_from_sql` for the number 4 (`KmUuid`) reads the column of `data`. A blob
column of 16 bytes gives `Ok (KmUuid(u))` with `u` holding those bytes. An index that is not a
column of the row, or a blob of another length, gives an error whose root cause is the `rusqlite`
error of the read, of class `other`, and so does a column that is not a blob whose name, seen
through `colName`, is valid UTF-8; for a column that is not a blob and whose name is not valid
UTF-8, `Row::get` panics and `new_from_sql` fails with that panic, before `with_context`.
Hypotheses: `RowGetSpec` (the errors that `Row::get` builds at this type have no source, so their
cause chain can be walked: `walksSql`), `RusqliteWithContextAssumption` at this call of
`with_context` with the same `walksSql`, `AllocFmtFormatSpec` and
`CoreFmtArgumentsFromStrNonconstSpec` (the closure that builds the context message calls both) and
`UuidFromSqlContract`.
message text not specified (idealisation I6).
Intent: doc comment database/utils.rs:109-110 (`new_from_sql` builds the entry of the given tag from
the field); the tests `test_set_blob` (database/tests.rs:468) and
`test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) load blob metadata back
unchanged. -/
theorem blob_meta_entry_new_from_sql_km_uuid
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteWithContextAssumption (T := database.Uuid) walksSql rootSql root
      fnOnce4)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames)
    (hget : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (hcol : UuidFromSqlContract vref fsk)
    (data : database.utils.SqlField) :
    (∀ bs, sqlColumn cell vref data = some (.blob bs) → bs.length = 16 →
      ∃ u, blobMetaEntryNewFromSql 4#i64 data = ok (.Ok (.KmUuid u)) ∧ u.val = bs) ∧
    (sqlColumn cell vref data = none →
      ∃ e, blobMetaEntryNewFromSql 4#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) ∧
    (∀ bs, sqlColumn cell vref data = some (.blob bs) → bs.length ≠ 16 →
      ∃ e, blobMetaEntryNewFromSql 4#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) ∧
    (∀ c, sqlColumn cell vref data = some c → (¬ ∃ bs, c = .blob bs) →
      (ExternalsMore.Utf8Ok (colName data.2 data.1) →
        ∃ e, blobMetaEntryNewFromSql 4#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) ∧
      (¬ ExternalsMore.Utf8Ok (colName data.2 data.1) →
        blobMetaEntryNewFromSql 4#i64 data = fail .panic)) := by
  sorry

/-- conditional: `new_from_sql` for the number 5 (`PublicKey`) reads the column of `data`. A blob
column gives `Ok (PublicKey(v))` with `v` holding the bytes of the blob. An index that is not a
column of the row gives an error whose root cause is the `rusqlite` error of the read, of class
`other`, and so does a column of any other kind whose name, seen through `colName`, is valid UTF-8;
for a column of another kind whose name is not valid UTF-8, `Row::get` panics and `new_from_sql`
fails with that panic, before `with_context`.
Hypotheses: `RowGetSpec` (the errors that `Row::get` builds at this type have no source, so their
cause chain can be walked: `walksSql`), `RusqliteWithContextAssumption` at this call of
`with_context` with the same `walksSql`, `AllocFmtFormatSpec` and
`CoreFmtArgumentsFromStrNonconstSpec` (the closure that builds the context message calls both) and
`VecU8FromSqlSpec`.
message text not specified (idealisation I6).
Intent: doc comment database/utils.rs:109-110 (`new_from_sql` builds the entry of the given tag from
the field); the tests `test_set_blob` (database/tests.rs:468) and
`test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) load blob metadata back
unchanged. -/
theorem blob_meta_entry_new_from_sql_public_key
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root
      fnOnce5)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames)
    (hget : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (hcol : ExternalsMore.VecU8FromSqlSpec vref fsk)
    (data : database.utils.SqlField) :
    (∀ bs, sqlColumn cell vref data = some (.blob bs) →
      ∃ v, blobMetaEntryNewFromSql 5#i64 data = ok (.Ok (.PublicKey v)) ∧ v.val = bs) ∧
    (sqlColumn cell vref data = none →
      ∃ e, blobMetaEntryNewFromSql 5#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) ∧
    (∀ c, sqlColumn cell vref data = some c → (¬ ∃ bs, c = .blob bs) →
      (ExternalsMore.Utf8Ok (colName data.2 data.1) →
        ∃ e, blobMetaEntryNewFromSql 5#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) ∧
      (¬ ExternalsMore.Utf8Ok (colName data.2 data.1) →
        blobMetaEntryNewFromSql 5#i64 data = fail .panic)) := by
  sorry

/-- conditional: `new_from_sql` for the number 6 (`MaxBootLevel`) reads the column of `data`. An
integer column `i` in the range of `i32` gives `Ok (MaxBootLevel(i))`. An index that is not a column
of the row, or an integer out of that range, gives an error whose root cause is the `rusqlite` error
of the read, of class `other`, and so does a column that is not an integer whose name, seen through
`colName`, is valid UTF-8; for a column that is not an integer and whose name is not valid UTF-8,
`Row::get` panics and `new_from_sql` fails with that panic, before `with_context`.
Hypotheses: `RowGetSpec` (the errors that `Row::get` builds at this type have no source, so their
cause chain can be walked: `walksSql`), `RusqliteWithContextAssumption` at this call of
`with_context` with the same `walksSql`, `AllocFmtFormatSpec` and
`CoreFmtArgumentsFromStrNonconstSpec` (the closure that builds the context message calls both) and
`I32FromSqlSpec`.
message text not specified (idealisation I6).
Intent: doc comment database/utils.rs:109-110 (`new_from_sql` builds the entry of the given tag from
the field) and database.rs:231-233 (the boot level is an `i32`). -/
theorem blob_meta_entry_new_from_sql_max_boot_level
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteWithContextAssumption (T := Std.I32) walksSql rootSql root
      fnOnce6)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames)
    (hget : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (hcol : ExternalsMore.I32FromSqlSpec vref fsk)
    (data : database.utils.SqlField) :
    (∀ i : Std.I64, sqlColumn cell vref data = some (.integer i) →
      Std.I32.min ≤ i.val → i.val ≤ Std.I32.max →
      ∃ x, blobMetaEntryNewFromSql 6#i64 data = ok (.Ok (.MaxBootLevel x)) ∧ x.val = i.val) ∧
    (sqlColumn cell vref data = none →
      ∃ e, blobMetaEntryNewFromSql 6#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) ∧
    (∀ i : Std.I64, sqlColumn cell vref data = some (.integer i) →
      i.val < Std.I32.min ∨ Std.I32.max < i.val →
      ∃ e, blobMetaEntryNewFromSql 6#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) ∧
    (∀ c, sqlColumn cell vref data = some c → (¬ ∃ i, c = .integer i) →
      (ExternalsMore.Utf8Ok (colName data.2 data.1) →
        ∃ e, blobMetaEntryNewFromSql 6#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) ∧
      (¬ ExternalsMore.Utf8Ok (colName data.2 data.1) →
        blobMetaEntryNewFromSql 6#i64 data = fail .panic)) := by
  sorry

/-- conditional: `new_from_sql` for a number that is not the number of a variant (below 0 or above
6) returns an error. In the Rust source this branch does not read the column. The error comes
from `anyhow!` and has a root cause that is none of the classified types: its class is `other`.
Hypotheses: `AllocFmtFormatSpec`, `AnyhowAdhocNewSpec` and `AnyhowMustUseSpec`.
message text not specified (idealisation I6). -/
theorem blob_meta_entry_new_from_sql_unknown_tag
    (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hnew : AnyhowAdhocNewSpec root)
    (hmu : AnyhowMustUseSpec)
    (tag : Std.I64) (data : database.utils.SqlField) (h : tag.val < 0 ∨ 6 < tag.val) :
    ∃ e, blobMetaEntryNewFromSql tag data = ok (.Err e) ∧ root e = ErrRoot.other := by
  sorry

/-- exact: `eq` never fails. It returns `true` exactly when the two entries are the same variant
with equal payloads. -/
theorem blob_meta_entry_eq (a b : database.BlobMetaEntry) :
    ∃ r, blobMetaEntryEq a b = ok r ∧ (r = true ↔ a = b) := by
  sorry

/-- conditional: when the two entries are different variants (hypothesis: the positions of the
variants differ), `cmp` never fails and compares the position of the variants. No assumption
about an external function is needed. -/
theorem blob_meta_entry_cmp_variants (a b : database.BlobMetaEntry)
    (h : blobMetaEntryRank a ≠ blobMetaEntryRank b) :
    blobMetaEntryCmpFn a b = ok (compare (blobMetaEntryRank a) (blobMetaEntryRank b)) := by
  sorry

/-- conditional: `cmp` returns the order of the variants, and for equal variants the order of the
payloads (numbers as signed numbers, byte sequences lexicographically). Hypotheses:
`VecU8CmpSpec` and `ArrayU8Cmp16Spec` (the `KmUuid` payload is a 16-byte array). -/
theorem blob_meta_entry_cmp (h : VecU8CmpSpec) (harr : ArrayU8Cmp16Spec)
    (a b : database.BlobMetaEntry) :
    blobMetaEntryCmpFn a b = ok (blobMetaEntryCmp a b) := by
  sorry

/-- conditional: `partial_cmp` never fails and returns `Some` of the derived order of the two
entries: the variants first, then the payloads. Hypotheses: `VecU8CmpSpec` and `ArrayU8Cmp16Spec`.
Intent: database.rs:215 (`#[derive(... Ord, PartialOrd)]` on `BlobMetaEntry`: the derived
`partial_cmp` is `Some(cmp)`). -/
theorem blob_meta_entry_partial_cmp (h : VecU8CmpSpec) (harr : ArrayU8Cmp16Spec)
    (a b : database.BlobMetaEntry) :
    blobMetaEntryPartialCmp a b = ok (some (blobMetaEntryCmp a b)) := by
  sorry
