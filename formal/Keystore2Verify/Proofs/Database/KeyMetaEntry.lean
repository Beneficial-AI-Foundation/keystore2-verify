import Keystore2Verify.Specs.Defs.Database

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.KeyMetaEntry renaming db_tag → keyMetaEntryDbTag
open database.KeyMetaEntry renaming new_from_sql → keyMetaEntryNewFromSql
open database.utils.SqlField renaming get → sqlFieldGet
open database.DateTime.Insts renaming RusqliteTypesFrom_sqlFromSql → dateTimeFromSql
open alloc.vec.VecU8.Insts renaming RusqliteTypesFrom_sqlFromSql → vecU8FromSql
open database.KeyMetaEntry.new_from_sql.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleString → fnOnce0
open database.KeyMetaEntry.new_from_sql.closure_1.Insts renaming
  CoreOpsFunctionFnOnceTupleString → fnOnce1
open database.KeyMetaEntry.new_from_sql.closure_2.Insts renaming
  CoreOpsFunctionFnOnceTupleString → fnOnce2
open database.KeyMetaEntry.new_from_sql.closure_3.Insts renaming
  CoreOpsFunctionFnOnceTupleString → fnOnce3
open database.KeyMetaEntry.new_from_sql.closure_4.Insts renaming
  CoreOpsFunctionFnOnceTupleString → fnOnce4
open database.KeyMetaEntry.Insts
open CoreCmpPartialEqKeyMetaEntry renaming eq → keyMetaEntryEq
open CoreCmpOrd renaming cmp → keyMetaEntryCmpFn
open CoreCmpPartialOrdKeyMetaEntry renaming partial_cmp → keyMetaEntryPartialCmp

/-- exact: `db_tag` never fails. It returns the number of the variant, in the order of the
declaration: `CreationDate` 0, `AttestationExpirationDate` 1, `AttestationMacedPublicKey` 2,
`AttestationRawPubKey` 3, `Sec1PublicKey` 4. The payload is ignored. -/
theorem key_meta_entry_db_tag :
    (∀ x, keyMetaEntryDbTag (database.KeyMetaEntry.CreationDate x) = ok 0#i64) ∧
    (∀ x, keyMetaEntryDbTag (database.KeyMetaEntry.AttestationExpirationDate x) = ok 1#i64) ∧
    (∀ x, keyMetaEntryDbTag (database.KeyMetaEntry.AttestationMacedPublicKey x) = ok 2#i64) ∧
    (∀ x, keyMetaEntryDbTag (database.KeyMetaEntry.AttestationRawPubKey x) = ok 3#i64) ∧
    (∀ x, keyMetaEntryDbTag (database.KeyMetaEntry.Sec1PublicKey x) = ok 4#i64) := by
  sorry

/-- conditional: `new_from_sql` for the number 0 (`CreationDate`) reads the column of `data`. An
integer column `i` gives `Ok (CreationDate(i))`. A column of any other kind, or an index that is not
a column of the row, gives an error whose root cause is the `rusqlite` error of the read, of class
`other`.
Hypotheses: `RusqliteWithContextAssumption` at this call of `with_context` (for the error case, the
cause chain of the error of the read can be walked, `walksSql`, as the errors that `Row::get`
returns at this type have no source), `AllocFmtFormatSpec` and
`CoreFmtArgumentsFromStrNonconstSpec` (the closure that builds the context message calls both),
`RowGetSpec` (the error case for a column whose name, seen through `colName`, is valid
UTF-8, as keystore2's column `data` is)
and `DateTimeFromSqlContract`. The context message is not specified (idealisation I6).
Intent: doc comment database/utils.rs:109-110 (`new_from_sql` builds the entry of the given tag from
the field); the test `test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) loads
key metadata back unchanged. -/
theorem key_meta_entry_new_from_sql_creation_date
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteWithContextAssumption (T := database.DateTime) walksSql rootSql root
      fnOnce0)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames) (hget : ExternalsMore.RowGetSpec cell colName fsk rootSql)
    (hcol : DateTimeFromSqlContract vref fsk)
    (data : database.utils.SqlField) :
    (∀ i, sqlColumn cell vref data = some (.integer i) →
      keyMetaEntryNewFromSql 0#i64 data = ok (.Ok (.CreationDate i))) ∧
    (ExternalsMore.Utf8Ok (colName data.2 data.1) →
      (¬ ∃ i, sqlColumn cell vref data = some (.integer i)) →
      (∀ x, sqlFieldGet dateTimeFromSql data = ok (.Err x) → walksSql x) →
      ∃ e, keyMetaEntryNewFromSql 0#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) := by
  sorry

/-- conditional: `new_from_sql` for the number 1 (`AttestationExpirationDate`) reads the column of
`data`. An integer column `i` gives `Ok (AttestationExpirationDate(i))`. A column of any other kind,
or an index that is not a column of the row, gives an error whose root cause is the `rusqlite` error
of the read, of class `other`.
Hypotheses: `RusqliteWithContextAssumption` at this call of `with_context` (for the error case, the
cause chain of the error of the read can be walked, `walksSql`, as the errors that `Row::get`
returns at this type have no source), `AllocFmtFormatSpec` and
`CoreFmtArgumentsFromStrNonconstSpec` (the closure that builds the context message calls both),
`RowGetSpec` (the error case for a column whose name, seen through `colName`, is valid
UTF-8, as keystore2's column `data` is)
and `DateTimeFromSqlContract`. The context message is not specified (idealisation I6).
Intent: doc comment database/utils.rs:109-110 (`new_from_sql` builds the entry of the given tag from
the field); the test `test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) loads
key metadata back unchanged. -/
theorem key_meta_entry_new_from_sql_attestation_expiration_date
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteWithContextAssumption (T := database.DateTime) walksSql rootSql root
      fnOnce1)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames) (hget : ExternalsMore.RowGetSpec cell colName fsk rootSql)
    (hcol : DateTimeFromSqlContract vref fsk)
    (data : database.utils.SqlField) :
    (∀ i, sqlColumn cell vref data = some (.integer i) →
      keyMetaEntryNewFromSql 1#i64 data = ok (.Ok (.AttestationExpirationDate i))) ∧
    (ExternalsMore.Utf8Ok (colName data.2 data.1) →
      (¬ ∃ i, sqlColumn cell vref data = some (.integer i)) →
      (∀ x, sqlFieldGet dateTimeFromSql data = ok (.Err x) → walksSql x) →
      ∃ e, keyMetaEntryNewFromSql 1#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) := by
  sorry

/-- conditional: `new_from_sql` for the number 2 (`AttestationMacedPublicKey`) reads the column of
`data`. A blob column gives `Ok (AttestationMacedPublicKey(v))` with `v` holding the bytes of the
blob. A column of any other kind, or an index that is not a column of the row, gives an error whose
root cause is the `rusqlite` error of the read, of class `other`.
Hypotheses: `RusqliteWithContextAssumption` at this call of `with_context` (for the error case, the
cause chain of the error of the read can be walked, `walksSql`, as the errors that `Row::get`
returns at this type have no source), `AllocFmtFormatSpec` and
`CoreFmtArgumentsFromStrNonconstSpec` (the closure that builds the context message calls both),
`RowGetSpec` (the error case for a column whose name, seen through `colName`, is valid
UTF-8, as keystore2's column `data` is)
and `VecU8FromSqlSpec`. The context message is not specified (idealisation I6).
Intent: doc comment database/utils.rs:109-110 (`new_from_sql` builds the entry of the given tag from
the field); the test `test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) loads
key metadata back unchanged. -/
theorem key_meta_entry_new_from_sql_attestation_maced_public_key
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root
      fnOnce2)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames) (hget : ExternalsMore.RowGetSpec cell colName fsk rootSql)
    (hcol : ExternalsMore.VecU8FromSqlSpec vref fsk)
    (data : database.utils.SqlField) :
    (∀ bs, sqlColumn cell vref data = some (.blob bs) →
      ∃ v, keyMetaEntryNewFromSql 2#i64 data = ok (.Ok (.AttestationMacedPublicKey v)) ∧
        v.val = bs) ∧
    (ExternalsMore.Utf8Ok (colName data.2 data.1) →
      (¬ ∃ bs, sqlColumn cell vref data = some (.blob bs)) →
      (∀ x, sqlFieldGet vecU8FromSql data = ok (.Err x) → walksSql x) →
      ∃ e, keyMetaEntryNewFromSql 2#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) := by
  sorry

/-- conditional: `new_from_sql` for the number 3 (`AttestationRawPubKey`) reads the column of
`data`. A blob column gives `Ok (AttestationRawPubKey(v))` with `v` holding the bytes of the blob. A
column of any other kind, or an index that is not a column of the row, gives an error whose root
cause is the `rusqlite` error of the read, of class `other`.
Hypotheses: `RusqliteWithContextAssumption` at this call of `with_context` (for the error case, the
cause chain of the error of the read can be walked, `walksSql`, as the errors that `Row::get`
returns at this type have no source), `AllocFmtFormatSpec` and
`CoreFmtArgumentsFromStrNonconstSpec` (the closure that builds the context message calls both),
`RowGetSpec` (the error case for a column whose name, seen through `colName`, is valid
UTF-8, as keystore2's column `data` is)
and `VecU8FromSqlSpec`. The context message is not specified (idealisation I6).
Intent: doc comment database/utils.rs:109-110 (`new_from_sql` builds the entry of the given tag from
the field); the test `test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) loads
key metadata back unchanged. -/
theorem key_meta_entry_new_from_sql_attestation_raw_pub_key
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root
      fnOnce3)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames) (hget : ExternalsMore.RowGetSpec cell colName fsk rootSql)
    (hcol : ExternalsMore.VecU8FromSqlSpec vref fsk)
    (data : database.utils.SqlField) :
    (∀ bs, sqlColumn cell vref data = some (.blob bs) →
      ∃ v, keyMetaEntryNewFromSql 3#i64 data = ok (.Ok (.AttestationRawPubKey v)) ∧ v.val = bs) ∧
    (ExternalsMore.Utf8Ok (colName data.2 data.1) →
      (¬ ∃ bs, sqlColumn cell vref data = some (.blob bs)) →
      (∀ x, sqlFieldGet vecU8FromSql data = ok (.Err x) → walksSql x) →
      ∃ e, keyMetaEntryNewFromSql 3#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) := by
  sorry

/-- conditional: `new_from_sql` for the number 4 (`Sec1PublicKey`) reads the column of `data`. A
blob column gives `Ok (Sec1PublicKey(v))` with `v` holding the bytes of the blob. A column of any
other kind, or an index that is not a column of the row, gives an error whose root cause is the
`rusqlite` error of the read, of class `other`.
Hypotheses: `RusqliteWithContextAssumption` at this call of `with_context` (for the error case, the
cause chain of the error of the read can be walked, `walksSql`, as the errors that `Row::get`
returns at this type have no source), `AllocFmtFormatSpec` and
`CoreFmtArgumentsFromStrNonconstSpec` (the closure that builds the context message calls both),
`RowGetSpec` (the error case for a column whose name, seen through `colName`, is valid
UTF-8, as keystore2's column `data` is)
and `VecU8FromSqlSpec`. The context message is not specified (idealisation I6).
Intent: doc comment database/utils.rs:109-110 (`new_from_sql` builds the entry of the given tag from
the field); the test `test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508) loads
key metadata back unchanged. -/
theorem key_meta_entry_new_from_sql_sec1_public_key
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root
      fnOnce4)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames) (hget : ExternalsMore.RowGetSpec cell colName fsk rootSql)
    (hcol : ExternalsMore.VecU8FromSqlSpec vref fsk)
    (data : database.utils.SqlField) :
    (∀ bs, sqlColumn cell vref data = some (.blob bs) →
      ∃ v, keyMetaEntryNewFromSql 4#i64 data = ok (.Ok (.Sec1PublicKey v)) ∧ v.val = bs) ∧
    (ExternalsMore.Utf8Ok (colName data.2 data.1) →
      (¬ ∃ bs, sqlColumn cell vref data = some (.blob bs)) →
      (∀ x, sqlFieldGet vecU8FromSql data = ok (.Err x) → walksSql x) →
      ∃ e, keyMetaEntryNewFromSql 4#i64 data = ok (.Err e) ∧ root e = ErrRoot.other) := by
  sorry

/-- conditional: `new_from_sql` for a number that is not the number of a variant (below 0 or above
4) returns an error. In the Rust source this branch does not read the column. The error comes
from `anyhow!` and has a root cause that is none of the classified types: its class is `other`.
Hypotheses: `AllocFmtFormatSpec`, `AnyhowAdhocNewSpec` and `AnyhowMustUseSpec`. -/
theorem key_meta_entry_new_from_sql_unknown_tag
    (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hnew : AnyhowAdhocNewSpec root)
    (hmu : AnyhowMustUseSpec)
    (tag : Std.I64) (data : database.utils.SqlField) (h : tag.val < 0 ∨ 4 < tag.val) :
    ∃ e, keyMetaEntryNewFromSql tag data = ok (.Err e) ∧ root e = ErrRoot.other := by
  sorry

/-- exact: `eq` never fails. It returns `true` exactly when the two entries are the same variant
with equal payloads. -/
theorem key_meta_entry_eq (a b : database.KeyMetaEntry) :
    ∃ r, keyMetaEntryEq a b = ok r ∧ (r = true ↔ a = b) := by
  sorry

/-- conditional: when the two entries are different variants (hypothesis: the positions of the
variants differ), `cmp` never fails and compares the position of the variants. No assumption
about an external function is needed. -/
theorem key_meta_entry_cmp_variants (a b : database.KeyMetaEntry)
    (h : keyMetaEntryRank a ≠ keyMetaEntryRank b) :
    keyMetaEntryCmpFn a b = ok (compare (keyMetaEntryRank a) (keyMetaEntryRank b)) := by
  sorry

/-- conditional: `cmp` returns the order of the variants, and for equal variants the order of the
payloads (numbers as signed numbers, byte sequences lexicographically). Hypotheses:
`VecU8CmpSpec`. -/
theorem key_meta_entry_cmp (h : VecU8CmpSpec)
    (a b : database.KeyMetaEntry) :
    keyMetaEntryCmpFn a b = ok (keyMetaEntryCmp a b) := by
  sorry

/-- conditional: `partial_cmp` never fails and returns `Some` of the derived order of the two
entries: the variants first, then the payloads (signed dates, bytes in lexicographic order).
Hypothesis: `VecU8CmpSpec`.
Intent: database.rs:144 (`#[derive(... Ord, PartialOrd)]` on `KeyMetaEntry`: the derived
`partial_cmp` is `Some(cmp)`). -/
theorem key_meta_entry_partial_cmp (h : VecU8CmpSpec) (a b : database.KeyMetaEntry) :
    keyMetaEntryPartialCmp a b = ok (some (keyMetaEntryCmp a b)) := by
  sorry
