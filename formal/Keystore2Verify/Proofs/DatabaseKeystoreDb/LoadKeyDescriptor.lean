import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

/-!
# Spec theorems for `keystore2::database::KeystoreDB::load_key_descriptor`

`load_key_descriptor` returns the descriptor (domain, namespace and alias) of the key entry with a
given id. It runs a deferred transaction whose closure reads one row with `query_row`; a missing
row gives `None`.

`load_key_descriptor` runs a deferred transaction whose closure asks `query_row` for the domain,
the namespace and the alias of the key entry `key_id`, turns "no row" into `None` with `optional`,
adds a context to an error and asks for no garbage collection. The statements observe what SQLite
gives for the query through `foundS` (one read; `some` of the outcome, as the work of `query_row`
outside the row reader returns) and the columns of the row through `cell` and `vref`.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeystoreDB.load_key_descriptor.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared0RowResultKeyDescriptorError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)

-- The extracted name repeats `closure`: the row reader is a closure inside the transaction closure.
set_option linter.dupNamespace false in
/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::load_key_descriptor::{closure}::{impl core::ops::function::FnOnce<(&'_0 rusqlite::row::Row<'_1>,), core::result::Result<android_system_keystore2::aidl::android::system::keystore2::KeyDescriptor::KeyDescriptor, rusqlite::error::Error>> for keystore2::database::{keystore2::database::KeystoreDB}::load_key_descriptor::{closure}::{closure}}::call_once`**

conditional: the row reader of `load_key_descriptor` reads column 0 (`domain`) at `i32`, then
column 1 (`namespace`) at `i64`, then column 2 (`alias`) at `Option<String>`. On a row whose column
0 holds an integer `i` in the range of `i32`, column 1 an integer `n`, and column 2 either `NULL`
(alias `none`) or the UTF-8 text of `s` (alias `some s`), it returns `Ok k` with the domain `i`,
the namespace `n`, the alias and no blob. Otherwise it returns an `Err x`, and `x` is not an error
that `Row::get` never returns (so not `noRows` under `DescriptorRowGetSpec`): it fails at column 0
when it is missing, is not an integer (`NULL`, as in the row of a key that `rebind_alias` unbound; a
real, text or a blob), or is an integer outside the range of `i32`, and the later columns are not
read; it fails at column 1 when column 0 is read and column 1 is missing or is not an integer, and
the alias is not read; in these two cases the root cause of `x` is of class `other`
(`InvalidColumnIndex`, `InvalidColumnType` or `IntegralValueOutOfRange`, which have no source). It
fails at column 2 when the first two are read and column 2 is missing, is neither `NULL` nor text,
or is text that is not valid UTF-8; when column 2 is not text, the root cause of `x` is of class
`other`; for text that is not UTF-8 the error is `FromSqlConversionFailure`, which wraps the
`Utf8Error`, and its root cause is not stated.
Hypotheses: `RowGetSpec`; the assumption about `FromSql` of `i32`. Only when column 0 is read
(an integer in the range of `i32`) and the row has a column 1: the assumption about `FromSql` of
`i64`; and only when column 1 is read too (an integer) and the row has a column 2: the assumption
about `FromSql` of `Option<String>`. `Row::get` checks the index before it calls the conversion,
so a row without that column gives `InvalidColumnIndex` and needs no assumption about the
conversion; the query of `load_key_descriptor` always selects three columns. The name of a column
that the reader reaches and whose value the target type rejects as `InvalidType` is valid UTF-8.
Intent: the code database.rs:3040-3047 and the (disabled) test `test_load_key_descriptor`
(database/tests.rs:2830-2843), which expects the domain, namespace and alias of the stored key.
Intent: the code database.rs:3040-3042 (`Domain(row.get(0)?)` is read first), and the code
database.rs:1824-1832 with the test `test_rebind_alias` (database/tests.rs:275-280): the row of an
unbound key stays in the table with a `NULL` domain and namespace.
Intent: the code database.rs:3040-3043 (`row.get(1)?` after the domain), and the code
database.rs:1824-1832 with the test `test_rebind_alias` (database/tests.rs:275-280) for a `NULL`
namespace.
Intent: the code database.rs:3040-3045 (`alias: row.get(2)?` after the domain and the namespace). -/
@[step]
theorem call_once_spec (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row) (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (h32 : ExternalsMore.I32FromSqlSpec vref fsk)
    (h64 : ∀ v0 (i : Std.I64) v1, cell row 0#usize = some v0 → vref v0 = .integer i →
      Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max → cell row 1#usize = some v1 →
      ExternalsMore.I64FromSqlSpec vref fsk)
    (hos : ∀ v0 (i : Std.I64) v1 (n : Std.I64) v2, cell row 0#usize = some v0 →
      vref v0 = .integer i → Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max →
      cell row 1#usize = some v1 → vref v1 = .integer n → cell row 2#usize = some v2 →
      ExternalsMore.OptionStringFromSqlSpec vref fsk)
    (hname0 : ∀ v, cell row 0#usize = some v → (¬ ∃ i, vref v = .integer i) →
      ExternalsMore.Utf8Ok (colName row 0#usize))
    (hname1 : ∀ v0 (i : Std.I64) v, cell row 0#usize = some v0 → vref v0 = .integer i →
      Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max → cell row 1#usize = some v →
      (¬ ∃ n, vref v = .integer n) → ExternalsMore.Utf8Ok (colName row 1#usize))
    (hname2 : ∀ v0 (i : Std.I64) v1 (n : Std.I64) v, cell row 0#usize = some v0 →
      vref v0 = .integer i → Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max →
      cell row 1#usize = some v1 → vref v1 = .integer n → cell row 2#usize = some v →
      vref v ≠ .null → (¬ ∃ bs, vref v = .text bs) →
      ExternalsMore.Utf8Ok (colName row 2#usize)) :
    call_once () row ⦃ (result : core.result.Result KeyDesc rusqlite.error.Error) =>
      match result with
      | .Ok k => ∃ v0 i v1 v2, cell row 0#usize = some v0 ∧ vref v0 = .integer i ∧
          (Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max) ∧ cell row 1#usize = some v1 ∧
          vref v1 = .integer k.nspace ∧ cell row 2#usize = some v2 ∧
          (vref v2 = .null ∨ ∃ s, vref v2 = .text (ExternalsMore.utf8Bytes s)) ∧
          (vref v2 = .null → k.alias = none) ∧
          (∀ s, vref v2 = .text (ExternalsMore.utf8Bytes s) → k.alias = some s) ∧
          k.domain.val = i.val ∧ k.blob = none
      | .Err x => (∀ noRows, DescriptorRowGetSpec noRows → x ≠ noRows) ∧
          (((∀ v0, cell row 0#usize = some v0 → ∀ i : Std.I64, vref v0 = .integer i →
              ¬ (Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max)) ∧
            rootSql x = ErrRoot.other) ∨
          (∃ v0 i, cell row 0#usize = some v0 ∧ vref v0 = .integer i ∧
            (Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max) ∧
            (∀ v1, cell row 1#usize = some v1 → ∀ n : Std.I64, vref v1 ≠ .integer n) ∧
            rootSql x = ErrRoot.other) ∨
          (∃ v0 i v1 n, cell row 0#usize = some v0 ∧
            vref v0 = .integer i ∧ (Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max) ∧
            cell row 1#usize = some v1 ∧ vref v1 = .integer n ∧
            (∀ v2, cell row 2#usize = some v2 → vref v2 ≠ .null ∧
              ∀ s, vref v2 ≠ .text (ExternalsMore.utf8Bytes s)) ∧
            ((¬ ∃ v bs, cell row 2#usize = some v ∧ vref v = .text bs) →
              rootSql x = ErrRoot.other))) ⦄ := by
  sorry

end keystore2.database.KeystoreDB.load_key_descriptor.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared0RowResultKeyDescriptorError

namespace keystore2.database.KeystoreDB.load_key_descriptor.closure.Insts.CoreOpsFunctionFnTupleShared1TransactionResultPairBoolOptionKeyDescriptorError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)
open I64.Insts renaming RusqliteTypesTo_sqlToSql → i64ToSql
open database.KeystoreDB.load_key_descriptor.closure.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultKeyDescriptorError → descriptorRow

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::load_key_descriptor::{impl core::ops::function::Fn<(&'_1 rusqlite::transaction::Transaction<'_2>,), core::result::Result<(bool, core::option::Option<android_system_keystore2::aidl::android::system::keystore2::KeyDescriptor::KeyDescriptor>), anyhow::Error>> for keystore2::database::{keystore2::database::KeystoreDB}::load_key_descriptor::{closure}<'_0>}::call`**

boundary(rusqlite::Connection::query_row): `foundS` observes one SQLite lookup on `conn tx`.
The query selects `domain`, `namespace` and `alias` from `persistent.keyentry` by `key_id`. The
table contents are outside the model.
conditional: the transaction closure of `load_key_descriptor` asks for no garbage collection on
every `Ok`. When the query for the key entry `key_id` gives a first row on which the row reader
returns `Ok k`, it returns `Ok (false, some k)`: the descriptor. When the query gives no row, it
returns `Ok (false, none)`: no descriptor. When the row reader returns an error `x` on the first
row (a domain or namespace that is `NULL` or out of range, as in the row of a key that was unbound
and not yet collected, or an alias that is not UTF-8), it returns an `Err e` whose root cause is
the root cause of `x`: the error is not turned into `Ok None`; with the spec theorem of the row
reader, a `NULL` domain, or a `NULL` namespace after a domain in the range of `i32`, gives an error
of class `other`, and with `load_key_descriptor_transaction` the error is the result of the
method. When SQLite gives an error `x` other than `QueryReturnedNoRows` for the query, it returns
an `Err e` whose root cause is the root cause of `x` (`rootSql x`).
Hypotheses: `TxDerefSpec conn`; `QueryRowSpec`, and `conn tx` is a connection of keystore2
(`KeystoreConn stock`); `OptionalSpec`; the `context` assumption for a `rusqlite` error; for the
query `SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;` with the parameter
`key_id` on `conn tx`, the work of `query_row` outside the row reader returns (`foundS` is not
`none`). Only when SQLite gives a row: the reader returns on it, and the cause chain of an error
`x` that it returns can be walked (`walksSql x`); only when the reader returns an error: `Row::get`
never returns `QueryReturnedNoRows` (`DescriptorRowGetSpec`), so neither does the reader. Only when
SQLite gives an error `x`: `x` is not `noRows`, and its cause chain can be walked.
message text not specified (idealisation I6)
Intent: doc comment database.rs:3032 ("Load descriptor of a key by key id") and the test
`test_load_key_descriptor` (database/tests.rs:2830-2843).
Intent: the test `test_load_key_descriptor` (database/tests.rs:2841: `None` for an id with no key)
and `optional` (database.rs:3049).
Intent: database.rs:3049-3050 (`optional` keeps every other error, and the context is added).
Intent: the code database.rs:3040-3050 (each `row.get(..)?` of the reader returns its error, and
`optional` turns only `QueryReturnedNoRows` into `None`) and rusqlite 0.32.1 `src/row.rs:285-302`
(the errors of `Row::get`).
Intent: the code database.rs:3036-3050 (the query selects the row by id with no state filter, and
`optional` turns only `QueryReturnedNoRows` into `None`), the code database.rs:1824-1832 and the
test `test_rebind_alias` (database/tests.rs:275-280: the unbound row stays with a `NULL` domain and
namespace); the caller security_level.rs:370-378 logs a failure when no descriptor is returned. -/
@[step]
theorem call_spec (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (hopt : OptionalSpec noRows)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteStrCtxSpec walksSql rootSql root (Option KeyDesc))
    (hfound : foundS (conn tx)
      (toStr "SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;")
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) ≠ none)
    (hrow : ∀ row, foundS (conn tx)
        (toStr "SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;")
        (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some (.row row) →
      descriptorRow.call_once () row ⦃ (r : core.result.Result KeyDesc rusqlite.error.Error) =>
        ∀ x, r = .Err x → walksSql x ⦄)
    (hnr : ∀ row x, foundS (conn tx)
        (toStr "SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;")
        (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some (.row row) →
      descriptorRow.call_once () row = ok (.Err x) → DescriptorRowGetSpec noRows)
    (hfail : ∀ x, foundS (conn tx)
        (toStr "SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;")
        (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some (.failed x) →
      x ≠ noRows ∧ walksSql x) :
    call key_id tx ⦃ (result : core.result.Result (Bool × Option KeyDesc) anyhow.Error) =>
      match result with
      | .Ok (gc, d) => gc = false ∧
          ((∃ row k, foundS (conn tx)
              (toStr "SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;")
              (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) =
              some (.row row) ∧
            descriptorRow.call_once () row = ok (.Ok k) ∧ d = some k) ∨
          (foundS (conn tx)
              (toStr "SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;")
              (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some .noRow ∧
            d = none))
      | .Err e =>
          (∃ row x, foundS (conn tx)
              (toStr "SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;")
              (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) =
              some (.row row) ∧
            descriptorRow.call_once () row = ok (.Err x) ∧ root e = rootSql x) ∨
          (∃ x, foundS (conn tx)
              (toStr "SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;")
              (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) =
              some (.failed x) ∧
            root e = rootSql x) ⦄ := by
  sorry

end keystore2.database.KeystoreDB.load_key_descriptor.closure.Insts.CoreOpsFunctionFnTupleShared1TransactionResultPairBoolOptionKeyDescriptorError

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.Permission (KeyDesc)
open I64.Insts renaming RusqliteTypesTo_sqlToSql → i64ToSql
open database.KeystoreDB.load_key_descriptor.closure.Insts renaming
  CoreOpsFunctionFnTupleShared1TransactionResultPairBoolOptionKeyDescriptorError → descriptorFn
open database.KeystoreDB.load_key_descriptor.closure.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultKeyDescriptorError → descriptorRow

/-- dropped effect: the rollback of the transaction when it is dropped after a closure error or a
failed commit; the model does not represent the drop (idealisation I1).
conditional: `load_key_descriptor` runs its closure in a deferred transaction. When the first
attempt of `with_transaction` returns and is final with the result `r0` (`TxFirstAttempt`) and the
method returns `r1`, `r1` is `r0` with context messages added to an error (`ContextOutcome`). The
database returned keeps the `gc` and `perboot` of `self` (`DbFrame`); its connection is SQLite state
that the model does not represent. Hypotheses: `watch` returns, and so does the drop of its watch
point when the method returns (`WatchDropReturns drops w`); the contract for `with_transaction`, and
the connection of `self` is one of keystore2 (`KeystoreConn stock`); the first attempt with the
closure on `key_id`, the deferred behaviour and the observations `begin`, `commit` (after the
closure) and `drops` (no watch point is armed for the deferred behaviour); the method returns `r1`
(the contract for `with_transaction` is stated on its returning path); `format` and
`from_str_nonconst` do not panic. If this call to `with_transaction` returns an error, its cause
chain is stable and
terminates, and the outer String context preserves its root. With the statements
about the closure, `r0` is `Ok (some k)`, `Ok none`, or an error.
Intent: doc comment database.rs:3032, the struct database.rs:823-827 (no method assigns `gc` or
`perboot`) and the test `test_load_key_descriptor` (database/tests.rs:2830-2843). -/
theorem load_key_descriptor_transaction (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key_id : Std.I64)
    (w : Option watchdog_rs.WatchPoint)
    (r0 : core.result.Result (Option KeyDesc) anyhow.Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_descriptor") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (hfirst : TxFirstAttempt walks code begin commit drops descriptorFn key_id
      self database.TransactionBehavior.Deferred r0)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root (Option KeyDesc))
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction descriptorFn self .Deferred key_id =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result (Option KeyDesc) anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.load_key_descriptor self key_id = ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1 := by
  sorry

end Keystore2Verify.DatabaseKeystoreDb
