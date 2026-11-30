import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.Permission
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Specs.Defs.Database

/-! # Definitions for the statements about `KeystoreDB` (second half of `database.rs`)

The context assumptions at the `context` calls of these methods, assumptions about external
functions (`query_row`, `optional`), the unproved assumptions about the keystore2 code that the
translation keeps opaque (`with_transaction`, `is_locked_error`, `load_key_entry_internal`,
`do_table_size_query`, `load_blob_components` and the per-boot `find_auth_token_entry`), and the
table names that `get_storage_stat` asks for. Nothing here is an axiom.

The methods reach SQLite only through `rusqlite` functions and through `KeystoreDB` helpers that the
translation could not extract. The rows and the table state of SQLite are not modelled: a statement
observes what a query gives through a parameter (one read per statement), or pins the outcome of a
call as a hypothesis and says so with a `boundary(g):` label. -/

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open alloc.string.String.Insts renaming CoreFmtDisplay → StringDisplay
open alloc.string.String.Insts renaming CoreFmtDebug → StringDebug
open error.Error.Insts renaming CoreErrorError → KsErrorError
open rusqlite.error.Error.Insts renaming CoreErrorError → RusqliteErrorError
open anyhow.context.ext.StdError renaming Blanket → StdBlanket
open core.result.Result.Insts.AnyhowContext
open Keystore2Verify.Externals
open anyhow.error.Error renaming msg → errorMsg
open std.path.Path renaming to_path_buf → pathToPathBuf
open std.path.Path renaming to_string_lossy → pathToStringLossy
open std.path.PathBuf renaming push → pathBufPush
open std.path.PathBuf.Insts.CoreOpsDerefDerefPath renaming deref → pathBufDeref
open alloc.borrow.Cow.Insts.CoreOpsDerefDeref renaming deref → cowDeref
open Str.Insts.AllocBorrowToOwnedString renaming to_owned → strToOwned
open alloc.string.String renaming push_str → stringPushStr

/-! ## The `context` calls with a standard error type

`Externals.lean` has the assumption for a call on an `anyhow::Error` (`AnyCtxLaw`). The two other
kinds of call in these methods start from a keystore2 error or from a `rusqlite` error. -/

/-- A call `Err(keystore2_error).context(s)` with a `String` message, on a result that holds a
`T`. The root cause of the new error is the keystore2 error. -/
abbrev KsErrCtxLaw (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ResultContextLaw (fun x => ErrRoot.ks x) root
    (context (T := T) (StdBlanket KsErrorError) StringDisplay)

/-- A call `r.context(s)` with a `String` message, on a result that holds a `rusqlite::Error` and
a `T`. `rootSql` classifies the root cause of a `rusqlite` error. The root cause of the new error is
the root cause of the `rusqlite` error, whatever error it wraps. -/
abbrev RusqliteCtxLaw (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (T : Type) : Prop :=
  ResultContextLaw rootSql root
    (context (T := T) (StdBlanket RusqliteErrorError) StringDisplay)

/-- What a `.context(..)` call does to a result `r` of type `Result<T, anyhow::Error>`: an `Ok`
stays the same `Ok`, and an `Err` becomes an `Err` with the same root cause. `r1` is the result
after the call. -/
def ContextOutcome {T : Type} (root : anyhow.Error → ErrRoot)
    (r r1 : core.result.Result T anyhow.Error) : Prop :=
  (∀ x, r = .Ok x → r1 = .Ok x) ∧
  (∀ e, r = .Err e → ∃ e', r1 = .Err e' ∧ root e' = root e)

/-! ## New assumptions about external functions -/

/-- `str::to_owned`: the shared assumption about this external function,
`ExternalsMore.StrToOwnedSpec`.
Domain: every `&str`; call sites: database.rs:1177, 2488, 3128. -/
abbrev StrToOwnedSpec : Prop := ExternalsMore.StrToOwnedSpec

/-- `String::push_str`: the shared assumption about this external function,
`ExternalsMore.StringPushStrSpec`.
Domain: every `String` and `&str`; call sites: database.rs:1178, 2488, 3128. -/
abbrev StringPushStrSpec : Prop := ExternalsMore.StringPushStrSpec

/-- Assumption about an external function: `anyhow::Error::msg` at the type `String` (register
record `ks2-ext-anyhow-error-error-msg`).
`msg s` never panics. The error it returns has a root cause that is a plain message, which is of
class `other` for the classifier `root`. Nothing is said about the message text.
Idealisation: allocation never fails. -/
def AnyhowErrorMsgSpec (root : anyhow.Error → ErrRoot) : Prop :=
  ∀ s : String, ∃ e, errorMsg StringDisplay StringDebug s = ok e ∧
    root e = ErrRoot.other

/-! ## Blobs -/

/-- The result of `load_blob_components`: whether the entry has a key blob, the key blob with its
metadata, the certificate, and the certificate chain. -/
abbrev BlobComponents : Type :=
  Bool × Option (alloc.vec.Vec Std.U8 × database.BlobMetaData) × Option (alloc.vec.Vec Std.U8) ×
    Option (alloc.vec.Vec Std.U8)

/-! ## Storage types -/

/-- The table or index that `get_storage_stat` asks about for the storage type with the number
`n` (the AIDL values of `Storage`). `none` for `DATABASE` (15), `AUTH_TOKEN` (11) and every number
that is not a supported storage type. -/
def storageTableName : Int → Option Str
  | 1 => some (toStr "keyentry")
  | 2 => some (toStr "keyentry_id_index")
  | 3 => some (toStr "keyentry_domain_namespace_index")
  | 4 => some (toStr "blobentry")
  | 5 => some (toStr "blobentry_keyentryid_index")
  | 6 => some (toStr "keyparameter")
  | 7 => some (toStr "keyparameter_keyentryid_index")
  | 8 => some (toStr "keymetadata")
  | 9 => some (toStr "keymetadata_keyentryid_index")
  | 10 => some (toStr "grant")
  | 12 => some (toStr "blobmetadata")
  | 13 => some (toStr "blobmetadata_blobentryid_index")
  | _ => none

/-- The number of `Storage::DATABASE`. -/
def storageDatabase : Int := 15

/-- The number of `Storage::AUTH_TOKEN`. -/
def storageAuthToken : Int := 11

/-! ## `context` with a `&str` message -/

/-- A call `r.context("..")` with a `&str` message, on a result that holds a `rusqlite` error and a
`T`. `rootSql` classifies the root cause of a `rusqlite` error. The root cause of the new error is
the root cause of the `rusqlite` error.
Domain: every `rusqlite` error; call sites: database.rs:3050 (the transaction closure of
`load_key_descriptor`, at `T = Option<KeyDescriptor>`). -/
abbrev RusqliteStrCtxLaw (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (T : Type) : Prop :=
  ResultContextLaw rootSql root
    (context (T := T) (StdBlanket RusqliteErrorError)
      (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay))

/-- A call `r.context("..")` with a `&str` message, on a result that holds a `DateTimeError` and a
`DateTime`. `rootDt` classifies the root cause of a `DateTimeError`.
Domain: every `DateTimeError`; call sites: database.rs:2046 (the transaction closure of
`store_new_certificate`). -/
abbrev DateTimeStrCtxLaw (rootDt : database.DateTimeError → ErrRoot)
    (root : anyhow.Error → ErrRoot) : Prop :=
  ResultContextLaw rootDt root
    (context (T := database.DateTime)
      (StdBlanket database.DateTimeError.Insts.CoreErrorError)
      (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay))

/-! ## SQL texts built at run time -/

/-- The SQL text that `delete_received_grants` builds (database.rs:2488, translation patch `04`):
`DELETE FROM persistent.grant WHERE cast ( (grantee/{AID_USER_OFFSET}) as int) = ?;` with the
decimal value of `AID_USER_OFFSET` (100000). It selects the grants whose grantee uid belongs to the
user bound to `?`. -/
def deleteGrantsSql : String :=
  "DELETE FROM persistent.grant WHERE cast ( (grantee/100000) as int) = ?;"

/-- The SQL text that `pragma` builds (database.rs:3128, translation patch
`05`): `PRAGMA persistent.{name}`, for the name `nm`. -/
def pragmaSql (nm : String) : String := "PRAGMA persistent." ++ nm

/-! ## `query_row` and `optional`

The translation keeps `Connection::query_row` opaque. A statement observes what SQLite gives for a
query through `found`: an error before the row reader runs, no row, or the first row. This is one
read per statement; the rows and the table state are not modelled. -/

/-- What SQLite gives for the query of one `query_row` call, before the row reader runs: an error
`x` (the SQL text does not prepare, has a tail, the parameters do not bind, or the first step
fails), no row, or the first row `r`. -/
inductive QueryRowOutcome (Rw Er : Type) where
  /-- An error before a row is read. -/
  | failed (x : Er)
  /-- The query gives no row. -/
  | noRow
  /-- The first row of the query. -/
  | row (r : Rw)

/-- What SQLite gives for a query of keystore2, at `rusqlite`'s row and error types. -/
abbrev RowOutcome : Type := QueryRowOutcome rusqlite.row.Row rusqlite.error.Error

/-- The parameters of a query given as a slice (`params![..]`). -/
abbrev SqlParams : Type 1 := Slice (Dyn (fun (_dyn : Type) => rusqlite.types.to_sql.ToSql _dyn))

/-- The shape of an assumption about `query_row`, over the row reader instance `inst`, the
observation `found` of what SQLite gives for a connection, a query text and its parameters, and the
error `noRows` (`QueryReturnedNoRows`):
* for a first row `r`, the call runs the reader once on `r` and returns what it returns: its value,
  its error, or its failure;
* for an error `x` the call returns `Err x`, and for no row it returns `Err noRows`. The reader is
  not called and is dropped, so these two cases are stated only for a reader type in `DropSafe`.
Idealisation: allocation never fails; an external read is a function of its arguments.
Domain: every connection, query and parameters, the two cases without a row at reader types in
`DropSafe`; call sites: database.rs:2525-2529, 3037-3048, 3128 (through `QueryRowSpec`). -/
def QueryRowAssumption {C F Rw T Er : Type} {P : Type _}
    (inst : core.ops.function.FnOnce F Rw (core.result.Result T Er))
    (found : C → Str → P → QueryRowOutcome Rw Er) (noRows : Er)
    (query_row : C → Str → P → F → Result (core.result.Result T Er)) : Prop :=
  ∀ c sql p f,
    (∀ r, found c sql p = .row r → query_row c sql p f = inst.call_once f r) ∧
    (ExternalsMore.DropSafe F → ∀ x, found c sql p = .failed x →
      query_row c sql p f = ok (.Err x)) ∧
    (ExternalsMore.DropSafe F → found c sql p = .noRow →
      query_row c sql p f = ok (.Err noRows))

open database.KeystoreDB.get_key_km_uuid.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultUuidError → kmUuidRow
open database.KeystoreDB.load_key_descriptor.closure.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultKeyDescriptorError → descriptorRow
open database.KeystoreDB.pragma.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultTError → pragmaRow

/-- Assumption about an external function: `rusqlite::Connection::query_row` (record
`ks2-ext-rusqlite-connection-query-row`) at the four row readers that keystore2 passes to it, with
the observations `foundS` (queries with a slice of parameters) and `foundU` (queries with no
parameters) and the error `noRows`. The conjuncts are `QueryRowAssumption` at the extracted symbol
and the reader of `get_key_km_uuid` (a `Uuid` from column 0), of `load_key_descriptor` (a
`KeyDescriptor` from columns 0 to 2) and of `pragma` at `i32` and at `String` (column 0), the two
types that the callers of `pragma` read (maintenance.rs:486, 492). The error `noRows` has no source,
so it is its own root cause, of class `other` for `rootSql`. Source: rusqlite 0.32.1,
`src/lib.rs:696-704` (`prepare`, `check_no_tail`, then `Statement::query_row`),
`src/statement.rs:373-380` (`query`, then `get_expected_row().and_then(f)`: the reader runs once, on
the first row, and its result is returned), `src/row.rs:101-106` (`QueryReturnedNoRows` when the
query gives no row), and `src/error.rs`, `Error::source` (`None` for `QueryReturnedNoRows`).
Idealisation: allocation never fails; an external read is a function of its arguments.
Domain: those four readers, each a closure that captures nothing; call sites: database.rs:2525-2529
(`get_key_km_uuid`), 3037-3048 (`load_key_descriptor`), 3128 (`pragma`). -/
def QueryRowSpec (foundS : rusqlite.Connection → Str → SqlParams → RowOutcome)
    (foundU : rusqlite.Connection → Str → RowOutcome) (noRows : rusqlite.error.Error)
    (rootSql : rusqlite.error.Error → ErrRoot) : Prop :=
  rootSql noRows = ErrRoot.other ∧
  QueryRowAssumption kmUuidRow foundS noRows
    (rusqlite.Connection.query_row Shared0SliceShared1P.Insts.RusqliteParamsParams kmUuidRow) ∧
  QueryRowAssumption descriptorRow foundS noRows
    (rusqlite.Connection.query_row Shared0SliceShared1P.Insts.RusqliteParamsParams descriptorRow) ∧
  QueryRowAssumption (pragmaRow I32.Insts.RusqliteTypesFrom_sqlFromSql)
    (fun c sql (_ : Unit) => foundU c sql) noRows
    (rusqlite.Connection.query_row Tuple.Insts.RusqliteParamsParams
      (pragmaRow I32.Insts.RusqliteTypesFrom_sqlFromSql)) ∧
  QueryRowAssumption (pragmaRow alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql)
    (fun c sql (_ : Unit) => foundU c sql) noRows
    (rusqlite.Connection.query_row Tuple.Insts.RusqliteParamsParams
      (pragmaRow alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql))

/-- The shape of an assumption about `OptionalExtension::optional`, over the error `noRows`: `Ok v`
becomes `Ok (Some v)`, the error `noRows` becomes `Ok None`, and any other error stays the same
error. It never panics.
Domain: every result; call sites: database.rs:3049 (through `OptionalSpec`). -/
def OptionalAssumption {T Er : Type} (noRows : Er)
    (optional : core.result.Result T Er → Result (core.result.Result (Option T) Er)) : Prop :=
  (∀ v, optional (.Ok v) = ok (.Ok (some v))) ∧ optional (.Err noRows) = ok (.Ok none) ∧
  (∀ e, e ≠ noRows → optional (.Err e) = ok (.Err e))

/-- Assumption about an external function: `rusqlite::OptionalExtension::optional` (record
`ks2-ext-core-result-resultterror-insts-rusqliteoptionalextension-optional`) at `KeyDescriptor`,
the one type keystore2 uses it at, with the error `noRows` (`QueryReturnedNoRows`). It is
`OptionalAssumption` at the extracted symbol. Source: rusqlite 0.32.1, `src/lib.rs:283-291`.
Domain: results of `query_row` at `KeyDescriptor`; call sites: database.rs:3049
(`load_key_descriptor`). -/
def OptionalSpec (noRows : rusqlite.error.Error) : Prop :=
  OptionalAssumption noRows
    (core.result.ResultTError.Insts.RusqliteOptionalExtension.optional
      (T := Keystore2Verify.Permission.KeyDesc))

/-! ## Retries and transactions

`with_transaction`, `is_locked_error` and `load_key_entry_internal` are keystore2 code that the
translation keeps opaque. A retry loop of `KeystoreDB` (`with_transaction`, `load_key_entry`) asks
`is_locked_error` whether an error is an SQLite busy or locked error and runs another attempt if it
is. A statement observes an error through `walks` (the walk of its cause chain, from the error to its
last `source`, returns normally in finitely many steps) and `code` (what the root cause is for
`is_locked_error`). As SQLite is not modelled, an attempt that hits a busy or locked error would hit
it again: the statements cover runs whose first attempt is final, and a step of the loop of
`load_key_entry` on its own. -/

/-- The root cause of an error as `is_locked_error` sees it: an SQLite error (`rusqlite::ffi::Error`)
with the code `DatabaseBusy`, `DatabaseLocked` or another code, or an error that is not an SQLite
error. -/
inductive SqliteRootCode where
  /-- `rusqlite::ffi::Error` with `ErrorCode::DatabaseBusy`. -/
  | busy
  /-- `rusqlite::ffi::Error` with `ErrorCode::DatabaseLocked`. -/
  | locked
  /-- `rusqlite::ffi::Error` with another code. -/
  | otherCode
  /-- A root cause of another type. -/
  | notSqlite

/-- `true` for the two codes on which keystore2 retries. -/
def SqliteRootCode.isBusyOrLocked : SqliteRootCode → Bool
  | .busy => true
  | .locked => true
  | _ => false

/-- The error `e` ends an attempt of a retry loop: the walk of its cause chain returns, and its root
cause is not an SQLite busy or locked error. -/
def FinalError (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (e : anyhow.Error) : Prop :=
  walks e ∧ (code e).isBusyOrLocked = false

/-- Unproved assumption about keystore2 code: `KeystoreDB::is_locked_error` (database.rs:1619-1625),
over the function `isLocked` and the observations `walks` and `code`. For an error whose cause
chain can be walked, the call never panics and returns `true` exactly when the root cause is an
SQLite busy or locked error.
Intent: the doc comment of `with_transaction` (database.rs:1576-1578: "retried if DatabaseBusy or
DatabaseLocked is encountered") and the test `test_database_busy_error_code`
(database/tests.rs:1311), which reads the code `DatabaseBusy` at the root cause of a failed begin.
Domain: errors whose cause chain can be walked (`walks`); call sites: database.rs:1600, 2364
(through `IsLockedErrorContract`). -/
def IsLockedErrorAssumption (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (isLocked : anyhow.Error → Result Bool) : Prop :=
  ∀ e, walks e → isLocked e = ok (code e).isBusyOrLocked

/-- Unproved assumption about keystore2 code: `KeystoreDB::is_locked_error` (record
`ks2-ext-database-keystoredb-is-locked-error`), the contract `IsLockedErrorAssumption` at the opaque
function. Rust: `matches!` on `e.root_cause().downcast_ref::<rusqlite::ffi::Error>()` with the codes
`DatabaseBusy` and `DatabaseLocked`; `root_cause` (anyhow 1.0.102) walks `source` to the end.
Intent: database.rs:1576-1578 and the test `test_database_busy_error_code`
(database/tests.rs:1311).
Domain: errors whose cause chain can be walked; call sites: database.rs:1600 (`with_transaction`),
2364 (`load_key_entry`). -/
def IsLockedErrorContract (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode) :
    Prop :=
  IsLockedErrorAssumption walks code database.KeystoreDB.is_locked_error

/-- The name of a transaction behaviour (database.rs:120-125): none for `Deferred`, the given name
for `Immediate`. -/
def txName : database.TransactionBehavior → Option Str
  | .Deferred => none
  | .Immediate s => some s

/-- The watch point that `with_transaction` arms before it calls the closure (database.rs:1590,
`name.map(wd::watch)`) returns: for a named behaviour, `watch` on the name returns. -/
def TxWatchReturns (b : database.TransactionBehavior) : Prop :=
  ∀ n, txName b = some n → ∃ w, watchdog_helper.watchdog.watch n = ok w

/-- The notification of the garbage collector at the end of `with_transaction` (database.rs:1609-1616)
returns: it is sent only when the flag `g` that the closure returned is `true` and a collector is
configured. -/
def GcNotifyReturns (self : database.KeystoreDB) (g : Bool) : Prop :=
  g = true → ∀ a, self.gc = some a →
    ∃ gv, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global a = ok gv ∧
      gc.Gc.notify_gc gv = ok ()

/-- The first attempt of `with_transaction` returns and is final, and `r0` is its result before
`with_transaction` adds its last context. The observations are `begin` (the outcome of starting
the transaction with `transaction_with_behavior`, with its context) and `commit` (the outcome of
`commit`, with its context); `call` is the closure. The cases:
* starting the transaction fails with a final error `e`: `r0 = Err e`, and the closure is not called;
* it starts the transaction `tx`, the watch point returns, and the closure, called once on `tx`,
  returns a final error `e`: `r0 = Err e` (the transaction is dropped, which rolls it back);
* the closure returns `Ok (g, v)` and the commit fails with a final error `e`: `r0 = Err e`;
* the closure returns `Ok (g, v)`, the commit succeeds and the notification of the garbage
  collector returns: `r0 = Ok v`. -/
def TxFirstAttempt {T : Type} (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : rusqlite.transaction.Transaction → core.result.Result Unit anyhow.Error)
    (call : rusqlite.transaction.Transaction → Result (core.result.Result (Bool × T) anyhow.Error))
    (self : database.KeystoreDB) (b : database.TransactionBehavior)
    (r0 : core.result.Result T anyhow.Error) : Prop :=
  (∃ e, begin self b = .Err e ∧ FinalError walks code e ∧ r0 = .Err e) ∨
  (∃ tx, begin self b = .Ok tx ∧ TxWatchReturns b ∧
    ((∃ e, call tx = ok (.Err e) ∧ FinalError walks code e ∧ r0 = .Err e) ∨
     (∃ g v, call tx = ok (.Ok (g, v)) ∧
       ((∃ e, commit tx = .Err e ∧ FinalError walks code e ∧ r0 = .Err e) ∨
        (commit tx = .Ok () ∧ GcNotifyReturns self g ∧ r0 = .Ok v)))))

/-- Unproved assumption about keystore2 code: `KeystoreDB::with_transaction` (database.rs:1576-1617),
the invocation contract over the closure instance `inst`, the observations `walks`, `code`, `begin`
and `commit`, the root classifier `root` and the function `wt`. For a closure type in `DropSafe`:
* when the first attempt returns and is final with the result `r0` (`TxFirstAttempt`), the call
  returns `r0` with a context added to an error (`ContextOutcome`): the closure ran at most once,
  only after the transaction started, an error of the closure or of the commit is returned, and the
  value of the closure is returned only after the commit succeeded;
* when the transaction starts, the watch point returns and the closure fails (panics), the call
  fails in the same way.
An attempt that ends in a busy or locked error starts another attempt, which can run the closure
again on a new transaction; nothing is stated about it, as SQLite is not modelled. The database
returned is not stated. Not modelled: the committed or rolled back SQLite state and the effect of
the notification of the garbage collector.
Intent: the doc comment database.rs:1576-1578 ("The transaction is committed only if f returns Ok
and retried if DatabaseBusy or DatabaseLocked is encountered") and the callers' tests
(`test_insert_and_load_full_keyentry_domain_app`, database/tests.rs:508;
`test_insert_and_load_certificate_entry_domain_app`, database/tests.rs:565).
Domain: closure types in `DropSafe`, first attempts that are final; call sites: database.rs:1690,
1952, 2031, 2508, 3036 (through `WithTransactionContract`). -/
def WithTransactionAssumption {T F : Type}
    (inst : core.ops.function.Fn F rusqlite.transaction.Transaction
      (core.result.Result (Bool × T) anyhow.Error))
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : rusqlite.transaction.Transaction → core.result.Result Unit anyhow.Error)
    (root : anyhow.Error → ErrRoot)
    (wt : database.KeystoreDB → database.TransactionBehavior → F →
      Result ((core.result.Result T anyhow.Error) × database.KeystoreDB)) : Prop :=
  ∀ self b f, ExternalsMore.DropSafe F →
    (∀ r0, TxFirstAttempt walks code begin commit (inst.call f) self b r0 →
      ∃ r self1, wt self b f = ok (r, self1) ∧ ContextOutcome root r0 r) ∧
    (∀ tx err, begin self b = .Ok tx → TxWatchReturns b → inst.call f tx = fail err →
      wt self b f = fail err)

open database.KeystoreDB.set_deleted_blob.closure.Insts renaming
  CoreOpsFunctionFnTupleShared2TransactionResultPairBoolTupleError → deletedBlobFn
open database.KeystoreDB.store_new_key.closure.Insts renaming
  CoreOpsFunctionFnTupleShared10TransactionResultPairBoolKeyIdGuardError → newKeyFn
open database.KeystoreDB.store_new_certificate.closure.Insts renaming
  CoreOpsFunctionFnTupleShared6TransactionResultPairBoolKeyIdGuardError → newCertFn
open database.KeystoreDB.unbind_key.closure.Insts renaming
  CoreOpsFunctionFnTupleShared4TransactionResultPairBoolTupleError → unbindFn
open database.KeystoreDB.load_key_descriptor.closure.Insts renaming
  CoreOpsFunctionFnTupleShared1TransactionResultPairBoolOptionKeyDescriptorError → descriptorFn

/-- Unproved assumption about keystore2 code: `KeystoreDB::with_transaction` (record
`ks2-ext-database-keystoredb-with-transaction`), the contract `WithTransactionAssumption` at the
opaque function and the five transaction closures that keystore2 passes to it: those of
`set_deleted_blob`, `store_new_key`, `store_new_certificate`, `load_key_descriptor`, and
`unbind_key` at a permission callback that captures nothing (type `Unit`, as at service.rs:355),
the one callback type at which its closure is in `DropSafe`. Rust: a `loop` that starts a
transaction, arms the watch point, calls `f(&tx)`, commits, and on an error asks `is_locked_error`,
then sleeps and retries or returns the error with a context; on success it notifies the collector
when the flag is `true` and returns the value.
Intent: database.rs:1576-1578 and the tests of the callers (database/tests.rs:508, 565).
Domain: those five closures (`unbind_key` with a callback that captures nothing), first attempts
that are final; call sites: database.rs:1690 (`set_deleted_blob`), 1952 (`store_new_key`), 2031
(`store_new_certificate`), 2508 (`unbind_key`), 3036 (`load_key_descriptor`). -/
def WithTransactionContract (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : rusqlite.transaction.Transaction → core.result.Result Unit anyhow.Error)
    (root : anyhow.Error → ErrRoot) : Prop :=
  WithTransactionAssumption deletedBlobFn walks code begin commit root
    (database.KeystoreDB.with_transaction deletedBlobFn) ∧
  WithTransactionAssumption newKeyFn walks code begin commit root
    (database.KeystoreDB.with_transaction newKeyFn) ∧
  WithTransactionAssumption newCertFn walks code begin commit root
    (database.KeystoreDB.with_transaction newCertFn) ∧
  WithTransactionAssumption descriptorFn walks code begin commit root
    (database.KeystoreDB.with_transaction descriptorFn) ∧
  ∀ (inst : core.ops.function.Fn Unit
      (Keystore2Verify.Permission.KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error)),
    WithTransactionAssumption (unbindFn inst) walks code begin commit root
      (database.KeystoreDB.with_transaction (unbindFn inst))

/-! ## Loading a key entry -/

/-- Unproved assumption about keystore2 code: `KeystoreDB::load_key_entry_internal`
(database.rs:2375-2455), over the permission callback instance `inst`, the observation `access`, the
root classifier `root` and the function `internal`. `access` is the outcome of the first two steps
on the database, the descriptor, the key type and the caller: starting the first transaction
(`unchecked_transaction`, database.rs:2391-2394) and, in it, resolving the access tuple with
`load_access_tuple` (database.rs:2397), each with its context; it is `Err` when either step fails.
When the call returns:
* if it returns a guard and an entry, the access tuple was resolved, the callback returned `Ok` on its
  descriptor and access vector, and the guard and the entry both have the id of that tuple;
* if the access tuple is resolved and the callback returns an error `e` on it, the result is an
  error with the root cause of `e`: no key data is returned.
Security-relevant: this is the permission check before a key is loaded. Nothing is said about runs
that do not return (waiting for the key id lock, a panic of the callback).
Intent: the doc comment database.rs:2339-2343 (the callback verifies the access tuple read by
`load_access_tuple`), the comments database.rs:2399-2400 ("It is vital that we return here if the
permission is denied") and 2403-2416, the test `test_insert_and_load_full_keyentry_domain_app_concurrently`
(database/tests.rs:1237) and the integration test keystore2/tests/grant_key.rs:135-147 (denial for an
empty access vector).
Domain: every callback, descriptor and caller, runs that return; call sites: database.rs:2355
(through `LoadKeyEntryInternalContract`). -/
def LoadKeyEntryInternalAssumption {T0 : Type}
    (inst : core.ops.function.Fn T0
      (Keystore2Verify.Permission.KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : database.KeystoreDB → Keystore2Verify.Permission.KeyDesc → database.KeyType →
      utils.AppUid → core.result.Result database.KeyAccessInfo anyhow.Error)
    (root : anyhow.Error → ErrRoot)
    (internal : database.KeystoreDB → Keystore2Verify.Permission.KeyDesc → database.KeyType →
      database.KeyEntryLoadBits → utils.AppUid → T0 →
      Result ((core.result.Result (database.KeyIdGuard × database.KeyEntry) anyhow.Error) ×
        database.KeystoreDB)) : Prop :=
  ∀ self key kt lb uid cp r self1, internal self key kt lb uid cp = ok (r, self1) →
    (∀ x, r = .Ok x → ∃ acc, access self key kt uid = .Ok acc ∧
      inst.call cp (acc.descriptor, acc.vector) = ok (.Ok ()) ∧
      x.1 = acc.key_id ∧ x.2.id = acc.key_id) ∧
    (∀ acc e, access self key kt uid = .Ok acc →
      inst.call cp (acc.descriptor, acc.vector) = ok (.Err e) →
      ∃ e', r = .Err e' ∧ root e' = root e)

/-- Unproved assumption about keystore2 code: `KeystoreDB::load_key_entry_internal` (record
`ks2-ext-database-keystoredb-load-key-entry-internal`), the contract
`LoadKeyEntryInternalAssumption` at the opaque function, for every callback type (the function
takes the callback by reference and runs it only through `call`). Security-relevant.
Intent: database.rs:2339-2343, 2399-2400, 2403-2416; database/tests.rs:1237;
keystore2/tests/grant_key.rs:135-147.
Domain: every callback type, runs that return; call sites: database.rs:2355 (`load_key_entry`). -/
def LoadKeyEntryInternalContract
    (access : database.KeystoreDB → Keystore2Verify.Permission.KeyDesc → database.KeyType →
      utils.AppUid → core.result.Result database.KeyAccessInfo anyhow.Error)
    (root : anyhow.Error → ErrRoot) : Prop :=
  ∀ (T0 : Type) (inst : core.ops.function.Fn T0
      (Keystore2Verify.Permission.KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error)),
    LoadKeyEntryInternalAssumption inst access root
      (database.KeystoreDB.load_key_entry_internal inst)

/-! ## The blobs of a key -/

/-- A row of `persistent.blobentry` of one key, as `load_blob_components` reads it: the id, the
subcomponent type and the blob. -/
abbrev BlobEntryRow : Type :=
  Std.I64 × database.SubComponentType × alloc.vec.Vec Std.U8

/-- `r` is the newest row of the subcomponent type `t` in `rows`: it is a row of that type, and no
row of that type has a larger id. -/
def NewestOf (rows : List BlobEntryRow) (t : database.SubComponentType) (r : BlobEntryRow) :
    Prop :=
  r ∈ rows ∧ r.2.1 = t ∧ ∀ r' ∈ rows, r'.2.1 = t → r'.1.val ≤ r.1.val

/-- What `load_blob_components` returns for the rows `rows` of a key, in the transaction `tx`, with
the load bits `km` (KeyMint blob) and `pub` (public certificates): every row has a known
subcomponent type; the flag is `true` exactly when there is a KeyMint blob row, loaded or not; the
key blob is present exactly when `km` is set and there is a KeyMint blob row, and it is the blob of the
newest such row with the metadata loaded for that row's id; the certificate and the certificate
chain are present exactly when `pub` is set and there is a row of that type, and each is the blob of
the newest row of its type. -/
def BlobComponentsOf (rows : List BlobEntryRow) (tx : rusqlite.transaction.Transaction)
    (km pub : Bool) (res : BlobComponents) : Prop :=
  (∀ r ∈ rows, r.2.1 = database.SubComponentType.KEY_BLOB ∨
    r.2.1 = database.SubComponentType.CERT ∨ r.2.1 = database.SubComponentType.CERT_CHAIN) ∧
  (res.1 = true ↔ ∃ r ∈ rows, r.2.1 = database.SubComponentType.KEY_BLOB) ∧
  (res.2.1 = none ↔
    (km = false ∨ ¬ ∃ r ∈ rows, r.2.1 = database.SubComponentType.KEY_BLOB)) ∧
  (∀ b md, res.2.1 = some (b, md) → ∃ id,
    NewestOf rows database.SubComponentType.KEY_BLOB (id, database.SubComponentType.KEY_BLOB, b) ∧
    database.BlobMetaData.load_from_db id tx = ok (.Ok md)) ∧
  (res.2.2.1 = none ↔ (pub = false ∨ ¬ ∃ r ∈ rows, r.2.1 = database.SubComponentType.CERT)) ∧
  (∀ c, res.2.2.1 = some c → ∃ id,
    NewestOf rows database.SubComponentType.CERT (id, database.SubComponentType.CERT, c)) ∧
  (res.2.2.2 = none ↔
    (pub = false ∨ ¬ ∃ r ∈ rows, r.2.1 = database.SubComponentType.CERT_CHAIN)) ∧
  (∀ c, res.2.2.2 = some c → ∃ id,
    NewestOf rows database.SubComponentType.CERT_CHAIN
      (id, database.SubComponentType.CERT_CHAIN, c))

/-- Unproved assumption about keystore2 code: `KeystoreDB::load_blob_components`
(database.rs:2216-2271), over the observation `rows` of the rows of `persistent.blobentry` whose
`keyentryid` is the key id, as the transaction sees them, and the function `lbc`. When the call
returns `Ok res` for load bits whose `load_km` and `load_public` are `km` and `pub`, `res` is what
`BlobComponentsOf` says: per subcomponent type the newest row (the query groups by type and takes
`MAX(id)`), filtered by the load bits, and the flag of a KeyMint blob row. Nothing is said about the
errors.
Intent: the query database.rs:2221-2228 and the code database.rs:2234-2267 (`has_km_blob` is set
before the load bits are looked at), the test `test_insert_and_load_certificate_entry_domain_app`
(database/tests.rs:565-598: a `PUBLIC` load of a certificate entry is a pure certificate with the
chain and no certificate) and the test `test_insert_and_load_full_keyentry_domain_app`
(database/tests.rs:508).
Domain: every key id, load bits and transaction, results that are `Ok`; call sites:
database.rs:2779 (through `LoadBlobComponentsContract`). -/
def LoadBlobComponentsAssumption
    (rows : rusqlite.transaction.Transaction → Std.I64 → List BlobEntryRow)
    (lbc : Std.I64 → database.KeyEntryLoadBits → rusqlite.transaction.Transaction →
      Result (core.result.Result BlobComponents anyhow.Error)) : Prop :=
  ∀ key_id lb tx km pub res,
    database.KeyEntryLoadBits.load_km lb = ok km →
    database.KeyEntryLoadBits.load_public lb = ok pub →
    lbc key_id lb tx = ok (.Ok res) → BlobComponentsOf (rows tx key_id) tx km pub res

/-- Unproved assumption about keystore2 code: `KeystoreDB::load_blob_components` (record
`ks2-ext-database-keystoredb-load-blob-components`), the contract `LoadBlobComponentsAssumption` at
the opaque function.
Intent: database.rs:2221-2228, 2234-2267; database/tests.rs:508, 565-598.
Domain: results that are `Ok`; call sites: database.rs:2779 (`load_key_components`). -/
def LoadBlobComponentsContract
    (rows : rusqlite.transaction.Transaction → Std.I64 → List BlobEntryRow) : Prop :=
  LoadBlobComponentsAssumption rows database.KeystoreDB.load_blob_components

/-! ## Storage sizes -/

/-- Unproved assumption about keystore2 code: `KeystoreDB::do_table_size_query`
(database.rs:1213-1227), over the observation `cols` of the first row of a size query (`some (a, b)`
when, in a deferred transaction, the query with its parameters gives a first row whose columns 0
and 1 read as the `i32` values `a` and `b`) and the function `dtsq`. When the call returns
`Ok stats`, `stats` has the requested storage type, `size` is column 0 and `unused_size` is
column 1. Nothing is said about the errors; the rows themselves are SQLite state.
Intent: the code database.rs:1219-1226 (`Ok(StorageStats { storage_type, size: total,
unused_size: unused })`) and the test `test_query_all_valid_table_sizes` (database/tests.rs:2350).
Domain: every query and parameters, results that are `Ok`; call sites: database.rs:1230, 1246
(through `DoTableSizeQueryContract`). -/
def DoTableSizeQueryAssumption
    (cols : database.KeystoreDB → Str → Slice Str → Option (Std.I32 × Std.I32))
    (dtsq : database.KeystoreDB → android_security_metrics.aidl.android.security.metrics.Storage.Storage →
      Str → Slice Str → Result ((core.result.Result
        android_security_metrics.aidl.android.security.metrics.StorageStats.StorageStats
        anyhow.Error) × database.KeystoreDB)) : Prop :=
  ∀ self st q ps r self1, dtsq self st q ps = ok (r, self1) →
    ∀ s, r = .Ok s → ∃ a b, cols self q ps = some (a, b) ∧
      s = { storage_type := st, size := a, unused_size := b }

/-- Unproved assumption about keystore2 code: `KeystoreDB::do_table_size_query` (record
`ks2-ext-database-keystoredb-do-table-size-query`), the contract `DoTableSizeQueryAssumption` at
the opaque function.
Intent: database.rs:1219-1226; database/tests.rs:2350.
Domain: results that are `Ok`; call sites: database.rs:1230 (`get_total_size`), 1246
(`get_table_size`). -/
def DoTableSizeQueryContract
    (cols : database.KeystoreDB → Str → Slice Str → Option (Std.I32 × Std.I32)) : Prop :=
  DoTableSizeQueryAssumption cols database.KeystoreDB.do_table_size_query

/-! ## Auth tokens -/

/-- Unproved assumption about keystore2 code: `PerbootDB::find_auth_token_entry`
(database/perboot.rs:90-98), over the predicate instance `inst`, the observation `tokens` of the
entries in the token set when the call reads it, and the function `find`. When the call returns
`o`:
* `o` is `None` exactly when the predicate returns `false` on every entry;
* `o = Some x`: `x` is an entry, the predicate returns `true` on it, and no entry on which it returns
  `true` has a later `time_received` (entries with the same time are allowed).
Nothing is said about runs that do not return (a poisoned lock, a panic of the predicate).
Intent: the doc comment database/perboot.rs:88-89 ("Locate an auth token entry which matches the
predicate with the most recent update time") and the test `find_auth_token_entry_returns_latest`
(database/tests.rs:2522-2555), where the entry inserted last wins over entries with a later token
timestamp.
Domain: every predicate, runs that return; call sites: database.rs:3029 (through
`FindAuthTokenEntryContract`). -/
def FindAuthTokenEntryAssumption {P : Type}
    (inst : core.ops.function.Fn P database.AuthTokenEntry Bool)
    (tokens : database.perboot.PerbootDB → List database.AuthTokenEntry)
    (find : database.perboot.PerbootDB → P → Result (Option database.AuthTokenEntry)) : Prop :=
  ∀ pd p o, find pd p = ok o →
    (o = none ↔ ∀ x ∈ tokens pd, inst.call p x = ok false) ∧
    ∀ x, o = some x → x ∈ tokens pd ∧ inst.call p x = ok true ∧
      ∀ y ∈ tokens pd, inst.call p y = ok true → y.time_received.val ≤ x.time_received.val

/-- Unproved assumption about keystore2 code: `PerbootDB::find_auth_token_entry` (record
`ks2-ext-database-perboot-perbootdb-find-auth-token-entry`), the contract
`FindAuthTokenEntryAssumption` at the opaque function, for every predicate type (the function runs
the predicate only through `call`, and drops it after the search).
Intent: database/perboot.rs:88-89; database/tests.rs:2522-2555.
Domain: every predicate type, runs that return; call sites: database.rs:3029
(`KeystoreDB::find_auth_token_entry`). -/
def FindAuthTokenEntryContract
    (tokens : database.perboot.PerbootDB → List database.AuthTokenEntry) : Prop :=
  ∀ (P : Type) (inst : core.ops.function.Fn P database.AuthTokenEntry Bool),
    FindAuthTokenEntryAssumption inst tokens (database.perboot.PerbootDB.find_auth_token_entry inst)

end Keystore2Verify.DatabaseKeystoreDb
