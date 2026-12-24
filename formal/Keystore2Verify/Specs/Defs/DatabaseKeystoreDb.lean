/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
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

`Externals.lean` has the assumption for a call on an `anyhow::Error` (`AnyCtxSpec`). The two other
kinds of call in these methods start from a keystore2 error or from a `rusqlite` error. -/

/-- A call `Err(keystore2_error).context(s)` with a `String` message, on a result that holds a
`T`. The root cause of the new error is the keystore2 error.
Domain: every keystore2 error (no variant of `error::Error` has a source, error.rs, so the context
error's cause chain ends at it), every `String` context, every `T`;
call sites: all translated uses (not restricted). -/
abbrev KsErrCtxSpec (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ResultContextAssumption (fun x => ErrRoot.ks x) root
    (context (T := T) (StdBlanket KsErrorError) StringDisplay)

/-- A call `r.context(s)` with a `String` message, on a result that holds a `rusqlite::Error` and
a `T`: `ExternalsMore.WalkedContextAssumption` at the extracted `context`. `rootSql` classifies the
root cause of a `rusqlite` error, and `walksSql` says that its cause chain can be walked (the walk
ends in finitely many normally returning steps and gives the same causes on every walk). The root
cause of the new error is the root cause of the `rusqlite` error, whatever error it wraps; an error
whose `source` never ends or answers differently between walks is outside the domain (idealisation
I3). A call that blocks forever (the capture of a backtrace for the new error, waiting on a lock
that another thread never releases) does not return: nothing is stated about it (idealisation I7).
Domain: `rusqlite` errors whose cause chain can be walked; call sites: database.rs:2491
(`delete_received_grants`), 2530 (`get_key_km_uuid`), 3129 (`pragma`). -/
abbrev RusqliteCtxSpec (walksSql : rusqlite.error.Error → Prop)
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ExternalsMore.WalkedContextAssumption walksSql rootSql root
    (context (T := T) (StdBlanket RusqliteErrorError) StringDisplay)

/-- What a `.context(..)` call does to a result `r` of type `Result<T, anyhow::Error>`: an `Ok`
stays the same `Ok`, and an `Err` becomes an `Err` with the same root cause. `r1` is the result
after the call. -/
def ContextOutcome {T : Type} (root : anyhow.Error → ErrRoot)
    (r r1 : core.result.Result T anyhow.Error) : Prop :=
  (∀ x, r = .Ok x → r1 = .Ok x) ∧
  (∀ e, r = .Err e → ∃ e', r1 = .Err e' ∧ root e' = root e)

/-- The database `self1` that a method of `KeystoreDB` returned keeps the garbage collector and the
per-boot state of the database `self` it was called on: only the connection can differ. In Rust the
fields `gc` and `perboot` are private (database.rs:823-827); `KeystoreDB::new` sets them
(database.rs:947), and no method assigns either field: `with_transaction` reads `gc` to notify it
(database.rs:1611), and the methods start, commit and roll back transactions through `conn`. -/
def DbFrame (self self1 : database.KeystoreDB) : Prop :=
  self1.gc = self.gc ∧ self1.perboot = self.perboot

/-! ## New assumptions about external functions -/

/-- `str::to_owned`: the shared assumption about this external function,
`ExternalsMore.StrToOwnedSpec`.
Domain: every `&str`; call sites: database.rs:1177, 2488, 3128. -/
abbrev StrToOwnedSpec : Prop := ExternalsMore.StrToOwnedSpec

/-- `String::push_str`: the shared assumption about this external function,
`ExternalsMore.StringPushStrSpec`.
Domain: every `String` and `&str`; call sites: database.rs:1178, 2488, 3128. -/
abbrev StringPushStrSpec : Prop := ExternalsMore.StringPushStrSpec

/-- Assumption about an external function, over the classifier `root` and `msg` of an error from a
`String` message: `msg s` never panics, and the error it returns has a root cause that is a plain
message, which is of class `other` for `root`. Nothing is said about the message text. Source:
`anyhow` 1.0.102, `Error::msg` (a `MessageError` with no source). Idealisation: allocation never
fails. The error type `Err` is a parameter of the shape only; `AnyhowErrorMsgSpec` fixes
`anyhow::Error`.
Domain: every `String`;
call sites: all translated uses (not restricted). -/
def AnyhowErrorMsgAssumption {Err : Type} (root : Err → ErrRoot)
    (msg : String → Result Err) : Prop :=
  ∀ s, ∃ e, msg s = ok e ∧ root e = ErrRoot.other

/-- Assumption about an external function: `anyhow::Error::msg` at the type `String` (register
record `ks2-ext-anyhow-error-error-msg`), `AnyhowErrorMsgAssumption` at the extracted symbol.
`msg s` never panics. The error it returns has a root cause that is a plain message, which is of
class `other` for the classifier `root`. Nothing is said about the message text.
Idealisation: allocation never fails.
Domain: every `String`;
call sites: all translated uses (not restricted). -/
def AnyhowErrorMsgSpec (root : anyhow.Error → ErrRoot) : Prop :=
  AnyhowErrorMsgAssumption root (errorMsg StringDisplay StringDebug)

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

open android_security_metrics.aidl.android.security.metrics in
/-- Assumption about an external constant: `Storage::DATABASE` of the metrics AIDL (record
`ks2-ext-android-security-metrics-aidl-android-security-metrics-storage-storage-database`) is 15
(`storageDatabase`). It is `ExternalsMore.AidlConstAssumption` at the extracted symbol. Source:
Storage.aidl (fvs-harness/aidl/android_security_metrics/src/lib.rs:468).
Domain: the constant; call sites: database.rs:1231. -/
def StorageDatabaseSpec : Prop :=
  ExternalsMore.AidlConstAssumption Storage.Storage.DATABASE 15#i32

/-- The number of `Storage::AUTH_TOKEN`. -/
def storageAuthToken : Int := 11

/-! ## `context` with a `&str` message -/

/-- A call `r.context("..")` with a `&str` message (type `Str` in the translation, a borrowed string
whose drop runs no code), on a result that holds a `rusqlite` error and a `T`:
`ExternalsMore.WalkedContextAssumption` at the extracted `context`. `rootSql` classifies the root
cause of a `rusqlite` error, and `walksSql` says that its cause chain can be walked (the walk ends
in finitely many normally returning steps and gives the same causes on every walk). The root cause
of the new error is the root cause of the `rusqlite` error. A call that blocks forever (the capture
of a backtrace for the new error, waiting on a lock that another thread never releases) does not
return: nothing is stated about it (idealisation I7).
Domain: `rusqlite` errors whose cause chain can be walked; call sites: database.rs:3050 (the
transaction closure of `load_key_descriptor`, at `T = Option<KeyDescriptor>`);
database/versioning.rs:68 (`update_version`, whose statements take the same assumption as
`DatabaseVersioning.RusqliteCtxSpec`). -/
def RusqliteStrCtxSpec (walksSql : rusqlite.error.Error → Prop)
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ExternalsMore.WalkedContextAssumption walksSql rootSql root
    (context (T := T) (StdBlanket RusqliteErrorError)
      (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay))

/-- A call `r.context("..")` with a `&str` message, on a result that holds a `DateTimeError` and a
`DateTime`. `rootDt` classifies the root cause of a `DateTimeError`.
Domain: every `DateTimeError` and every `&str` context (the one translated use is
database.rs:2046, the transaction closure of `store_new_certificate`);
call sites: all translated uses (not restricted). -/
abbrev DateTimeStrCtxSpec (rootDt : database.DateTimeError → ErrRoot)
    (root : anyhow.Error → ErrRoot) : Prop :=
  ResultContextAssumption rootDt root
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

/-- The `conn.execute(sql, [user])` call of `delete_received_grants` on the connection `c`. -/
noncomputable def executeDeleteReceivedGrants (c : rusqlite.Connection) (sv : Str)
    (user : utils.AndroidUserId) : Result (core.result.Result Std.Usize rusqlite.error.Error) :=
  rusqlite.Connection.execute Shared0SliceShared1P.Insts.RusqliteParamsParams c sv
    (Array.to_slice (Array.make 1#usize [ Dyn.mk _ I32.Insts.RusqliteTypesTo_sqlToSql user ]))

/-- The SQL text that `pragma` builds (database.rs:3128, translation patch
`05`): `PRAGMA persistent.{name}`, for the name `nm`. -/
def pragmaSql (nm : String) : String := "PRAGMA persistent." ++ nm

/-- The bytes of `root/persistent.sqlite`, the path that `make_persistent_path` builds. -/
def persistentSqlitePathBytes (root : List Std.U8) : List Std.U8 :=
  LegacyBlob.pathPush root (toStr "persistent.sqlite").val

/-! ## The connections of keystore2 -/

/-- The connection `c` is one that keystore2 opened and set up, and no callback changes how SQLite
runs on it: `c` is the connection of a `KeystoreDB` that `KeystoreDB::new` returned
(database.rs:941-954: `make_connection` opens it in memory, attaches the database file and sets two
PRAGMAs, database.rs:1183-1210, and `init_tables` creates the tables), and `stock c` holds.
`stock c` observes that no callback is registered on `c`, or for every connection of the process,
other than what `KeystoreDB::new` installs and the error log that keystore2's `main` sets: no SQL
function or collation, no virtual table module, no auto-extension, no authorizer, no commit,
rollback or update hook, no progress handler, no trace or profile callback, and no busy handler
other than the one that
`Connection::open_in_memory` sets (SQLite's own busy timeout of 5000 ms, rusqlite 0.32.1
`src/inner_connection.rs:119`, which sleeps and retries and calls no Rust code).
The error log is allowed: before it opens a connection, keystore2's `main` sets the process-wide
SQLite error log to `sqlite_log_handler` (keystore2_main.rs:66-74) with rusqlite's
`trace::config_log` (rusqlite 0.32.1 `src/trace.rs:13-38`, `SQLITE_CONFIG_LOG`). SQLite calls it
with an error code and a message; it writes them to the system log and calls no SQLite function,
and rusqlite catches a panic in it. So it does not change what a query computes and does not call
back into a connection; a run in which it blocks forever does not return (idealisation I7).
The premise leaves out the runs in which another callback waits forever (an authorizer that
blocks on `ROLLBACK`) or calls back into the connection while `rusqlite` holds it borrowed (a busy
handler that runs `query_row`, which panics). It does not say what SQLite computes for a query: a
contract whose result depends on that takes its own predicate on the connection (`sqlOwn` in
`LoadBlobComponentsAssumption`). keystore2's process satisfies it: no keystore2 code
registers another callback, and its `rusqlite` dependency (keystore2/Cargo.toml:58) is built
without the `functions` and `hooks` features. What is registered is ambient state of SQLite that
the model does not represent, so `stock` is an observation, as `walks` is. -/
def KeystoreConn (stock : rusqlite.Connection → Prop) (c : rusqlite.Connection) : Prop :=
  stock c ∧ ∃ dir gc db, database.KeystoreDB.new dir gc = ok (.Ok db) ∧ db.conn = c

/-- The transaction `tx` is on a connection of keystore2 (`KeystoreConn stock`): the connection that
the extracted `deref` gives for `tx`. -/
def OnKeystoreConn (stock : rusqlite.Connection → Prop) (tx : rusqlite.transaction.Transaction) :
    Prop :=
  ∃ c, rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx = ok c ∧
    KeystoreConn stock c

/-! ## `query_row` and `optional`

The translation keeps `Connection::query_row` opaque. A statement observes what SQLite gives for a
query through `found`: an error before the row reader runs, no row, or the first row, or `none`
when the work of the call outside the row reader does not return normally. This is one read per
statement; the rows and the table state are not modelled. -/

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
predicate `dom` of the connections, query texts and parameters in its domain, the partial
observation `found` of what SQLite gives for a connection, a query text and its parameters, and the
error `noRows` (`QueryReturnedNoRows`). `found c sql p` is `some o` when the work of the call
outside the row reader returns normally (preparing the text, binding the parameters, the first step
of the query, and the reset and finalization of the statement when the rows are dropped), with the
outcome `o`; it is `none` when one of these steps does not return normally (it panics, or it never
ends), and then `query_row` does not return `ok y`. For `c`, `sql` and `p` in `dom`:
* for a first row `r`, the call runs the reader once on `r` and returns what it returns: its value,
  its error, or its failure;
* for an error `x` the call returns `Err x`, and for no row it returns `Err noRows`. The reader is
  not called and is dropped, so these two cases are stated only for a reader type in `DropSafe`.
A run that panics before the reader (a callback that borrows the connection again, so that
`rusqlite`'s `RefCell` panics) has no outcome, so its `found` is `none`. A query that runs forever
(a recursive query, or a table replaced by a recursive view, that never gives a row), and a reset
that blocks forever after the outcome is known (waiting on a file-system lock request that is never
answered), have no outcome either: in all such cases `found c sql p = none` and `query_row` does
not return `ok y` (rusqlite 0.32.1 `src/lib.rs:696-704`, `src/statement.rs:373-380`; idealisations
I3, I7).
Idealisation: allocation never fails; an external read is a function of its arguments.
Domain: the connections, queries and parameters in `dom` whose work outside the reader returns
(`found … = some …`), the two cases without a row at reader types in `DropSafe`, and non-return
when `found … = none`; call sites: database.rs:2525-2529, 3037-3048, 3128 (through
`QueryRowSpec`). -/
def QueryRowAssumption {C F Rw T Er : Type} {P : Type _}
    (inst : core.ops.function.FnOnce F Rw (core.result.Result T Er))
    (dom : C → Str → P → Prop)
    (found : C → Str → P → Option (QueryRowOutcome Rw Er)) (noRows : Er)
    (query_row : C → Str → P → F → Result (core.result.Result T Er)) : Prop :=
  ∀ c sql p f, dom c sql p →
    (∀ r, found c sql p = some (.row r) → query_row c sql p f = inst.call_once f r) ∧
    (ExternalsMore.DropSafe F → ∀ x, found c sql p = some (.failed x) →
      query_row c sql p f = ok (.Err x)) ∧
    (ExternalsMore.DropSafe F → found c sql p = some .noRow →
      query_row c sql p f = ok (.Err noRows)) ∧
    (found c sql p = none → ∀ y, query_row c sql p f ≠ ok y)

open database.KeystoreDB.get_key_km_uuid.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultUuidError → kmUuidRow
open database.KeystoreDB.load_key_descriptor.closure.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultKeyDescriptorError → descriptorRow
open database.KeystoreDB.pragma.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultTError → pragmaRow

/-- The parameters `params![k]` of one `i64` value `k`: a slice of one element, `k` with the `ToSql`
of `i64`, which binds an SQLite integer and cannot fail (rusqlite 0.32.1, `src/types/to_sql.rs`). -/
noncomputable def i64Params (k : Std.I64) : SqlParams :=
  Array.to_slice (Array.make 1#usize [ Dyn.mk _ I64.Insts.RusqliteTypesTo_sqlToSql k ])

/-- The query text of `get_key_km_uuid` (database.rs:2526). -/
def kmUuidSql : Str := toStr "SELECT km_uuid FROM persistent.keyentry WHERE id = ?"

/-- The query text of the transaction closure of `load_key_descriptor` (database.rs:3038). -/
def descriptorSql : Str :=
  toStr "SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;"

/-- The names of the PRAGMAs that keystore2 reads with `pragma` at `i32` (maintenance.rs:498,
500-503). -/
def pragmaI32Names : List String :=
  ["auto_vacuum", "journal_size_limit", "synchronous", "schema_version", "user_version"]

/-- The names of the PRAGMAs that keystore2 reads with `pragma` at `String` (maintenance.rs:499). -/
def pragmaStringNames : List String := ["journal_mode"]

/-- Assumption about an external function: `rusqlite::Connection::query_row` (record
`ks2-ext-rusqlite-connection-query-row`) at the row readers that keystore2 passes to it, with the
observations `stock` (see `KeystoreConn`), `foundS` (queries with a slice of parameters) and
`foundU` (queries with no parameters), each `none` when the work of the call outside the row reader
does not return normally (see `QueryRowAssumption`), and the error `noRows`. The conjuncts are
`QueryRowAssumption` at the extracted symbol and the reader of `get_key_km_uuid` (a `Uuid` from
column 0), of `load_key_descriptor` (a `KeyDescriptor` from columns 0 to 2) and of `pragma` for any
`T` and `FromSql` instance `inst` (column 0, database.rs:3125-3130). Each is stated only for what
keystore2 passes at its call site:
* a connection of keystore2 (`KeystoreConn stock`): a callback registered on the connection or in
  the process can change what the query computes, wait, or call back into the connection while
  `rusqlite` holds it borrowed (a busy handler that runs `query_row` makes it panic before the
  reader runs); keystore2 registers none of these (its error log only writes to the system log);
* the literal query text of the call site (`kmUuidSql`, `descriptorSql`), or for `pragma` the text
  `PRAGMA persistent.{nm}` for any `nm : String` (database.rs:3126-3128): `foundU` observes that
  call's outcome (`row`, `noRow` for a mutating pragma such as `user_version = 11`, `failed` for a
  parse or SQLite error, or `none` if the query does not return), without asserting SQLite
  post-state on mutating pragmas;
* for the first two, the parameters `params![key_id]` with one `i64` (`i64Params`): a parameter of
  another type, whose `to_sql` can fail or panic while the query binds it, is outside the domain.
The error `noRows` has no source, so it is its own root cause, of class `other` for `rootSql`.
A call that blocks forever (the end of the implicit read transaction when the rows are dropped,
waiting on a file-system lock request that is never answered) does not return: its observation is
`none`, and `QueryRowAssumption` states that `query_row` does not return `ok y` (idealisations
I3, I7).
Source: rusqlite 0.32.1, `src/lib.rs:696-704` (`prepare`, `check_no_tail`, then
`Statement::query_row`), `src/statement.rs:373-380` (`query`, then
`get_expected_row().and_then(f)`: the reader runs once, on the first row, and its result is
returned), `src/row.rs:101-106` (`QueryReturnedNoRows` when the query gives no row), and
`src/error.rs`, `Error::source` (`None` for `QueryReturnedNoRows`).
Idealisation: allocation never fails; an external read is a function of its arguments.
Domain: those readers, each a closure that captures nothing, on a connection of keystore2, with the
query text of the call site, the first two with one `i64` parameter; call sites:
database.rs:2525-2529 (`get_key_km_uuid`), 3037-3048 (`load_key_descriptor`), 3128 (`pragma`). -/
def QueryRowSpec (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (rootSql : rusqlite.error.Error → ErrRoot) : Prop :=
  rootSql noRows = ErrRoot.other ∧
  QueryRowAssumption kmUuidRow (fun c sql (_ : Std.I64) => KeystoreConn stock c ∧ sql = kmUuidSql)
    (fun c sql k => foundS c sql (i64Params k)) noRows
    (fun c sql k => rusqlite.Connection.query_row Shared0SliceShared1P.Insts.RusqliteParamsParams
      kmUuidRow c sql (i64Params k)) ∧
  QueryRowAssumption descriptorRow
    (fun c sql (_ : Std.I64) => KeystoreConn stock c ∧ sql = descriptorSql)
    (fun c sql k => foundS c sql (i64Params k)) noRows
    (fun c sql k => rusqlite.Connection.query_row Shared0SliceShared1P.Insts.RusqliteParamsParams
      descriptorRow c sql (i64Params k)) ∧
  ∀ {T : Type} (inst : rusqlite.types.from_sql.FromSql T),
    QueryRowAssumption (pragmaRow inst)
      (fun c sql (_ : Unit) => KeystoreConn stock c ∧
        ∃ nm : String, sql.val = ExternalsMore.utf8Bytes (pragmaSql nm))
      (fun c sql (_ : Unit) => foundU c sql) noRows
      (rusqlite.Connection.query_row Tuple.Insts.RusqliteParamsParams (pragmaRow inst))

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

/-- The shape of an assumption about `rusqlite::Row::get` with a `usize` index at one target type,
over the error `noRows` (`QueryReturnedNoRows`): no error that `get` returns is `noRows`.
Domain: every row and index; call sites: database.rs:3042-3044 (through `DescriptorRowGetSpec`). -/
def RowGetNotNoRowsAssumption {Rw T Er : Type} (noRows : Er)
    (get : Rw → Std.Usize → Result (core.result.Result T Er)) : Prop :=
  ∀ row i x, get row i = ok (.Err x) → x ≠ noRows

/-- Assumption about an external function: `rusqlite::Row::get` with a `usize` index (record
`ks2-ext-rusqlite-row-row-get`) never returns the error `noRows` (`QueryReturnedNoRows`), at the
three types that the row reader of `load_key_descriptor` reads (`i32`, `i64` and `Option<String>`).
Each conjunct is `RowGetNotNoRowsAssumption` at the extracted symbol. So `optional`
(database.rs:3049) keeps an error of that reader as an error. Source: rusqlite 0.32.1,
`src/row.rs:285-302` (`Row::get` returns `InvalidColumnIndex` from the index, or maps the conversion
error to `InvalidColumnType`, `IntegralValueOutOfRange` or `FromSqlConversionFailure`), and
`src/row.rs:101-106` (`QueryReturnedNoRows` comes only from the query giving no row).
Domain: `rusqlite` rows and `usize` indexes, at those three types; call sites: database.rs:3042,
3043, 3044. -/
def DescriptorRowGetSpec (noRows : rusqlite.error.Error) : Prop :=
  RowGetNotNoRowsAssumption noRows
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
        I32.Insts.RusqliteTypesFrom_sqlFromSql) ∧
    RowGetNotNoRowsAssumption noRows
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
        I64.Insts.RusqliteTypesFrom_sqlFromSql) ∧
    RowGetNotNoRowsAssumption noRows
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
        (core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql
          alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql))

/-- `row.get::<_, i32>(0)` in the row reader of `load_key_descriptor` reads the domain `i`. -/
def DescriptorDomainRead (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue) (row : rusqlite.row.Row)
    (i : Std.I64) : Prop :=
  ∃ v0, cell row 0#usize = some v0 ∧ vref v0 = .integer i ∧
    (Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max)

/-- `row.get::<_, i64>(1)` in the row reader of `load_key_descriptor` reads the namespace `n`. -/
def DescriptorNamespaceRead (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue) (row : rusqlite.row.Row)
    (n : Std.I64) : Prop :=
  ∃ v1, cell row 1#usize = some v1 ∧ vref v1 = .integer n

/-- The `FromSql` and column-name premises of the row reader of `load_key_descriptor`. -/
def KeyDescriptorRowContract (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue) (row : rusqlite.row.Row) :
    Prop :=
  (∀ (i : Std.I64) v1, DescriptorDomainRead cell vref row i → cell row 1#usize = some v1 →
    ExternalsMore.I64FromSqlSpec vref fsk) ∧
  (∀ (i n : Std.I64) v2, DescriptorDomainRead cell vref row i →
    DescriptorNamespaceRead cell vref row n → cell row 2#usize = some v2 →
    ExternalsMore.OptionStringFromSqlSpec vref fsk) ∧
  (∀ v, cell row 0#usize = some v → (¬ ∃ i, vref v = .integer i) →
    ExternalsMore.Utf8Ok (colName row 0#usize)) ∧
  (∀ (i : Std.I64) v, DescriptorDomainRead cell vref row i → cell row 1#usize = some v →
    (¬ ∃ n, vref v = .integer n) → ExternalsMore.Utf8Ok (colName row 1#usize)) ∧
  (∀ (i n : Std.I64) v, DescriptorDomainRead cell vref row i →
    DescriptorNamespaceRead cell vref row n → cell row 2#usize = some v →
    vref v ≠ .null → (¬ ∃ bs, vref v = .text bs) → ExternalsMore.Utf8Ok (colName row 2#usize))

/-- Assumption about an external function, over `column_result` of `String`: a text column whose
bytes are the UTF-8 encoding of `s` gives `Ok s`; a text column that is not valid UTF-8 gives an
error of the kind `other` (the `Utf8Error` in `FromSqlError::Other`); any other column (`NULL`, an
integer, a real, a blob) gives `InvalidType`. It never panics. Idealisation: allocation never fails
(the text is copied into a `String`).
Domain: every observation; call sites: database.rs:3128 (the row reader of `pragma` at `String`,
through `StringFromSqlSpec`). -/
def StringFromSqlAssumption {V FE : Type} (vref : V → ExternalsMore.SqlValue)
    (fsk : FE → ExternalsMore.FromSqlErrorKind)
    (cr : V → Result (core.result.Result String FE)) : Prop :=
  ∀ v,
    (∀ s, vref v = .text (ExternalsMore.utf8Bytes s) → cr v = ok (.Ok s)) ∧
    (∀ bs, vref v = .text bs → ¬ ExternalsMore.Utf8Ok bs →
      ∃ fe, cr v = ok (.Err fe) ∧ fsk fe = .other) ∧
    ((¬ ∃ bs, vref v = .text bs) → ∃ fe, cr v = ok (.Err fe) ∧ fsk fe = .invalidType)

/-- Assumption about an external function: `FromSql::column_result` of `String` (record
`ks2-ext-alloc-string-string-insts-rusqlitetypesfrom-sqlfromsql-column-result`). It is
`StringFromSqlAssumption` at the extracted symbol. Source: rusqlite 0.32.1,
`src/types/from_sql.rs:172-177` (`value.as_str().map(ToString::to_string)`) and
`src/types/value_ref.rs:85-92`, `as_str` (`std::str::from_utf8`, whose error is boxed in
`FromSqlError::Other`; `InvalidType` for a column that is not text).
It is reached from `Row::get` in rusqlite, outside the translation, at the row reader of `pragma`
when `journal_mode` is read as a `String` (maintenance.rs:485-486, database.rs:3128).
Domain: SQLite column values; call sites: all translated uses (not restricted). -/
def StringFromSqlSpec (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind) : Prop :=
  StringFromSqlAssumption vref fsk
    alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result

/-- Assumption about an external function: `rusqlite::Row::get` with a `usize` index (record
`ks2-ext-rusqlite-row-row-get`) at `String`, the type at which the row reader of `pragma` reads
column 0 for `journal_mode` (maintenance.rs:485-486). It is `ExternalsMore.RowGetAssumption` at the
extracted symbol and the `column_result` of `String`, with the observation `walksSql` of the errors
whose cause chain can be walked; `ExternalsMore.RowGetSpec` states it at seven other types, `i32`
among them. Source: rusqlite 0.32.1, `src/row.rs:285-302`. The column of a PRAGMA query has the
ASCII name of the PRAGMA, so the panic branch for a name that is not valid UTF-8 is not reached at
this call site.
Domain: `rusqlite` rows and `usize` indexes at `String`; call sites: database.rs:3128. -/
def RowGetStringSpec (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (walksSql : rusqlite.error.Error → Prop)
    (rootSql : rusqlite.error.Error → ErrRoot) : Prop :=
  ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
    alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result
    (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
      alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql)

/-- The two `FromSql` instances and name lists that `maintenance.rs:483-503` passes to `pragma`:
`i32` with `pragmaI32Names`, and `String` with `pragmaStringNames`. Retained for compatibility;
`QueryRowSpec` and `pragma_spec` apply to any `FromSql` type `T` and PRAGMA name. -/
inductive PragmaRead : {T : Type} → rusqlite.types.from_sql.FromSql T → List String → Prop where
  /-- `pragma_i32` (maintenance.rs:490-497). -/
  | i32 : PragmaRead I32.Insts.RusqliteTypesFrom_sqlFromSql pragmaI32Names
  /-- `pragma_str` (maintenance.rs:483-489). -/
  | string : PragmaRead alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql pragmaStringNames

/-! ## Retries and transactions

`with_transaction`, `is_locked_error` and `load_key_entry_internal` are keystore2 code that the
translation keeps opaque. A retry loop of `KeystoreDB` (`with_transaction`, `load_key_entry`) asks
`is_locked_error` whether an error is an SQLite busy or locked error and runs another attempt if it
is. A statement observes an error through `walks` (the walk of its cause chain, from the error to
its last `source`, returns normally in finitely many steps and gives the same causes on every walk)
and `code` (what the root cause is for `is_locked_error`). An error whose `source` returns the
error itself, or answers differently from one call to the next, has no root cause that one value of
`code` names; in the model an external call is a function of its arguments (idealisation I3), so
such an error is not represented, and the premise `walks` leaves it out. As SQLite is not modelled,
an attempt that hits a busy or locked error would hit it again: the statements cover runs whose
first attempt is final, and a step of the loop of `load_key_entry` on its own. -/

/-- The root cause of an error as `is_locked_error` sees it: an SQLite error
(`rusqlite::ffi::Error`) with the code `DatabaseBusy`, `DatabaseLocked` or another code, or an
error that is not an SQLite error. -/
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

/-- The error `e` ends an attempt of a retry loop: the walk of its cause chain returns and gives the
same causes on every walk (`walks`), and its root cause is not an SQLite busy or locked error. -/
def FinalError (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (e : anyhow.Error) : Prop :=
  walks e ∧ (code e).isBusyOrLocked = false

/-- Unproved assumption about keystore2 code: `KeystoreDB::is_locked_error` (database.rs:1619-1625),
over the function `isLocked` and the observations `walks` and `code`. For an error whose cause
chain can be walked, the call never panics and returns `true` exactly when the root cause is an
SQLite busy or locked error. `walks e` asks that the walk ends in finitely many steps that return
normally and that it gives the same causes on every walk: the call walks the chain itself
(`root_cause`), so an error whose `source` answers differently between two walks could give two
answers for the same `e`. Such an error is not represented in the model, where an external call is
a function of its arguments (idealisation I3); the premise `walks e` leaves it out.
Intent: the doc comment of `with_transaction` (database.rs:1576-1578: "retried if DatabaseBusy or
DatabaseLocked is encountered") and the test `test_database_busy_error_code`
(database/tests.rs:1311), which reads the code `DatabaseBusy` at the root cause of a failed begin.
Domain: errors whose cause chain can be walked, with the same causes on every walk (`walks`)
(Rust also calls it at database.rs:1600, in `with_transaction`, which the translation keeps
opaque, so no translated call); call sites: database.rs:2364 (through `IsLockedErrorContract`). -/
def IsLockedErrorAssumption (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (isLocked : anyhow.Error → Result Bool) : Prop :=
  ∀ e, walks e → isLocked e = ok (code e).isBusyOrLocked

/-- Unproved assumption about keystore2 code: `KeystoreDB::is_locked_error` (record
`ks2-ext-database-keystoredb-is-locked-error`), the contract `IsLockedErrorAssumption` at the opaque
function. Rust: `matches!` on `e.root_cause().downcast_ref::<rusqlite::ffi::Error>()` with the codes
`DatabaseBusy` and `DatabaseLocked`; `root_cause` (anyhow 1.0.102) walks `source` to the end.
Intent: database.rs:1576-1578 and the test `test_database_busy_error_code`
(database/tests.rs:1311).
Domain: errors whose cause chain can be walked, with the same causes on every walk (idealisation
I3) (Rust also calls it at database.rs:1600, in `with_transaction`, which the translation keeps
opaque, so no translated call); call sites: database.rs:2364 (`load_key_entry`). -/
def IsLockedErrorContract (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode) :
    Prop :=
  IsLockedErrorAssumption walks code database.KeystoreDB.is_locked_error

/-- The name of a transaction behaviour (database.rs:120-125): none for `Deferred`, the given name
for `Immediate`. -/
def txName : database.TransactionBehavior → Option Str
  | .Deferred => none
  | .Immediate s => some s

/-- The drop of the watch point `w` that a call of `watch` returned returns: if `w` is a watch
point `wp`, `drops wp` holds. `drops wp` observes that dropping `wp` returns: the drop disarms the
watch point, which locks the state of the watchdog and panics when that lock is poisoned
(keystore2/watchdog/src/lib.rs:42-45, 325-331). The translation has no function for this drop
(idealisation I1), and the watch helpers are opaque and may panic (I8): a statement states the
returning path, as a caller of a watch helper takes its result as a hypothesis. A method of
`KeystoreDB` that arms a watch point drops it when it returns (`let _wp = wd::watch(..)`), so its
statements on returning paths take this premise; `with_transaction` drops the watch point that it
arms around the closure when the closure has returned (database.rs:1590-1592). -/
def WatchDropReturns (drops : watchdog_rs.WatchPoint → Prop) (w : Option watchdog_rs.WatchPoint) :
    Prop :=
  ∀ wp, w = some wp → drops wp

/-- The watch point that `with_transaction` arms before it calls the closure (database.rs:1590,
`name.map(wd::watch)`) returns, and so does its drop after the closure returned (the end of the
closure at database.rs:1592): for a named behaviour, `watch` on the name returns `w`, and
`WatchDropReturns drops w` holds. -/
def TxWatchReturns (drops : watchdog_rs.WatchPoint → Prop) (b : database.TransactionBehavior) :
    Prop :=
  ∀ n, txName b = some n → ∃ w, watchdog_helper.watchdog.watch n = ok w ∧
    WatchDropReturns drops w

/-- An observation of the commit at the end of an attempt of `with_transaction`
(database.rs:1593-1595): `commit inst f tx` is the outcome of `tx.commit()` with its context, after
the closure `f` (instance `inst`) ran once on the transaction `tx` and returned `Ok`. It takes the
closure because what the closure wrote decides whether the commit succeeds (a deferred constraint,
for example). It is a function of the transaction and the closure, as an external call of the model
is a function of its arguments (idealisation I3). -/
abbrev TxCommit : Type 1 :=
  ∀ {F T : Type}, core.ops.function.Fn F rusqlite.transaction.Transaction
    (core.result.Result (Bool × T) anyhow.Error) → F → rusqlite.transaction.Transaction →
    core.result.Result Unit anyhow.Error

/-- The notification of the garbage collector at the end of `with_transaction`
(database.rs:1609-1616) returns: it is sent only when the flag `g` that the closure returned is
`true` and a collector is configured. -/
def GcNotifyReturns (self : database.KeystoreDB) (g : Bool) : Prop :=
  g = true → ∀ a, self.gc = some a →
    ∃ gv, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global a = ok gv ∧
      gc.Gc.notify_gc gv = ok ()

/-- The first attempt of `with_transaction` returns and is final, and `r0` is its result before
`with_transaction` adds its last context. The observations are `begin` (the outcome of starting
the transaction with `transaction_with_behavior`, with its context), `commit` (the outcome of
`commit` after the closure, with its context) and `drops` (the drop of the watch point returns);
`f` is the closure, with the instance `inst`. The cases:
* starting the transaction fails with a final error `e`: `r0 = Err e`, and the closure is not
  called;
* it starts the transaction `tx` on the connection of `self` (`deref tx = ok self.conn`:
  `transaction_with_behavior` is called on `self.conn`, database.rs:1584-1586), the watch point
  and its drop return, and the closure, called once on `tx`, returns a final error `e`:
  `r0 = Err e` (the transaction is dropped and rolled back);
* the closure returns `Ok (g, v)` and the commit fails with a final error `e`: `r0 = Err e` (the
  `?` after the commit discards `v`, database.rs:1594);
* the closure returns `Ok (g, v)`, the commit succeeds and the notification of the garbage
  collector returns: `r0 = Ok v`.
The drops in these runs (the rolled back transaction, a value that the closure or the call
discards) are not premises here: the contract states `r0` only for runs of the call that return
(`WithTransactionAssumption`), and a run in which one of these drops does not return is not one. -/
def TxFirstAttempt {F T : Type} (walks : anyhow.Error → Prop)
    (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (inst : core.ops.function.Fn F rusqlite.transaction.Transaction
      (core.result.Result (Bool × T) anyhow.Error)) (f : F)
    (self : database.KeystoreDB) (b : database.TransactionBehavior)
    (r0 : core.result.Result T anyhow.Error) : Prop :=
  (∃ e, begin self b = .Err e ∧ FinalError walks code e ∧ r0 = .Err e) ∨
  (∃ tx, begin self b = .Ok tx ∧
    rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx = ok self.conn ∧
    TxWatchReturns drops b ∧
    ((∃ e, inst.call f tx = ok (.Err e) ∧ FinalError walks code e ∧ r0 = .Err e) ∨
     (∃ g v, inst.call f tx = ok (.Ok (g, v)) ∧
       ((∃ e, commit inst f tx = .Err e ∧ FinalError walks code e ∧ r0 = .Err e) ∨
        (commit inst f tx = .Ok () ∧ GcNotifyReturns self g ∧ r0 = .Ok v)))))

/-- Unproved assumption about keystore2 code: `KeystoreDB::with_transaction`
(database.rs:1576-1617), the invocation contract over the closure instance `inst`, the observations
`walks`, `code`, `begin`, `commit`, `drops`, `dropsTx` and `stock`, the root classifier `root` and
the function `wt`. For a database whose connection is one of keystore2 (`KeystoreConn stock`):
* every transaction that `begin` returns is on the connection of `self`: its dereference to a
  connection is `self.conn` (`with_transaction` starts it with
  `self.conn.transaction_with_behavior`, database.rs:1584-1586), so a transaction of another
  connection is excluded;
* when the first attempt returns and is final with the result `r0` (`TxFirstAttempt`) and the call
  returns `r`, `r` is `r0` with a context added to an error (`ContextOutcome`): the closure ran at
  most once, only after the transaction started, an error of the closure or of the commit is
  returned, and the value of the closure is returned only after the commit succeeded;
* whenever the call returns, a retried run included, the database it returns keeps the `gc` and
  `perboot` of `self` (`DbFrame`): the call starts, commits and rolls back transactions through
  `conn` and only reads `gc` (database.rs:1583-1616);
* when the transaction starts with `tx`, the watch point and its drop return, the drop of `tx`
  returns (`dropsTx tx`) and the closure fails (panics), the call fails in the same way.
dropped effect: the rollback of the transaction when it is dropped, after a closure error, after
a panic of the closure and after a failed commit (`commit` consumes the transaction, and its drop
rolls back what is not committed: rusqlite 0.32.1 `src/transaction.rs:186-194, 219-229, 242-246`);
the translation runs no destructor (idealisation I1), so the rollback and the drop of the closure's
value that a failed commit discards are not represented. The second and third clauses are stated
on the returning path: a run in which one of these drops does not return (the rollback waits
forever on a file-system lock request that is never answered, or a discarded value's destructor
panics) has no result `r`, and nothing is stated about it (idealisations I1, I7). The fourth clause
states a failure, so the drop of `tx` while the panic unwinds is a premise (`dropsTx`), as the drop
of the watch point is (`TxWatchReturns`); the closure itself is dropped too, which is stated at the
closure instances of `WithTransactionContract`, whose drops run no code.
The commit is observed after the closure (`commit inst f tx`): what the closure wrote decides
whether it succeeds. The connection is one that keystore2 opened, with no callback registered on it
or in the process other than its error log (`stock`): a callback could make the commit or the start
run code of its own; no keystore2 code registers one. An attempt that ends in a busy or locked error
starts another attempt, which can run the closure again on a new transaction; nothing is stated
about it, as SQLite is not modelled. Of the database returned only `gc` and `perboot` are stated.
Not modelled: the committed or rolled back SQLite state and the effect of the notification of the
garbage collector.
Intent: the doc comment database.rs:1576-1578 ("The transaction is committed only if f returns Ok
and retried if DatabaseBusy or DatabaseLocked is encountered"), the struct database.rs:823-827
(the database keeps its collector and per-boot state; `with_transaction` takes `&mut self` only for
the connection) and the callers' tests
(`test_insert_and_load_full_keyentry_domain_app`, database/tests.rs:508;
`test_insert_and_load_certificate_entry_domain_app`, database/tests.rs:565).
Domain: databases on a connection of keystore2, first attempts that are final, runs that return,
and for a panic of the closure runs in which the watch point, its drop and the drop of the
transaction return; call sites: database.rs:1690, 1952, 2031, 2508, 3036 (through
`WithTransactionContract`). -/
def WithTransactionAssumption {T F : Type}
    (inst : core.ops.function.Fn F rusqlite.transaction.Transaction
      (core.result.Result (Bool × T) anyhow.Error))
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop)
    (stock : rusqlite.Connection → Prop)
    (root : anyhow.Error → ErrRoot)
    (wt : database.KeystoreDB → database.TransactionBehavior → F →
      Result ((core.result.Result T anyhow.Error) × database.KeystoreDB)) : Prop :=
  ∀ self b f, KeystoreConn stock self.conn →
    (∀ tx, begin self b = .Ok tx →
      rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx =
        ok self.conn) ∧
    (∀ r0, TxFirstAttempt walks code begin commit drops inst f self b r0 →
      ∀ r self1, wt self b f = ok (r, self1) → ContextOutcome root r0 r) ∧
    (∀ r self1, wt self b f = ok (r, self1) → DbFrame self self1) ∧
    (∀ tx err, begin self b = .Ok tx → TxWatchReturns drops b → dropsTx tx →
      inst.call f tx = fail err → wt self b f = fail err)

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
`unbind_key` at a permission callback that captures nothing (type `Unit`, as at service.rs:355).
It includes the connection-identity clause of `WithTransactionAssumption`: a transaction that
`begin` returns dereferences to `self.conn` (database.rs:1584-1586).
Rust: a `loop` that starts a transaction, arms the watch point, calls `f(&tx)`, commits, and on an
error asks `is_locked_error`, then sleeps and retries or returns the error with a context; on
success it notifies the collector when the flag is `true` and returns the value.
dropped effect: the rollback of a dropped transaction (see `WithTransactionAssumption`), and for
`store_new_key` and `store_new_certificate` the key-id lock release: their closures take a
`KeyIdGuard` (`create_key_entry_internal`, database.rs:1641) and drop it when a later step fails,
and the call drops the guard that the closure returned when the commit fails; the drop locks the
mutex of the key id lock, removes the key id and wakes the waiters, and panics when that mutex is
poisoned (database.rs:629-636). The key id lock is not represented (idealisations I1, I2); a run in
which such a drop panics does not return, and nothing is stated about it.
The call drops the closure `f` it owns (unused when the transaction cannot start, and while a panic
of the closure unwinds). The drop safety is stated here, at these five closure instances, and not
by a premise on the closure type: each captures shared references only (database.rs:1690-1699,
1952-2005, 2031-2054, 2508-2520, 3036-3052), whose drop runs no code. The translated type of the
closure of `load_key_descriptor` is `i64`, also the translated type of a `KeyIdGuard`, whose drop
runs code; a value at this instance is a closure, which a `KeyIdGuard` is not.
Intent: database.rs:1576-1578 and the tests of the callers (database/tests.rs:508, 565).
Domain: those five closures (`unbind_key` with a callback that captures nothing), databases on a
connection of keystore2, first attempts that are final, runs that return, and for a panic of the
closure runs in which the watch point, its drop and the drop of the transaction return; call sites:
database.rs:1690 (`set_deleted_blob`), 1952 (`store_new_key`), 2031 (`store_new_certificate`), 2508
(`unbind_key`), 3036 (`load_key_descriptor`). -/
def WithTransactionContract (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (root : anyhow.Error → ErrRoot) : Prop :=
  WithTransactionAssumption deletedBlobFn walks code begin commit drops dropsTx stock root
    (database.KeystoreDB.with_transaction deletedBlobFn) ∧
  WithTransactionAssumption newKeyFn walks code begin commit drops dropsTx stock root
    (database.KeystoreDB.with_transaction newKeyFn) ∧
  WithTransactionAssumption newCertFn walks code begin commit drops dropsTx stock root
    (database.KeystoreDB.with_transaction newCertFn) ∧
  WithTransactionAssumption descriptorFn walks code begin commit drops dropsTx stock root
    (database.KeystoreDB.with_transaction descriptorFn) ∧
  ∀ (inst : core.ops.function.Fn Unit
      (Keystore2Verify.Permission.KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error)),
    WithTransactionAssumption (unbindFn inst) walks code begin commit drops dropsTx stock root
      (database.KeystoreDB.with_transaction (unbindFn inst))

/-- The successful helper returns a GC hint exactly when its keyentry change affected a row.
`changed` counts the rebind's first UPDATE or the removal's first DELETE (database.rs:1827-1858,
2461-2482). Later statements must succeed for the flag to be returned.
Domain: successful updates of keyentry rows;
call sites: database.rs:2001, 2051, 2329, 2517, 2699, 2759. -/
def RowChangeFlagAssumption {Err : Type} (changed : Nat)
    (result : Result (core.result.Result Bool Err)) : Prop :=
  ∀ b, result = ok (.Ok b) → b = decide (0 < changed)

/-- Unproved assumption about keystore2 code: `KeystoreDB::rebind_alias` (record
`ks2-ext-database-keystoredb-rebind-alias`). `updated` is the count returned by `execute` for the
first UPDATE.
Intent: database.rs:1827-1858.
Domain: successful rebinds; call sites: database.rs:2001, 2051. -/
def RebindAliasFlagContract (updated : rusqlite.transaction.Transaction → database.KeyIdGuard →
    Str → Std.I32 → Std.I64 → database.KeyType → Nat) : Prop :=
  ∀ tx guard a dom ns kt, RowChangeFlagAssumption (updated tx guard a dom ns kt)
    (database.KeystoreDB.rebind_alias tx guard a dom ns kt)

/-- Unproved assumption about keystore2 code: `KeystoreDB::remove_key_rows` (record
`ks2-ext-database-keystoredb-remove-key-rows`). `deleted` is the count returned by `execute` for
the keyentry DELETE.
Intent: database.rs:2461-2482.
Domain: successful keyentry deletions; call sites: database.rs:2329, 2517, 2699, 2759. -/
def RemoveKeyRowsFlagContract (deleted : rusqlite.transaction.Transaction → Std.I64 → Nat) : Prop :=
  ∀ tx id, RowChangeFlagAssumption (deleted tx id) (database.KeystoreDB.remove_key_rows tx id)

/-! ### The steps of `store_new_certificate` -/

/-- `store_new_certificate` creates the entry `g` and stores `cert` as its `CERT_CHAIN` blob. -/
def CertificateBlobStored (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain)
    (ns : Std.I64) (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8)
    (g : database.KeyIdGuard) : Prop :=
  database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) ∧
    database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some cert) none = ok (.Ok ())

/-- `CertificateBlobStored`, then `KeyMetaData::new`, `now` and `add` give `m0`, `t` and `m1`. -/
def CertificateMetadataPrepared (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain)
    (ns : Std.I64) (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8)
    (g : database.KeyIdGuard)
    (m0 : database.KeyMetaData) (t : database.DateTime) (m1 : database.KeyMetaData) : Prop :=
  CertificateBlobStored tx d ns kt u cert g ∧
    database.KeyMetaData.new = ok m0 ∧ database.DateTime.now = ok (.Ok t) ∧
    database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) = ok m1

/-- `CertificateMetadataPrepared`, then `store_in_db` stores the metadata `m1` for `g`. -/
def CertificateMetadataStored (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain)
    (ns : Std.I64) (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8)
    (g : database.KeyIdGuard)
    (m0 : database.KeyMetaData) (t : database.DateTime) (m1 : database.KeyMetaData) : Prop :=
  CertificateMetadataPrepared tx d ns kt u cert g m0 t m1 ∧
    database.KeyMetaData.store_in_db m1 g tx = ok (.Ok ())

/-- With the entry `g`, a later step of `store_new_certificate` returns an error. -/
def CertificateGuardDropRequired (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (cert : Slice Std.U8) (a : String) (g : database.KeyIdGuard) : Prop :=
  (∃ x, database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some cert) none = ok (.Err x)) ∨
  (∃ m0 x, database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some cert) none = ok (.Ok ()) ∧
    database.KeyMetaData.new = ok m0 ∧ database.DateTime.now = ok (.Err x)) ∨
  (∃ m0 t m1 x, database.KeystoreDB.set_blob_internal tx g
      database.SubComponentType.CERT_CHAIN (some cert) none = ok (.Ok ()) ∧
    database.KeyMetaData.new = ok m0 ∧ database.DateTime.now = ok (.Ok t) ∧
    database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) = ok m1 ∧
    database.KeyMetaData.store_in_db m1 g tx = ok (.Err x)) ∨
  (∃ (m0 : database.KeyMetaData) (t : database.DateTime) (m1 : database.KeyMetaData)
      (sa : Str) (x : anyhow.Error),
    database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some cert) none = ok (.Ok ()) ∧
    database.KeyMetaData.new = ok m0 ∧ database.DateTime.now = ok (.Ok t) ∧
    database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) = ok m1 ∧
    database.KeyMetaData.store_in_db m1 g tx = ok (.Ok ()) ∧
    sa.val = ExternalsMore.utf8Bytes a ∧
    database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Err x))

/-! ## Loading a key entry -/

open attestation_key_utils.load_attest_key_blob_and_cert.closure.Insts renaming
  CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError → attestKeyUseFn
open raw_device.KeyMintDevice.lookup_from_desc.closure.Insts renaming
  CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError → rawDeviceAnyFn

/-- The permission callbacks that keystore2 passes to `load_key_entry` in the translated code. Each
constructor is one closure: it captures nothing (type `Unit`), and its result is a function of the
descriptor and the access vector it is called on (and of the caller's SELinux context, which
`check_key_permission` reads). The other callers of `load_key_entry` (security_level.rs:282, 932;
service.rs:149, 205; maintenance.rs:361; super_key.rs:1018) are in functions that the translation
does not extract, so their closures have no Lean type. -/
inductive PermCheckCallback : {T0 : Type} → core.ops.function.Fn T0
    (Keystore2Verify.Permission.KeyDesc × Option permission.KeyPermSet)
    (core.result.Result Unit anyhow.Error) → Prop where
  /-- `|k, av| check_key_permission(KeyPerm::Use, k, &av)` of `load_attest_key_blob_and_cert`
  (attestation_key_utils.rs:112). -/
  | attestKeyUse : PermCheckCallback attestKeyUseFn
  /-- `|_, _| Ok(())` of `KeyMintDevice::lookup_from_desc` (raw_device.rs:156), which loads keys of
  keystore2 itself (`AID_KEYSTORE`). -/
  | rawDeviceAny : PermCheckCallback rawDeviceAnyFn

/-- The descriptor by key id that `load_key_entry_internal` resolves again after it waited for the
key id lock (database.rs:2428-2437): domain `KEY_ID` (4), the namespace `id`, no alias, no blob. -/
def keyIdDescriptor (id : Std.I64) : Keystore2Verify.Permission.KeyDesc :=
  { domain := 4#i32, nspace := id, «alias» := none, blob := none }

/-- The first transaction and its access-tuple read, before the permission callback
(database.rs:2391-2402). Errors here are observed before the caller adds context. -/
structure LoadEntryAccess where
  /-- Outcome of starting the initial transaction before loading the access tuple. -/
  beginTx : database.KeystoreDB → Keystore2Verify.Permission.KeyDesc → database.KeyType →
    utils.AppUid → core.result.Result rusqlite.transaction.Transaction anyhow.Error
  /-- Outcome of beginning the transaction and reading the key access tuple. -/
  read : database.KeystoreDB → Keystore2Verify.Permission.KeyDesc → database.KeyType →
    utils.AppUid → core.result.Result database.KeyAccessInfo anyhow.Error
  resolved : ∀ db key kt uid acc, read db key kt uid = .Ok acc →
    ∃ tx, beginTx db key kt uid = .Ok tx ∧
      rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx = ok db.conn ∧
      database.KeystoreDB.load_access_tuple tx key kt uid = ok (.Ok acc)
  failed : ∀ db key kt uid e, read db key kt uid = .Err e →
    beginTx db key kt uid = .Err e ∨ ∃ tx, beginTx db key kt uid = .Ok tx ∧
      rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx = ok db.conn ∧
      database.KeystoreDB.load_access_tuple tx key kt uid = ok (.Err e)

instance : CoeFun LoadEntryAccess (fun _ => database.KeystoreDB →
    Keystore2Verify.Permission.KeyDesc → database.KeyType → utils.AppUid →
      core.result.Result database.KeyAccessInfo anyhow.Error) := ⟨LoadEntryAccess.read⟩

/-- Returning stages after an unsuccessful nonblocking lock attempt. A rollback failure precedes
the blocking lock. After rollback, the caller acquires the guard for the resolved ID and observes
the outcome of starting a second transaction (database.rs:2415-2427). -/
inductive DeferredLockRun where
  | rollbackFailed (e : anyhow.Error)
  | rolledBackAndLocked (restart : core.result.Result rusqlite.transaction.Transaction anyhow.Error)

/-- The transaction selected for component reads or the failure that prevented selection. -/
inductive LoadEntryTx where
  | first (tx : rusqlite.transaction.Transaction)
  | restartFailed (e : anyhow.Error)
  | restarted (tx : rusqlite.transaction.Transaction)
  | notReached

/-- The nonblocking lock attempt, indexed by the transaction that authorized the key and its ID.
`none` records immediate acquisition. The deferred arm records rollback and blocking acquisition
before starting another transaction. A KEY_ID descriptor already owns its guard. -/
structure LoadEntryPost (_access : LoadEntryAccess) where
  /-- Result of the nonblocking lock attempt (`none` if acquired immediately). -/
  tryLock : rusqlite.transaction.Transaction → Std.I64 → Option DeferredLockRun

/-- Computes which transaction is selected for component reads (or the failure preventing it). -/
def LoadEntryPost.route {access : LoadEntryAccess} (post : LoadEntryPost access)
    (db : database.KeystoreDB) (key : Keystore2Verify.Permission.KeyDesc)
    (kt : database.KeyType) (uid : utils.AppUid) : LoadEntryTx :=
  match access.beginTx db key kt uid, access db key kt uid with
  | .Ok first, .Ok acc =>
    if key.domain = 4#i32 then .first first else
      match post.tryLock first acc.key_id with
      | none => .first first
      | some (.rollbackFailed e) | some (.rolledBackAndLocked (.Err e)) => .restartFailed e
      | some (.rolledBackAndLocked (.Ok tx)) => .restarted tx
  | _, _ => .notReached

instance {access : LoadEntryAccess} : CoeFun (LoadEntryPost access) (fun _ => database.KeystoreDB →
    Keystore2Verify.Permission.KeyDesc → database.KeyType → utils.AppUid → LoadEntryTx) :=
  ⟨LoadEntryPost.route⟩

/-- The observation of the outcome of `tx.commit()` with its context at the end of a run of
`load_key_entry_internal` (database.rs:2450), after it read the key components on `tx`: a function
of the transaction, as an external read is a function of its arguments (idealisation I3). -/
abbrev LoadEntryCommit : Type :=
  rusqlite.transaction.Transaction → core.result.Result Unit anyhow.Error

/-- The run reads the key components of the access tuple `acc` on the transaction `tx` (observation
`post`): `tx` is the first transaction, or the new one, in which resolving the key again by its id
(`keyIdDescriptor`) succeeded. -/
def LoadEntryReadTx {access : LoadEntryAccess} (post : LoadEntryPost access)
    (self : database.KeystoreDB)
    (key : Keystore2Verify.Permission.KeyDesc) (kt : database.KeyType) (uid : utils.AppUid)
    (acc : database.KeyAccessInfo) (tx : rusqlite.transaction.Transaction) : Prop :=
  access self key kt uid = .Ok acc ∧
    (post self key kt uid = .first tx ∨
      (post self key kt uid = .restarted tx ∧
        ∃ acc', database.KeystoreDB.load_access_tuple tx (keyIdDescriptor acc.key_id) kt uid =
          ok (.Ok acc')))

/-- What a guard and an entry `x` returned by `load_key_entry_internal` come from, with the
observations `access`, `post` and `commitTx` (see `LoadKeyEntryInternalAssumption`): the access
tuple resolved to `acc`, the callback returned `Ok` on its descriptor and access vector, the guard
and the entry have the key id of `acc`, and the entry is what `load_key_components` returned for
that key id and the load bits `lb` on the transaction `tx` where the run read it
(`LoadEntryReadTx`), a transaction on the connection of `self`, whose commit then succeeded. -/
def LoadedEntryOf {T0 : Type}
    (inst : core.ops.function.Fn T0
      (Keystore2Verify.Permission.KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : LoadEntryAccess)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit)
    (self : database.KeystoreDB) (key : Keystore2Verify.Permission.KeyDesc)
    (kt : database.KeyType) (lb : database.KeyEntryLoadBits) (uid : utils.AppUid) (cp : T0)
    (x : database.KeyIdGuard × database.KeyEntry) : Prop :=
  ∃ acc, access self key kt uid = .Ok acc ∧
    inst.call cp (acc.descriptor, acc.vector) = ok (.Ok ()) ∧
    x.1 = acc.key_id ∧ x.2.id = acc.key_id ∧
    ∃ tx, rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx =
        ok self.conn ∧ LoadEntryReadTx post self key kt uid acc tx ∧
      database.KeystoreDB.load_key_components tx lb acc.key_id = ok (.Ok x.2) ∧
      commitTx tx = .Ok ()

/-- Authorization for the guard and entry on their component-reading transaction. The access
tuple belongs to the same key and caller at the read.
Intent: the access-control requirement on database.rs:2339-2343 and 2399-2402. -/
def AuthorizedComponentRead {T : Type}
    (inst : core.ops.function.Fn T
      (Keystore2Verify.Permission.KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : LoadEntryAccess) (post : LoadEntryPost access) (db : database.KeystoreDB)
    (key : Keystore2Verify.Permission.KeyDesc) (kt : database.KeyType)
    (lb : database.KeyEntryLoadBits) (uid : utils.AppUid) (cp : T)
    (x : database.KeyIdGuard × database.KeyEntry) : Prop :=
  ∃ (tx : rusqlite.transaction.Transaction) (current : database.KeyAccessInfo),
    x.1 = x.2.id ∧ current.key_id = x.1 ∧
    ((post db key kt uid = .first tx ∧
        database.KeystoreDB.load_access_tuple tx key kt uid = ok (.Ok current)) ∨
     (post db key kt uid = .restarted tx ∧
        database.KeystoreDB.load_access_tuple tx (keyIdDescriptor x.1) kt uid = ok (.Ok current))) ∧
    database.KeystoreDB.load_key_components tx lb x.1 = ok (.Ok x.2) ∧
    inst.call cp (current.descriptor, current.vector) = ok (.Ok ())

/-- Where an error `e` returned by `load_key_entry_internal` comes from, with the observations
`access`, `post` and `commitTx` and the root classifier `root`: its root cause is that of one
observed failure, in the order of the Rust source: starting the first transaction or resolving the
access tuple (`access`); the permission callback on the resolved tuple; after the callback accepted
it, rolling back the first transaction or starting the new one (`post` is `restartFailed`),
resolving the key again by its id in the new transaction (`keyIdDescriptor`), `load_key_components`
on the transaction where the run reads it, or the commit of that transaction (`commitTx`), each on a
transaction on the connection of `self`. -/
def LoadEntryErrorFrom {T0 : Type}
    (inst : core.ops.function.Fn T0
      (Keystore2Verify.Permission.KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : LoadEntryAccess)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit)
    (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : Keystore2Verify.Permission.KeyDesc)
    (kt : database.KeyType) (lb : database.KeyEntryLoadBits) (uid : utils.AppUid) (cp : T0)
    (e : anyhow.Error) : Prop :=
  (∃ e0, access self key kt uid = .Err e0 ∧ root e = root e0) ∨
  ∃ acc, access self key kt uid = .Ok acc ∧
    ((∃ e0, inst.call cp (acc.descriptor, acc.vector) = ok (.Err e0) ∧ root e = root e0) ∨
     (inst.call cp (acc.descriptor, acc.vector) = ok (.Ok ()) ∧
      ((∃ e0, post self key kt uid = .restartFailed e0 ∧ root e = root e0) ∨
       (∃ tx e0, post self key kt uid = .restarted tx ∧
          rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx =
            ok self.conn ∧
          database.KeystoreDB.load_access_tuple tx (keyIdDescriptor acc.key_id) kt uid =
            ok (.Err e0) ∧ root e = root e0) ∨
       (∃ tx, rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx =
            ok self.conn ∧ LoadEntryReadTx post self key kt uid acc tx ∧
          ((∃ e0, database.KeystoreDB.load_key_components tx lb acc.key_id = ok (.Err e0) ∧
              root e = root e0) ∨
           (∃ ent e0, database.KeystoreDB.load_key_components tx lb acc.key_id = ok (.Ok ent) ∧
              commitTx tx = .Err e0 ∧ root e = root e0))))))

/-- What a run of `load_key_entry_internal` that returns `r` does after the permission callback
accepted the access tuple `acc` (database.rs:2402-2452), with the observations `post` and `commitTx`
and the root classifier `root`: a failure of rolling back or restarting, of resolving the key again
by its id in the new transaction, of `load_key_components` on the transaction where the run reads
it, or of its commit, is returned with its root cause; when the components are read and the commit
succeeds, the result is the guard of the key id of `acc` and the entry read. -/
def LoadEntryAfterCheck {access : LoadEntryAccess} (post : LoadEntryPost access)
    (commitTx : LoadEntryCommit)
    (root : anyhow.Error → ErrRoot) (self : database.KeystoreDB)
    (key : Keystore2Verify.Permission.KeyDesc) (kt : database.KeyType)
    (lb : database.KeyEntryLoadBits) (uid : utils.AppUid) (acc : database.KeyAccessInfo)
    (r : core.result.Result (database.KeyIdGuard × database.KeyEntry) anyhow.Error) : Prop :=
  (∀ e, post self key kt uid = .restartFailed e → ∃ e', r = .Err e' ∧ root e' = root e) ∧
  (∀ tx e, post self key kt uid = .restarted tx →
    database.KeystoreDB.load_access_tuple tx (keyIdDescriptor acc.key_id) kt uid = ok (.Err e) →
    ∃ e', r = .Err e' ∧ root e' = root e) ∧
  (∀ tx, LoadEntryReadTx post self key kt uid acc tx →
    (∀ e, database.KeystoreDB.load_key_components tx lb acc.key_id = ok (.Err e) →
      ∃ e', r = .Err e' ∧ root e' = root e) ∧
    (∀ ent, database.KeystoreDB.load_key_components tx lb acc.key_id = ok (.Ok ent) →
      (∀ e, commitTx tx = .Err e → ∃ e', r = .Err e' ∧ root e' = root e) ∧
      (commitTx tx = .Ok () → r = .Ok (acc.key_id, ent))))

/-- Unproved assumption about keystore2 code: `KeystoreDB::load_key_entry_internal`
(database.rs:2375-2455), over the permission callback instance `inst`, the observations `access`,
`post` and `commitTx`, the root classifier `root` and the function `internal`. `access` is the
outcome of the first two steps on the database, the descriptor, the key type and the caller:
starting the first transaction (`unchecked_transaction`, database.rs:2391-2394) and, in it,
resolving the access tuple with `load_access_tuple` (database.rs:2397), each with its context; it is
`Err` when either step fails. `post` says where the run reads the key components after the callback
accepted the tuple (`LoadEntryTx`: on the first transaction; a failed rollback or restart; or a new
transaction), and `commitTx` is the outcome of the commit of that transaction (database.rs:2450).
When the call returns:
* the database it returns keeps the `gc` and `perboot` of `self` (`DbFrame`);
* if it returns a guard and an entry `x`, `LoadedEntryOf` holds: the access tuple was resolved, the
  callback returned `Ok` on its descriptor and access vector, the guard and the entry have the key
  id of that tuple, the entry is what `load_key_components` returned for that key id and the load
  bits on the transaction where the run read it, on the connection of `self`, and its commit
  succeeded;
* if it returns an error, `LoadEntryErrorFrom` says which observed failure it comes from (its root
  cause is kept);
* if starting the transaction or resolving the access tuple fails with `e`, the result is an error
  with the root cause of `e`;
* if the access tuple is resolved and the callback returns an error `e` on it, the result is an
  error with the root cause of `e`: no key data is returned;
* if the callback returns `Ok`, `LoadEntryAfterCheck` holds: each later failure is returned with its
  root cause, and when the components are read and the commit succeeds the result is `Ok` of the
  guard of the key id and the entry.
Security-relevant: this is the permission check before a key is loaded. Not represented: the key id
lock (idealisations I1, I2): its acquisition (database.rs:2387, 2415, 2421), its release when the
guard drops, and the wait for it (database.rs:2421); which way a run goes after the check is the
observation `post`. Nothing is said about runs that do not return (waiting for the key id lock, a
panic of the callback, or a panic of `KeyIdLockDb::get`, `try_get` or `Drop for KeyIdGuard` on a
poisoned mutex, database.rs:598-619, 629-636).
Intent: the doc comment database.rs:2339-2343 (the callback verifies the access tuple read by
`load_access_tuple`; the load bits select the blobs loaded), the comments database.rs:2399-2400
("It is vital that we return here if the permission is denied") and 2403-2416 (after the wait the
key is loaded again by its id, in a new transaction), the code database.rs:2447-2452 (the entry is
returned only after the commit), the struct database.rs:823-827 (the fields `gc` and `perboot` are
not assigned), the tests `test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508-534:
the load bits decide the blobs returned; an unbound key gives `KEY_NOT_FOUND`) and
`test_insert_and_load_full_keyentry_domain_app_concurrently` (database/tests.rs:1237), and the
integration test keystore2/tests/grant_key.rs:135-147 (denial for an empty access vector).
Domain: the callbacks in `PermCheckCallback`, every descriptor and caller, runs that return;
call sites: database.rs:2355 (through `LoadKeyEntryInternalContract`). -/
def LoadKeyEntryInternalAssumption {T0 : Type}
    (inst : core.ops.function.Fn T0
      (Keystore2Verify.Permission.KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : LoadEntryAccess)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit)
    (root : anyhow.Error → ErrRoot)
    (internal : database.KeystoreDB → Keystore2Verify.Permission.KeyDesc → database.KeyType →
      database.KeyEntryLoadBits → utils.AppUid → T0 →
      Result ((core.result.Result (database.KeyIdGuard × database.KeyEntry) anyhow.Error) ×
        database.KeystoreDB)) : Prop :=
  ∀ self key kt lb uid cp r self1, internal self key kt lb uid cp = ok (r, self1) →
    DbFrame self self1 ∧
    (∀ x, r = .Ok x → LoadedEntryOf inst access post commitTx self key kt lb uid cp x) ∧
    (∀ e, r = .Err e → LoadEntryErrorFrom inst access post commitTx root self key kt lb uid cp e) ∧
    (∀ e, access self key kt uid = .Err e → ∃ e', r = .Err e' ∧ root e' = root e) ∧
    (∀ acc, access self key kt uid = .Ok acc →
      (∀ e, inst.call cp (acc.descriptor, acc.vector) = ok (.Err e) →
        ∃ e', r = .Err e' ∧ root e' = root e) ∧
      (inst.call cp (acc.descriptor, acc.vector) = ok (.Ok ()) →
        LoadEntryAfterCheck post commitTx root self key kt lb uid acc r))

/-- Unproved assumption about keystore2 code: `KeystoreDB::load_key_entry_internal` (record
`ks2-ext-database-keystoredb-load-key-entry-internal`), the contract
`LoadKeyEntryInternalAssumption` at the opaque function, for the permission callbacks that keystore2
passes in the translated code (`PermCheckCallback`). A callback whose answer depends on state that
its arguments do not carry (the key id lock, for example) is outside the domain. Security-relevant.
Intent: database.rs:2339-2343, 2399-2400, 2403-2416, 2447-2452, 823-827; database/tests.rs:508-534,
1237; keystore2/tests/grant_key.rs:135-147.
Domain: the callbacks in `PermCheckCallback`, runs that return; call sites: database.rs:2355
(`load_key_entry`). -/
def LoadKeyEntryInternalContract
    (access : LoadEntryAccess)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit)
    (root : anyhow.Error → ErrRoot) : Prop :=
  ∀ (T0 : Type) (inst : core.ops.function.Fn T0
      (Keystore2Verify.Permission.KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error)),
    PermCheckCallback inst →
    LoadKeyEntryInternalAssumption inst access post commitTx root
      (database.KeystoreDB.load_key_entry_internal inst)

/-! ## The blobs of a key -/

/-- A row of `persistent.blobentry` of one key, as `load_blob_components` reads it: the id, the
subcomponent type and the blob, `none` when the cell holds no blob. The column `blob` can be SQL
`NULL` (database.rs:1080-1086 declares it without `NOT NULL`, and `set_blob_internal` stores `NULL`
for a missing blob); reading such a cell as a blob is an error, and a row whose blob is not loaded
is not read. -/
abbrev BlobEntryRow : Type :=
  Std.I64 × database.SubComponentType × Option (alloc.vec.Vec Std.U8)

/-- `r` is the newest row of the subcomponent type `t` in `rows`: it is a row of that type, and no
row of that type has a larger id. -/
def NewestOf (rows : List BlobEntryRow) (t : database.SubComponentType) (r : BlobEntryRow) :
    Prop :=
  r ∈ rows ∧ r.2.1 = t ∧ ∀ r' ∈ rows, r'.2.1 = t → r'.1.val ≤ r.1.val

/-- What `load_blob_components` returns for the rows `rows` of a key, in the transaction `tx`, with
the load bits `km` (KeyMint blob) and `pub` (public certificates): every row has a known
subcomponent type; the flag is `true` exactly when there is a KeyMint blob row, loaded or not; the
key blob is present exactly when `km` is set and there is a KeyMint blob row, and it is the blob of
the newest such row (which holds a blob) with the metadata loaded for that row's id; the certificate
and the certificate chain are present exactly when `pub` is set and there is a row of that type,
and each is the blob of the newest row of its type. -/
def BlobComponentsOf (rows : List BlobEntryRow) (tx : rusqlite.transaction.Transaction)
    (km pub : Bool) (res : BlobComponents) : Prop :=
  (∀ r ∈ rows, r.2.1 = database.SubComponentType.KEY_BLOB ∨
    r.2.1 = database.SubComponentType.CERT ∨ r.2.1 = database.SubComponentType.CERT_CHAIN) ∧
  (res.1 = true ↔ ∃ r ∈ rows, r.2.1 = database.SubComponentType.KEY_BLOB) ∧
  (res.2.1 = none ↔
    (km = false ∨ ¬ ∃ r ∈ rows, r.2.1 = database.SubComponentType.KEY_BLOB)) ∧
  (∀ b md, res.2.1 = some (b, md) → ∃ id,
    NewestOf rows database.SubComponentType.KEY_BLOB
      (id, database.SubComponentType.KEY_BLOB, some b) ∧
    database.BlobMetaData.load_from_db id tx = ok (.Ok md)) ∧
  (res.2.2.1 = none ↔ (pub = false ∨ ¬ ∃ r ∈ rows, r.2.1 = database.SubComponentType.CERT)) ∧
  (∀ c, res.2.2.1 = some c → ∃ id,
    NewestOf rows database.SubComponentType.CERT (id, database.SubComponentType.CERT, some c)) ∧
  (res.2.2.2 = none ↔
    (pub = false ∨ ¬ ∃ r ∈ rows, r.2.1 = database.SubComponentType.CERT_CHAIN)) ∧
  (∀ c, res.2.2.2 = some c → ∃ id,
    NewestOf rows database.SubComponentType.CERT_CHAIN
      (id, database.SubComponentType.CERT_CHAIN, some c))

/-- The subcomponent type `t` is one that `load_blob_components` knows: `KEY_BLOB`, `CERT` or
`CERT_CHAIN` (database.rs:2238-2253). -/
def KnownSubcomponent (t : database.SubComponentType) : Prop :=
  t = database.SubComponentType.KEY_BLOB ∨ t = database.SubComponentType.CERT ∨
    t = database.SubComponentType.CERT_CHAIN

/-- The blobs that `load_blob_components` reads, for the load bits `km` and `pub`, are present: the
newest row of each type whose blob is loaded (`KEY_BLOB` when `km` is set; `CERT` and `CERT_CHAIN`
when `pub` is set) holds a blob, not `NULL` or a value of another SQL type. -/
def LoadedBlobsPresent (rows : List BlobEntryRow) (km pub : Bool) : Prop :=
  ∀ r, NewestOf rows r.2.1 r →
    (r.2.1 = database.SubComponentType.KEY_BLOB ∧ km = true) ∨
      ((r.2.1 = database.SubComponentType.CERT ∨ r.2.1 = database.SubComponentType.CERT_CHAIN) ∧
        pub = true) →
    r.2.2.isSome

/-- The selected groups of the blob query and the first reached failure of their type decoder.
`reached` records a failure after earlier groups have been processed. An earlier query or blob data
read can fail before the type decoder is reached. On a stable walk, `cause` returns the first
`rusqlite::Error` in the result's cause chain, or `none` if the walk encounters none. -/
structure BlobTypeReads (decodes : rusqlite.transaction.Transaction → Std.I64 → Prop) where
  /-- Rows returned by the grouped blob query for `(tx, key_id)`. -/
  groups : rusqlite.transaction.Transaction → Std.I64 → List rusqlite.row.Row
  /-- First reached `SubComponentType` column decoding failure for `(tx, key_id, load_bits)`. -/
  reached : rusqlite.transaction.Transaction → Std.I64 → database.KeyEntryLoadBits →
    Option (rusqlite.row.Row × rusqlite.error.Error)
  /-- First `rusqlite::Error` encountered when walking an `anyhow::Error`'s cause chain. -/
  cause : anyhow.Error → Option rusqlite.error.Error
  read : ∀ tx id lb row sql, reached tx id lb = some (row, sql) →
    row ∈ groups tx id ∧ ¬ decodes tx id ∧
    rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
      database.SubComponentType.Insts.RusqliteTypesFrom_sqlFromSql row 1#usize = ok (.Err sql)

instance {decodes} : CoeFun (BlobTypeReads decodes)
    (fun _ => rusqlite.transaction.Transaction → Std.I64 → Prop) :=
  ⟨fun reads tx id => ∃ row ∈ reads.groups tx id, ∃ sql,
    rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
      database.SubComponentType.Insts.RusqliteTypesFrom_sqlFromSql row 1#usize = ok (.Err sql)⟩

/-- A stable cause-chain walk preserves both the SQL cause and its classified root across the
string context added by `load_key_components`.
Domain: a stable returning walk on the observed blob error; call sites: database.rs:2779. -/
abbrev BlobErrorContextSpec (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (cause : anyhow.Error → Option rusqlite.error.Error) : Prop :=
  ExternalsMore.WalkedContextAssumption walks (fun e => (root e, cause e))
    (fun e => (root e, cause e))
    (core.result.Result.Insts.AnyhowContext.context (T := BlobComponents)
      anyhow.Error.Insts.AnyhowContextExtStdError
      (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay))

/-- Unproved assumption about keystore2 code: `KeystoreDB::load_blob_components`
(database.rs:2216-2271), over the observations `stock` (see `KeystoreConn`), `sqlOwn`, `rows`,
`scanOk`, `decodes`, `typeFails` and `intact`, the root classifier `root` and the function `lbc`.
`rows tx key_id` lists the rows of `persistent.blobentry` whose `keyentryid` is the key id, as the
transaction sees them.
`intact tx` observes that the database file that `tx` reads is intact: each index of
`persistent.blobentry` has exactly one entry for each row of the table, with the values of that
row, as SQLite's `PRAGMA integrity_check` checks (libsqlite3-sys 0.30.1 `sqlite3/sqlite3.c`
140758-140779, "row … missing from index"). SQLite can answer the query through the index
`blobentry_keyentryid_index` (database.rs:1091-1096); on a file whose index lacks the entry of a
row, the query does not see that row, and the result is not that of `rows`. keystore2 assumes an
intact database file; a corrupted file is ambient state that the model does not represent, and
nothing is stated about it.
`decodes tx key_id` observes that each of these rows can be listed as a `BlobEntryRow`: its `id` is
an SQLite integer, and its `subcomponent_type` is an SQLite integer in the range of `u32`, which is
what `row.get(1)` at `SubComponentType` reads (database.rs:787-790, 2236-2237). A cell of another
kind (`NULL`, a negative integer or one above `u32::MAX`, text, a real, a blob) makes that read
return an error (`InvalidColumnType`, `IntegralValueOutOfRange`) before the type of the row is
looked at; such a row has no `BlobEntryRow`, and `rows` then lists the rows of the key only in part.
`typeFails tx key_id` observes that a row of the key has a `subcomponent_type` cell that is `NULL`,
text, a blob, or an integer outside the range of `u32` (a row of keystore2's table with the type
`-1`, for example). Such a cell compares equal only to cells that fail too (a real compares equal
to an integer of the same value, and reading a real as `u32` fails), so the group of rows whose
type equals it gives a row whose read of the type fails; a row whose type fails does not decode.
`scanOk tx key_id` observes that SQLite prepares and runs the query for the key id and gives each
of its rows without an SQLite error (busy, locked, I/O, corruption). For load bits whose `load_km`
and `load_public` are `km` and `pub`, when the call returns:
* if it returns `Ok res` and every row of the key decodes, `res` is what `BlobComponentsOf` says:
  per subcomponent type the newest row (the query groups by type and takes `MAX(id)`), filtered by
  the load bits, and the flag of a KeyMint blob row. A row whose blob is not loaded can hold `NULL`
  (with the load bits `NONE` a key blob row sets the flag and is not read). A row that does not
  decode can still be returned without an error, as the call reads the id and the blob of a row
  only when the load bits select it (an id of type text sorts above every integer, so it is the
  `MAX(id)` of its type): then `rows` misses that row, and nothing is stated about `res`;
* if SQLite gives the rows without an error, every row of the key decodes and has a known type, no
  type cell fails (`typeFails`), the blobs that are loaded are present, and, when `km` is set, the
  metadata of the newest key blob row loads (`BlobMetaData::load_from_db` returns `Ok`), the result
  is `Ok` of what `BlobComponentsOf` says: no read in the loop and no read of the metadata fails
  (with the load bits `NONE` and no blob row, nothing is read at all);
* if a type cell fails (`typeFails`), the result is an error: the read of that type fails before
  the load bits are looked at (database.rs:2236-2237), and every other failure is an error too;
  the actual failing stage depends on the order of the groups. The enclosing
  `LoadBlobComponentsAssumption` also retains the exact conversion error of a reached type read;
* if a row has a type that is not known (`KnownSubcomponent`), the result is an error; when SQLite
  gives the rows without an error, every row of the key decodes, and the blobs that are loaded are
  present (`LoadedBlobsPresent`), its root cause is the keystore2 error `SYSTEM_ERROR`
  (`KsError::sys()`, database.rs:2256);
* if every row of the key decodes, the rows have distinct ids, every row has a known type and a
  blob that is loaded is missing, the result is an error; when SQLite gives the rows without an
  error, its root cause is the `rusqlite` error of reading that cell as a blob
  (`InvalidColumnType`, which has no source), of class `other`;
* if every row of the key decodes, every row has a known type, the blobs that are loaded are
  present, `km` is set and reading the metadata of the newest key blob row returns an error `x`
  (`BlobMetaData::load_from_db`, database.rs:2262-2266), the result is an error; when SQLite gives
  the rows without an error, its root cause is that of `x`.
SQLite gives the rows of a `GROUP BY` in an order that the query does not fix, so with two failing
rows the first one decides the root cause, and an SQLite error decides it when there is one: these
cases state the root cause only when one failure is possible. A row that does not decode is such a
failure, and then only the error is stated; where a row of the key does not decode, the contract
states no more than that an unknown type gives an error: such a row is in the group of the rows
whose type compares equal to its own (a real `0.0` with an integer `0`) and can be its `MAX(id)`.
Distinct ids: the newest row of a type is the one with the largest id, and two rows with that id
both satisfy `NewestOf`; SQLite then takes the blob of one of them, so a `NULL` blob in the other
need not make the call fail. keystore2's schema makes `id` the `INTEGER PRIMARY KEY` of the table
(database.rs:1080-1086), so its ids are distinct; a table of another schema that `init_tables`
keeps (`CREATE TABLE IF NOT EXISTS`) can repeat an id. On a table that keystore2 created and wrote,
the ids are distinct and every row decodes: `SubComponentType` has a private field and three
constants (database.rs:771-778), and `set_blob_internal` inserts the type it is given
(database.rs:1725-1729).
Stated only for a transaction on a connection of keystore2 (`OnKeystoreConn stock`) of the class
`sqlOwn`. `sqlOwn tx` observes the cause on which the result of the query depends: on the
connection of `tx`, SQLite evaluates this query (database.rs:2221-2228) with its own `MAX`,
comparison and grouping, through the current schema of the database file, in which
`persistent.blobentry` is the ordinary table that `init_tables` creates (database.rs:1080-1089),
whose rows store the values that the query reads (`CREATE TABLE IF NOT EXISTS` keeps an object of
another kind with the same name, such as a view that computes a column), and nothing registered
on the connection or for the process replaces them (an SQL function or a collation, also one that
an auto-extension registers on each new connection; a schema that the connection loaded earlier and
still uses, whose columns SQLite reads by their position). With SQLite's own `MAX`, the other
columns of a group come from its row with the largest id: the newest row is a conclusion of this
contract, not part of `sqlOwn`. keystore2 registers none of these and opens its connections on the
file that `init_tables` sets up; what is registered and which schema a connection uses is SQLite
state that the model does not represent, so `sqlOwn` is an observation, as `stock` is.
Intent: the query database.rs:2221-2228 and the code database.rs:2234-2267 (`has_km_blob` is set
before the load bits are looked at; an unknown type is `Err(KsError::sys())`, database.rs:2256;
`?` passes the errors of the reads and of `load_from_db` on, and the function returns `Ok` after
the loop and the metadata read, database.rs:2269), the test
`test_insert_and_load_certificate_entry_domain_app` (database/tests.rs:565-598: a `PUBLIC` load of
a certificate entry succeeds and is a pure certificate with the chain and no certificate) and the
test `test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508).
Domain: every key id and load bits, transactions on a connection of keystore2 (`OnKeystoreConn`)
of the class `sqlOwn` whose database file is intact (`intact`), the missing-blob case for rows with
distinct ids, the result of a success, the success, the missing-blob case, the metadata error and
the root causes for tables whose rows of the key decode, runs that return; call sites:
database.rs:2779 (through `LoadBlobComponentsContract`). -/
def LoadBlobComponentRows (stock : rusqlite.Connection → Prop)
    (sqlOwn : rusqlite.transaction.Transaction → Prop)
    (rows : rusqlite.transaction.Transaction → Std.I64 → List BlobEntryRow)
    (scanOk decodes : rusqlite.transaction.Transaction → Std.I64 → Prop)
    (typeFails : BlobTypeReads decodes)
    (intact : rusqlite.transaction.Transaction → Prop)
    (root : anyhow.Error → ErrRoot)
    (lbc : Std.I64 → database.KeyEntryLoadBits → rusqlite.transaction.Transaction →
      Result (core.result.Result BlobComponents anyhow.Error)) : Prop :=
  ∀ key_id lb tx km pub r, OnKeystoreConn stock tx → sqlOwn tx → intact tx →
    database.KeyEntryLoadBits.load_km lb = ok km →
    database.KeyEntryLoadBits.load_public lb = ok pub →
    lbc key_id lb tx = ok r →
    (decodes tx key_id → ∀ res, r = .Ok res → BlobComponentsOf (rows tx key_id) tx km pub res) ∧
    (scanOk tx key_id → decodes tx key_id → ¬ typeFails tx key_id →
      (∀ row ∈ rows tx key_id, KnownSubcomponent row.2.1) →
      LoadedBlobsPresent (rows tx key_id) km pub →
      (km = true → ∀ id b, NewestOf (rows tx key_id) database.SubComponentType.KEY_BLOB
          (id, database.SubComponentType.KEY_BLOB, some b) →
        ∃ md, database.BlobMetaData.load_from_db id tx = ok (.Ok md)) →
      ∃ res, r = .Ok res ∧ BlobComponentsOf (rows tx key_id) tx km pub res) ∧
    (typeFails tx key_id → ∃ e, r = .Err e) ∧
    ((∃ row ∈ rows tx key_id, ¬ KnownSubcomponent row.2.1) →
      ∃ e, r = .Err e ∧ (scanOk tx key_id → decodes tx key_id →
        LoadedBlobsPresent (rows tx key_id) km pub →
        root e = ErrRoot.ks Keystore2Verify.Permission.sysError)) ∧
    (decodes tx key_id → ((rows tx key_id).map Prod.fst).Nodup →
      (∀ row ∈ rows tx key_id, KnownSubcomponent row.2.1) →
      ¬ LoadedBlobsPresent (rows tx key_id) km pub →
      ∃ e, r = .Err e ∧ (scanOk tx key_id → root e = ErrRoot.other)) ∧
    (decodes tx key_id → (∀ row ∈ rows tx key_id, KnownSubcomponent row.2.1) →
      LoadedBlobsPresent (rows tx key_id) km pub → km = true →
      ∀ id b x, NewestOf (rows tx key_id) database.SubComponentType.KEY_BLOB
          (id, database.SubComponentType.KEY_BLOB, some b) →
        database.BlobMetaData.load_from_db id tx = ok (.Err x) →
        ∃ e, r = .Err e ∧ (scanOk tx key_id → root e = root x))

/-- The row and metadata clauses plus the first reached type-conversion error. The returned
anyhow error retains that exact rusqlite error in its chain. Its root belongs to the non-keystore
class for InvalidColumnType or IntegralValueOutOfRange.
Intent: database.rs:787-790 and 2236-2237.
Domain: returning scans on an intact keystore connection; call sites: database.rs:2779. -/
def LoadBlobComponentsAssumption (stock : rusqlite.Connection → Prop)
    (sqlOwn : rusqlite.transaction.Transaction → Prop)
    (rows : rusqlite.transaction.Transaction → Std.I64 → List BlobEntryRow)
    (scanOk decodes : rusqlite.transaction.Transaction → Std.I64 → Prop)
    (typeFails : BlobTypeReads decodes)
    (intact : rusqlite.transaction.Transaction → Prop)
    (root : anyhow.Error → ErrRoot)
    (lbc : Std.I64 → database.KeyEntryLoadBits → rusqlite.transaction.Transaction →
      Result (core.result.Result BlobComponents anyhow.Error)) : Prop :=
  LoadBlobComponentRows stock sqlOwn rows scanOk decodes typeFails intact root lbc ∧
  ∀ id lb tx row sql r, OnKeystoreConn stock tx → sqlOwn tx → intact tx →
    typeFails.reached tx id lb = some (row, sql) → lbc id lb tx = ok r →
    ∃ e, r = .Err e ∧ typeFails.cause e = some sql ∧ root e = .other

/-- Unproved assumption about keystore2 code: `KeystoreDB::load_blob_components` (record
`ks2-ext-database-keystoredb-load-blob-components`), the contract `LoadBlobComponentsAssumption` at
the opaque function.
Intent: database.rs:2221-2228, 2234-2269; database/tests.rs:508, 565-598.
Domain: transactions on a connection of keystore2 of the class `sqlOwn` (SQLite's own `MAX`,
comparison and grouping, through the file's current schema) whose database file is intact, the
missing-blob case for rows with distinct ids, the result of a success, the success, the
missing-blob case, the metadata error and the root causes for tables whose rows of the key decode,
runs that return;
call sites: database.rs:2779 (`load_key_components`). -/
def LoadBlobComponentsContract (stock : rusqlite.Connection → Prop)
    (sqlOwn : rusqlite.transaction.Transaction → Prop)
    (rows : rusqlite.transaction.Transaction → Std.I64 → List BlobEntryRow)
    (scanOk decodes : rusqlite.transaction.Transaction → Std.I64 → Prop)
    (typeFails : BlobTypeReads decodes)
    (intact : rusqlite.transaction.Transaction → Prop)
    (root : anyhow.Error → ErrRoot) : Prop :=
  LoadBlobComponentsAssumption stock sqlOwn rows scanOk decodes typeFails intact root
    database.KeystoreDB.load_blob_components

/-- In `load_key_components`, the metadata read returns `Ok` and the blob read returns `Ok b`. -/
def KeyBlobsLoaded (tx : rusqlite.transaction.Transaction) (load_bits : database.KeyEntryLoadBits)
    (key_id : Std.I64) (b : BlobComponents) : Prop :=
  ∃ m, database.KeyMetaData.load_from_db key_id tx = ok (.Ok m) ∧
    database.KeystoreDB.load_blob_components key_id load_bits tx = ok (.Ok b)

/-- In `load_key_components`, the first two reads return `Ok` and the parameter read `Ok ps`. -/
def KeyParametersLoaded (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (ps : alloc.vec.Vec key_parameter.KeyParameter) : Prop :=
  ∃ b, KeyBlobsLoaded tx load_bits key_id b ∧
    database.KeystoreDB.load_key_parameters key_id tx = ok (.Ok ps)

/-- The four reads of `load_key_components` return `Ok`, and `ent` is the entry built from them. -/
def KeyComponentsLoaded (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64) (ent : database.KeyEntry) : Prop :=
  ∃ m has kbi cert chain ps u,
    database.KeyMetaData.load_from_db key_id tx = ok (.Ok m) ∧
    database.KeystoreDB.load_blob_components key_id load_bits tx =
      ok (.Ok (has, kbi, cert, chain)) ∧
    database.KeystoreDB.load_key_parameters key_id tx = ok (.Ok ps) ∧
    database.KeystoreDB.get_key_km_uuid tx key_id = ok (.Ok u) ∧
    ent = { id := key_id, key_blob_info := kbi, cert := cert, cert_chain := chain,
            km_uuid := u, parameters := ps, metadata := m, pure_cert := (¬ has) }

/-! ## Storage sizes -/

/-- The two column reads of the first row of the size query (database.rs:1220).
An error in column zero prevents the read of column one. Only the successful pair reaches commit. -/
noncomputable abbrev sizeColumn := rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
  I32.Insts.RusqliteTypesFrom_sqlFromSql

/-- Ordered execution of the two column reads and subsequent commit on a table-size row. -/
inductive TableSizeRowRun (row : rusqlite.row.Row) where
  | firstFailed (e : rusqlite.error.Error) (read : sizeColumn row 0#usize = ok (.Err e))
  | secondFailed (a : Std.I32) (e : rusqlite.error.Error)
      (total : sizeColumn row 0#usize = ok (.Ok a))
      (unused : sizeColumn row 1#usize = ok (.Err e))
  | decoded (a b : Std.I32) (total : sizeColumn row 0#usize = ok (.Ok a))
      (unused : sizeColumn row 1#usize = ok (.Ok b))
      (commit : core.result.Result Unit anyhow.Error)

/-- The selected first row belongs to this query attempt. An error before a row is read
includes transaction start, query failure and no first row. -/
inductive TableSizeAttempt where
  | beforeRow (e : anyhow.Error)
  | selected (row : rusqlite.row.Row) (run : TableSizeRowRun row)

/-- A column failure retains the actual `Row::get` error before the string context is
added. Errors at begin, query or commit already have their transaction contexts. -/
inductive TableSizeFailure where
  | column (sql : rusqlite.error.Error)
  | transaction (e : anyhow.Error)

/-- Summarizes a `TableSizeAttempt` as either decoded `(total, unused)` sizes or a failure. -/
def TableSizeAttempt.outcome :
    TableSizeAttempt → core.result.Result (Std.I32 × Std.I32) TableSizeFailure
  | .beforeRow e => .Err (.transaction e)
  | .selected _ (.firstFailed e _) | .selected _ (.secondFailed _ e _ _) => .Err (.column e)
  | .selected _ (.decoded a b _ _ (.Ok ())) => .Ok (a, b)
  | .selected _ (.decoded _ _ _ _ (.Err e)) => .Err (.transaction e)

/-- The first attempt on the database and the given SQL arguments. The SQL observations
classify the source error on a stable cause walk. `cause` reads the first rusqlite error
in the contextual error's cause chain. -/
structure TableSizeFirst where
  /-- First transaction attempt on `(db, query, params)`. -/
  attempt : database.KeystoreDB → Str → Slice Str → TableSizeAttempt
  /-- Whether a `rusqlite::Error` has a stable returning cause-chain walk. -/
  walksSql : rusqlite.error.Error → Prop
  /-- Root-cause classification of a `rusqlite::Error`. -/
  rootSql : rusqlite.error.Error → ErrRoot
  /-- SQLite retry-code classification of a `rusqlite::Error`. -/
  codeSql : rusqlite.error.Error → SqliteRootCode
  /-- First `rusqlite::Error` encountered when walking an `anyhow::Error`'s cause chain. -/
  cause : anyhow.Error → Option rusqlite.error.Error

instance : CoeFun TableSizeFirst
    (fun _ => database.KeystoreDB → Str → Slice Str → TableSizeAttempt) :=
  ⟨TableSizeFirst.attempt⟩

/-- A column error determines the retry decision from its own root code. The string
context preserves that root (database.rs:1220-1223, 1597-1606, 1619-1625). -/
def TableSizeFailure.isFinal (failure : TableSizeFailure) (first : TableSizeFirst)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode) : Prop :=
  match failure with
  | .column sql => first.walksSql sql ∧ (first.codeSql sql).isBusyOrLocked = false
  | .transaction e => FinalError walks code e

/-- Across the added context, a final column failure retains its SQL cause, root class
and SQLite code. A final error of another transaction stage retains its root class. -/
def TableSizeFailure.returnedAs (failure : TableSizeFailure) (first : TableSizeFirst)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (root : anyhow.Error → ErrRoot) (returned : anyhow.Error) : Prop :=
  match failure with
  | .column sql => walks returned ∧ first.cause returned = some sql ∧
      root returned = first.rootSql sql ∧ code returned = first.codeSql sql
  | .transaction e => root returned = root e

/-- Unproved assumption about keystore2 code: `KeystoreDB::do_table_size_query`
(database.rs:1213-1227), over the observations `walks`, `code` and `first`, the root classifier
`root` and the function `dtsq`. The call runs the query in `with_transaction` with the deferred
behaviour, which retries an attempt that ends in a busy or locked error. `first self q ps` is the
outcome of the first attempt: starting the transaction, the query `q` with the parameters `ps`,
reading columns 0 and 1 of its first row as `i32`, and the commit. It is
`Ok (a, b)` when they all succeed and the columns read as `a` and `b`. When the call returns:
* if the first attempt gives `Ok (a, b)`, the result is `Ok` of the stats with the requested storage
  type, `size` `a` and `unused_size` `b`;
* if an ordered column read fails, its rusqlite error supplies the stable-walk and retry
  observations. On a final error the contextual result retains that SQL cause, its root class
  and SQLite code. A final error of another stage keeps its root class;
* in every case, the database it returns keeps the `gc` and `perboot` of `self` (`DbFrame`).
When the first attempt ends in a busy or locked error, a later attempt can read another state of the
database, which is not modelled: nothing is stated (idealisation I4). The rows are SQLite state.
Intent: the code database.rs:1219-1226 (`Ok(StorageStats { storage_type, size: total,
unused_size: unused })`, and `?` passes an error on), the struct database.rs:823-827 (the fields
`gc` and `perboot` are not assigned) and the test
`test_query_all_valid_table_sizes` (database/tests.rs:2350).
Domain: every query and parameters, runs that return whose first attempt is final; call sites:
database.rs:1230, 1246 (through `DoTableSizeQueryContract`). -/
def DoTableSizeQueryAssumption (walks : anyhow.Error → Prop)
    (code : anyhow.Error → SqliteRootCode)
    (first : TableSizeFirst)
    (root : anyhow.Error → ErrRoot)
    (dtsq : database.KeystoreDB →
      android_security_metrics.aidl.android.security.metrics.Storage.Storage →
      Str → Slice Str → Result ((core.result.Result
        android_security_metrics.aidl.android.security.metrics.StorageStats.StorageStats
        anyhow.Error) × database.KeystoreDB)) : Prop :=
  ∀ self st q ps r self1, dtsq self st q ps = ok (r, self1) →
    DbFrame self self1 ∧
    (∀ a b, (first self q ps).outcome = .Ok (a, b) →
      r = .Ok { storage_type := st, size := a, unused_size := b }) ∧
    (∀ failure, (first self q ps).outcome = .Err failure → failure.isFinal first walks code →
      ∃ e, r = .Err e ∧ failure.returnedAs first walks code root e)

/-- Unproved assumption about keystore2 code: `KeystoreDB::do_table_size_query` (record
`ks2-ext-database-keystoredb-do-table-size-query`), the contract `DoTableSizeQueryAssumption` at
the opaque function.
Intent: database.rs:1219-1226, 823-827; database/tests.rs:2350.
Domain: runs that return whose first attempt is final; call sites: database.rs:1230
(`get_total_size`), 1246 (`get_table_size`). -/
def DoTableSizeQueryContract (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (first : TableSizeFirst)
    (root : anyhow.Error → ErrRoot) : Prop :=
  DoTableSizeQueryAssumption walks code first root database.KeystoreDB.do_table_size_query

/-! ## Auth tokens -/

open enforcements.Enforcements.get_auth_tokens.closure.Insts renaming
  CoreOpsFunctionFnTupleShared3AuthTokenEntryBool → byChallengeFn
open enforcements.Enforcements.get_auth_tokens.closure_1.Insts renaming
  CoreOpsFunctionFnTupleShared4AuthTokenEntryBool → byAgeFn
open enforcements.Enforcements.get_last_auth_time.closure.Insts renaming
  CoreOpsFunctionFnTupleShared2AuthTokenEntryBool → bySidFn

/-- The predicates that keystore2 passes to `find_auth_token_entry` in the translated code (through
`Enforcements::find_auth_token`, enforcements.rs:661). Each reads only fields of the entry: the
token's challenge, user and authenticator ids and authenticator type (`satisfies`), and the time
it was received; a clone of the entry gives the same answer. The other callers
(enforcements.rs:606, super_key.rs:1031) are in functions that the translation does not extract,
so their closures have no Lean type. -/
inductive AuthTokenPredicate : {P : Type} → core.ops.function.Fn P database.AuthTokenEntry Bool →
    Prop where
  /-- The predicate of `get_auth_tokens` (enforcements.rs:799-801): the challenge matches and the
  token satisfies the secure user id with any authenticator type. -/
  | byChallenge : AuthTokenPredicate byChallengeFn
  /-- The predicate of `get_auth_tokens` (enforcements.rs:809-816): the token is younger than the
  maximal age and satisfies the secure user id. -/
  | byAge : AuthTokenPredicate byAgeFn
  /-- The predicate of `get_last_auth_time` (enforcements.rs:846): the token satisfies the secure
  user id and the authenticator type. -/
  | bySid : AuthTokenPredicate bySidFn

/-- Unproved assumption about keystore2 code: `PerbootDB::find_auth_token_entry`
(database/perboot.rs:90-98), over the predicate instance `inst`, the observation `tokens` of the
entries in the token set when the call reads it, and the function `find`:
* when the predicate returns a `Bool` on every entry of `tokens pd`, the call returns:
  `find pd p = ok o` for some `o`;
* when the call returns `o`, `o` is `None` exactly when the predicate returns `false` on every
  entry, and `o = Some x` means that `x` is an entry, the predicate returns `true` on it, and no
  entry on which it returns `true` has a later `time_received` (entries with the same time are
  allowed). The entry returned is a clone of the stored one: the statement holds for predicates
  that give a clone the answer they give the entry.
* conversely, `reader.iter().filter(|x| p(&x.0)).collect()` followed by `sort_by_key` and
  `last().map(...)` (database/perboot.rs:95-97) exhausts the iterator and calls `p` on every entry
  in `tokens pd`, so returning `ok o` implies `p` returned a `Bool` on every entry.
Intent: the doc comment database/perboot.rs:88-89 ("Locate an auth token entry which matches the
predicate with the most recent update time"); the comment on the lock, database/perboot.rs:68-70
(only a panic while the write lock is held poisons it, and the only writer inserts a ready entry,
so the `unwrap` of the read lock does not panic); and the test
`find_auth_token_entry_returns_latest` (database/tests.rs:2522-2555), where the entry inserted last
wins over entries with a later token timestamp.
Domain: the predicates in `AuthTokenPredicate`, runs on which the predicate returns on every entry
and runs that return; call sites: database.rs:3029 (through `FindAuthTokenEntryContract`). -/
def FindAuthTokenEntryAssumption {P : Type}
    (inst : core.ops.function.Fn P database.AuthTokenEntry Bool)
    (tokens : database.perboot.PerbootDB → List database.AuthTokenEntry)
    (find : database.perboot.PerbootDB → P → Result (Option database.AuthTokenEntry)) : Prop :=
  (∀ pd p, (∀ x ∈ tokens pd, ∃ b, inst.call p x = ok b) → ∃ o, find pd p = ok o) ∧
  (∀ pd p o, find pd p = ok o →
    (o = none ↔ ∀ x ∈ tokens pd, inst.call p x = ok false) ∧
    ∀ x, o = some x → x ∈ tokens pd ∧ inst.call p x = ok true ∧
      ∀ y ∈ tokens pd, inst.call p y = ok true → y.time_received.val ≤ x.time_received.val) ∧
  (∀ pd p o, find pd p = ok o → ∀ x ∈ tokens pd, ∃ b, inst.call p x = ok b)

/-- Unproved assumption about keystore2 code: `PerbootDB::find_auth_token_entry` (record
`ks2-ext-database-perboot-perbootdb-find-auth-token-entry`), the contract
`FindAuthTokenEntryAssumption` at the opaque function, for the predicates that keystore2 passes in
the translated code (`AuthTokenPredicate`). A predicate that tells a stored entry from its clone (by
the capacity of a vector, for example) is outside the domain.
Intent: database/perboot.rs:68-70, 88-89; database/tests.rs:2522-2555.
Domain: the predicates in `AuthTokenPredicate`, runs on which the predicate returns on every entry
and runs that return; call sites: database.rs:3029 (`KeystoreDB::find_auth_token_entry`). -/
def FindAuthTokenEntryContract
    (tokens : database.perboot.PerbootDB → List database.AuthTokenEntry) : Prop :=
  ∀ (P : Type) (inst : core.ops.function.Fn P database.AuthTokenEntry Bool),
    AuthTokenPredicate inst →
    FindAuthTokenEntryAssumption inst tokens (database.perboot.PerbootDB.find_auth_token_entry inst)

/-! ### The steps of `store_new_key` -/

/-- `store_new_key` stores the superseded blob of `bi` (if any) for the entry `g` as `KEY_BLOB`. -/
def StoreNewKeySupersededStored (tx : rusqlite.transaction.Transaction)
    (g : database.KeyIdGuard) (bi : database.BlobInfo) : Prop :=
  ∀ sb smd, bi.superseded_blob = some (sb, smd) →
    database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB (some sb)
      (some smd) = ok (.Ok ())

/-- The superseded blob (if any) does not carry identical `(blob, metadata)` arguments to the
current key blob. When `bi.superseded_blob = some (bi.blob, bi.metadata)`, the two successive
`set_blob_internal` calls of `store_new_key` (database.rs:1962-1983) share one Lean term under
idealisation I3, so the translation cannot represent the split outcome in which the first write
returns `Ok ()` and the second returns `Err`. `hdistinct` (this predicate) keeps that domain out of
`store_new_key_spec`, and `Keystore2Verify.DatabaseKeystoreDb.store_new_key_same_superseded_blob`
proves the single-term behaviour on it. -/
def StoreNewKeyDistinctSupersededBlob (bi : database.BlobInfo) : Prop :=
  bi.superseded_blob ≠ some (bi.blob, bi.metadata)

/-- `store_new_key` stores the certificate of `ci` (if any) for the entry `g` as `CERT`. -/
def StoreNewKeyCertStored (tx : rusqlite.transaction.Transaction)
    (g : database.KeyIdGuard) (ci : database.CertificateInfo) : Prop :=
  ∀ c, ci.cert = some c →
    database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT
      (some (alloc.vec.Vec.deref c)) none = ok (.Ok ())

/-- `store_new_key` stores the chain of `ci` (if any) for the entry `g` as `CERT_CHAIN`. -/
def StoreNewKeyChainStored (tx : rusqlite.transaction.Transaction)
    (g : database.KeyIdGuard) (ci : database.CertificateInfo) : Prop :=
  ∀ c, ci.cert_chain = some c →
    database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some (alloc.vec.Vec.deref c)) none = ok (.Ok ())

/-- The returning case of the closure of `store_new_key`: every helper call returns `Ok`, the
rebind returns `Ok b`, and the contract for `rebind_alias` holds with the observation `updated`. -/
def StoreNewKeyClosureOkGuard (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (g : database.KeyIdGuard) (sa : Str) (b : Bool)
    (updated : rusqlite.transaction.Transaction → database.KeyIdGuard → Str → Std.I32 →
      Std.I64 → database.KeyType → Nat) : Prop :=
  database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) ∧
  StoreNewKeySupersededStored tx g bi ∧
  database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
    (some bi.blob) (some bi.metadata) = ok (.Ok ()) ∧
  StoreNewKeyCertStored tx g ci ∧ StoreNewKeyChainStored tx g ci ∧
  database.KeystoreDB.insert_keyparameter_internal tx g params = ok (.Ok ()) ∧
  database.KeyMetaData.store_in_db md g tx = ok (.Ok ()) ∧
  ExternalsMore.StringDerefSpec ∧ sa.val = ExternalsMore.utf8Bytes a ∧
  RebindAliasFlagContract updated ∧
  database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Ok b) ∧
  ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard ∧
  ExternalsMore.AnyStrCtxPreservesOkSpec Unit ∧ ExternalsMore.AnyStrCtxPreservesOkSpec Bool

/-- Creating the key entry returns `Err e`, and `e` has a cause chain that can be walked. -/
def StoreNewKeyClosureCreateErrGuard (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (e : anyhow.Error) : Prop :=
  database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Err e) ∧
  ExternalsMore.AnyWalkedStrCtxSpec walks root database.KeyIdGuard ∧ walks e

/-- The entry `g` is created, its drop returns (`dropsGuard g`), and storing the superseded blob
`sb` with `smd` returns `Err e`, a walkable error. -/
def StoreNewKeyClosureSupersededErrGuard (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop) (g : database.KeyIdGuard)
    (sb : Slice Std.U8) (smd : database.BlobMetaData) (e : anyhow.Error)
    (dropsGuard : database.KeyIdGuard → Prop) : Prop :=
  database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) ∧ dropsGuard g ∧
  bi.superseded_blob = some (sb, smd) ∧
  database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB (some sb)
    (some smd) = ok (.Err e) ∧
  ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard ∧
  ExternalsMore.AnyWalkedStrCtxSpec walks root Unit ∧ walks e

/-- The entry `g` is created, its drop returns, the superseded blob (if any) is stored, and storing
the key blob returns `Err e`, a walkable error. -/
def StoreNewKeyClosureKeyBlobErrGuard (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop) (g : database.KeyIdGuard)
    (e : anyhow.Error) (dropsGuard : database.KeyIdGuard → Prop) : Prop :=
  database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) ∧ dropsGuard g ∧
  StoreNewKeySupersededStored tx g bi ∧
  database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
    (some bi.blob) (some bi.metadata) = ok (.Err e) ∧
  ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard ∧
  ExternalsMore.AnyWalkedStrCtxSpec walks root Unit ∧ walks e

/-- The entry `g` is created, its drop returns, the blobs are stored, and storing the certificate
`c` returns `Err e`, a walkable error. -/
def StoreNewKeyClosureCertErrGuard (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (g : database.KeyIdGuard) (c : alloc.vec.Vec Std.U8)
    (e : anyhow.Error) (dropsGuard : database.KeyIdGuard → Prop) : Prop :=
  database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) ∧ dropsGuard g ∧
  StoreNewKeySupersededStored tx g bi ∧
  database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
    (some bi.blob) (some bi.metadata) = ok (.Ok ()) ∧
  ci.cert = some c ∧
  database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT
    (some (alloc.vec.Vec.deref c)) none = ok (.Err e) ∧
  ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard ∧
  ExternalsMore.AnyWalkedStrCtxSpec walks root Unit ∧ walks e

/-- The entry `g` is created, its drop returns, the blobs and the certificate (if any) are stored,
and storing the chain `c` returns `Err e`, a walkable error. -/
def StoreNewKeyClosureChainErrGuard (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (g : database.KeyIdGuard) (c : alloc.vec.Vec Std.U8)
    (e : anyhow.Error) (dropsGuard : database.KeyIdGuard → Prop) : Prop :=
  database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) ∧ dropsGuard g ∧
  StoreNewKeySupersededStored tx g bi ∧
  database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
    (some bi.blob) (some bi.metadata) = ok (.Ok ()) ∧
  StoreNewKeyCertStored tx g ci ∧ ci.cert_chain = some c ∧
  database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
    (some (alloc.vec.Vec.deref c)) none = ok (.Err e) ∧
  ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard ∧
  ExternalsMore.AnyWalkedStrCtxSpec walks root Unit ∧ walks e

/-- The entry `g` is created, its drop returns, the blobs, the certificate and the chain (if any)
are stored, and storing the parameters returns `Err e`, a walkable error. -/
def StoreNewKeyClosureParamsErrGuard (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop) (g : database.KeyIdGuard)
    (e : anyhow.Error) (dropsGuard : database.KeyIdGuard → Prop) : Prop :=
  database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) ∧ dropsGuard g ∧
  StoreNewKeySupersededStored tx g bi ∧
  database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
    (some bi.blob) (some bi.metadata) = ok (.Ok ()) ∧
  StoreNewKeyCertStored tx g ci ∧ StoreNewKeyChainStored tx g ci ∧
  database.KeystoreDB.insert_keyparameter_internal tx g params = ok (.Err e) ∧
  ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard ∧
  ExternalsMore.AnyWalkedStrCtxSpec walks root Unit ∧ walks e

/-- The entry `g` is created, its drop returns, the blobs and the parameters are stored, and
storing the metadata `md` returns `Err e`, a walkable error. -/
def StoreNewKeyClosureMetadataErrGuard (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (g : database.KeyIdGuard) (e : anyhow.Error)
    (dropsGuard : database.KeyIdGuard → Prop) : Prop :=
  database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) ∧ dropsGuard g ∧
  StoreNewKeySupersededStored tx g bi ∧
  database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
    (some bi.blob) (some bi.metadata) = ok (.Ok ()) ∧
  StoreNewKeyCertStored tx g ci ∧ StoreNewKeyChainStored tx g ci ∧
  database.KeystoreDB.insert_keyparameter_internal tx g params = ok (.Ok ()) ∧
  database.KeyMetaData.store_in_db md g tx = ok (.Err e) ∧
  ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard ∧
  ExternalsMore.AnyWalkedStrCtxSpec walks root Unit ∧ walks e

/-- The entry `g` is created, its drop returns, every write is done, and binding the alias (the
bytes `sa` of `a`) returns `Err e`, a walkable error. -/
def StoreNewKeyClosureRebindErrGuard (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (g : database.KeyIdGuard) (sa : Str) (e : anyhow.Error)
    (dropsGuard : database.KeyIdGuard → Prop) : Prop :=
  database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) ∧ dropsGuard g ∧
  StoreNewKeySupersededStored tx g bi ∧
  database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
    (some bi.blob) (some bi.metadata) = ok (.Ok ()) ∧
  StoreNewKeyCertStored tx g ci ∧ StoreNewKeyChainStored tx g ci ∧
  database.KeystoreDB.insert_keyparameter_internal tx g params = ok (.Ok ()) ∧
  database.KeyMetaData.store_in_db md g tx = ok (.Ok ()) ∧
  ExternalsMore.StringDerefSpec ∧ sa.val = ExternalsMore.utf8Bytes a ∧
  database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Err e) ∧
  ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard ∧
  ExternalsMore.AnyStrCtxPreservesOkSpec Unit ∧
  ExternalsMore.AnyWalkedStrCtxSpec walks root Bool ∧ walks e

/-- The domain of the closure of `store_new_key`: one of its nine returning cases holds. -/
def StoreNewKeyClosureDomain (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) : Prop :=
  (∃ g sa b updated, StoreNewKeyClosureOkGuard tx d ns kt u bi ci params md a g sa b updated) ∨
  (∃ root walks e, StoreNewKeyClosureCreateErrGuard tx d ns kt u root walks e) ∨
  (∃ root walks g sb smd e dropsGuard,
    StoreNewKeyClosureSupersededErrGuard tx d ns kt u bi root walks g sb smd e dropsGuard) ∨
  (∃ root walks g e dropsGuard,
    StoreNewKeyClosureKeyBlobErrGuard tx d ns kt u bi root walks g e dropsGuard) ∨
  (∃ root walks g c e dropsGuard,
    StoreNewKeyClosureCertErrGuard tx d ns kt u bi ci root walks g c e dropsGuard) ∨
  (∃ root walks g c e dropsGuard,
    StoreNewKeyClosureChainErrGuard tx d ns kt u bi ci root walks g c e dropsGuard) ∨
  (∃ root walks g e dropsGuard,
    StoreNewKeyClosureParamsErrGuard tx d ns kt u bi ci params root walks g e dropsGuard) ∨
  (∃ root walks g e dropsGuard,
    StoreNewKeyClosureMetadataErrGuard tx d ns kt u bi ci params md root walks g e dropsGuard) ∨
  (∃ root walks g sa e dropsGuard,
    StoreNewKeyClosureRebindErrGuard tx d ns kt u bi ci params md a root walks g sa e dropsGuard)

/-- The result of the closure of `store_new_key`, for each of its nine returning cases whose guard
holds: `Ok (b || superseded, g)` with the rebind hint `b` given by `updated`, or an error with the
root cause of the error `e` of the failing helper call. -/
def StoreNewKeyClosurePost (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String)
    (result : core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) : Prop :=
  (∀ g sa b updated, StoreNewKeyClosureOkGuard tx d ns kt u bi ci params md a g sa b updated →
    result = .Ok (b || bi.superseded_blob.isSome, g) ∧
    b = decide (0 < updated tx g sa d ns kt)) ∧
  (∀ root walks e, StoreNewKeyClosureCreateErrGuard tx d ns kt u root walks e →
    ∃ e', result = .Err e' ∧ root e' = root e) ∧
  (∀ root walks g sb smd e dropsGuard,
    StoreNewKeyClosureSupersededErrGuard tx d ns kt u bi root walks g sb smd e dropsGuard →
    ∃ e', result = .Err e' ∧ root e' = root e) ∧
  (∀ root walks g e dropsGuard,
    StoreNewKeyClosureKeyBlobErrGuard tx d ns kt u bi root walks g e dropsGuard →
    ∃ e', result = .Err e' ∧ root e' = root e) ∧
  (∀ root walks g c e dropsGuard,
    StoreNewKeyClosureCertErrGuard tx d ns kt u bi ci root walks g c e dropsGuard →
    ∃ e', result = .Err e' ∧ root e' = root e) ∧
  (∀ root walks g c e dropsGuard,
    StoreNewKeyClosureChainErrGuard tx d ns kt u bi ci root walks g c e dropsGuard →
    ∃ e', result = .Err e' ∧ root e' = root e) ∧
  (∀ root walks g e dropsGuard,
    StoreNewKeyClosureParamsErrGuard tx d ns kt u bi ci params root walks g e dropsGuard →
    ∃ e', result = .Err e' ∧ root e' = root e) ∧
  (∀ root walks g e dropsGuard,
    StoreNewKeyClosureMetadataErrGuard tx d ns kt u bi ci params md root walks g e dropsGuard →
    ∃ e', result = .Err e' ∧ root e' = root e) ∧
  (∀ root walks g sa e dropsGuard,
    StoreNewKeyClosureRebindErrGuard tx d ns kt u bi ci params md a root walks g sa e dropsGuard →
    ∃ e', result = .Err e' ∧ root e' = root e)

end Keystore2Verify.DatabaseKeystoreDb
