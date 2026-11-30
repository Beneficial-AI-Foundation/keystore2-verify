import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Specs.Defs.Globals
import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Definitions for the statements about `maintenance.rs`

The contract for `KeystoreDB::get_app_uids_affected_by_sid`, which the translation keeps opaque,
and the observations of the legacy key store that the statement of the service entry uses. Nothing
here is an axiom.
-/

namespace Keystore2Verify.Maintenance
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals (ErrRoot)

/-- Unproved assumption about keystore2 code: `KeystoreDB::get_app_uids_affected_by_sid`
(database.rs:3056-3123), over six observations of the database, the observation `walks` and the
root classifier `root` of its errors, and the function `f`:
* `candidates db user`, the outcome of the whole first `with_transaction` call
  (database.rs:3067-3094), one read: `some ks`, the key ids and namespaces (app uids) of the rows of
  `persistent.keyentry` with key type `Client`, domain `APP`, state `Live` and
  `namespace / 100000 = user`; `none` when that call returns an error;
* `bound db id sid`, the outcome of the whole `with_transaction` call that reads the parameters of
  the key `id` (database.rs:3101-3112), one read per key: `some b` when it succeeds, with `b` true
  exactly when a parameter row that the read gives for the key is `UserSecureID(sid)`; `none`
  when it returns an error;
* `storedBound db id sid`, the parameter rows stored in `persistent.keyparameter` for the key `id`
  in the database file of `db` hold `UserSecureID(sid)`, as the file is when the call reads them
  (one observation of the stored rows, idealisation I3). On a connection of keystore2 of the class
  `sqlOwn` and an intact file, a read of a candidate that succeeds agrees with it: `bound db id sid
  = some b` gives `b = true` exactly when `storedBound db id sid`. A read that fails gives no
  outcome, and the stored rows stay what `storedBound` says;
* `stock`, as in `KeystoreConn`: no callback is registered on the connection of `db`, or for every
  connection of the process, beyond what `KeystoreDB::new` and keystore2's SQLite error log install.
  On such a connection and an intact file each query returns the rows stored. A connection with an
  authorizer can make SQLite read NULL for a column, so that a successful read misses a stored
  parameter; the result of a success is stated only for a connection of keystore2 (`KeystoreConn
  stock db.conn`), as for the other contracts of `KeystoreDB`;
* `sqlOwn db`, the class of the connection: on the connection of `db`, SQLite evaluates the two
  queries of the method (the candidate query, database.rs:3069-3079, and the parameter read of
  `load_key_parameters`, database.rs:2273-2297) through the current schema of the database file and
  with its own comparison, arithmetic and functions, and nothing registered on the connection or for
  the process replaces them. SQLite reads a column by its position in the schema that the connection
  has loaded (libsqlite3-sys 0.30.1 `sqlite3/sqlite3.c` 95998-96007), and it checks that this schema
  is current only through a 32-bit schema cookie, which can come back to an earlier value after
  schema changes (`sqlite3.c` 123393-123416); a connection that still uses an earlier schema of
  `persistent.keyparameter`, with two columns in the other order, reads the value of one column for
  the other, and a successful read then misses a stored `UserSecureID`. `sqlOwn` names that cause,
  not the result: the parameter rows and the candidates stay conclusions about the rows stored.
  keystore2 opens its connections on the file that `init_tables` sets up and changes no schema
  afterwards; which schema a connection uses is SQLite state that the model does not represent, so
  `sqlOwn` is an observation, as `stock` is;
* `intact db`, the database file that the connection of `db` reads is intact: each index of
  `persistent.keyentry` and `persistent.keyparameter` (database.rs:1058-1078, 1134-1139) has
  exactly one entry for each row of its table, with the values of that row, as SQLite's
  `PRAGMA integrity_check` checks (libsqlite3-sys 0.30.1 `sqlite3/sqlite3.c` 140758-140779). SQLite
  can answer both queries through these indexes; on a file whose index lacks the entry of a row,
  a query does not see that row (a candidate key, or the `UserSecureID` parameter of a key), and
  the result is not that of the rows. keystore2 assumes an intact database file; a corrupted file
  is ambient state that the model does not represent, and nothing is stated about it.
`candidates` and `bound` are outcomes of whole `with_transaction` calls: an attempt that ends in a
busy or locked database is retried inside the call (database.rs:1584-1607), and the observation is
the outcome after the retries, so no premise on first attempts is needed.
When the call returns `r`: if the first transaction fails, `r` is an error, and on a connection of
keystore2 its cause chain can be walked (`walks`) and its root cause is of class `other`: every
error of that transaction and of `with_transaction` around it is a `rusqlite` error (of the start,
the prepare, the query, a column read or the commit, database.rs:1584-1607, 3067-3094) with string
contexts, whose own source, if any, is an SQLite error code (`rusqlite::ffi::Error`); the
parameters bind as integers and cannot fail, and the `rusqlite` errors that wrap an error of
another type come from SQL functions or hooks, which keystore2 does not register (`stock`).
Otherwise, when the connection is one of keystore2 of the class `sqlOwn` and the database file is
intact, a successful parameter read of a candidate agrees with the stored rows (`storedBound`);
and when moreover the candidate rows have distinct ids, there are at most `usize::MAX` of them and
the parameter read of every candidate succeeds, `r` is `Ok uids`, where `uids` has no duplicates and
holds exactly the app uids of the candidate keys whose parameter read found `sid`. The result of a
run in which the parameter read of a candidate fails is not stated by this contract. The order of
`uids` is not specified (it comes from a `HashSet`).
Distinct ids: the method collects the candidate rows into a map keyed by the id
(database.rs:3085-3092), so of two rows with the same id it keeps one app uid. keystore2's schema
declares `id INTEGER UNIQUE` (database.rs:1046-1047), and keystore2 creates each key with a random
id that it draws again while the constraint rejects it (`insert_with_retry`, database.rs:2992-3015);
a table of another schema that `init_tables` keeps (`CREATE TABLE IF NOT EXISTS`) can repeat an id,
and the contract is not stated for it.
This contract states the database method as its doc comment describes it (database.rs:3056-3059):
it reads only the database. The result that the AIDL method intends
(IKeystoreMaintenance.aidl:122-138) is stated on the service entry and on its closure
(`get_app_uids_affected_by_sid_ok`, `get_app_uids_closure_ok`).
Intent: the doc comment database.rs:3056-3059; the test `test_get_list_app_uids_for_sid`
(database/tests.rs:2846).
Domain: runs that return; for the class and the walk of the error of a failed first transaction,
connections of keystore2; for the agreement of a successful parameter read with the stored rows,
connections of keystore2 of the class `sqlOwn` and intact database files; for the result of a
success, moreover candidate rows with distinct ids, at most `usize::MAX` of them, whose parameter
reads succeed; call sites: maintenance.rs:399. -/
def GetAppUidsAffectedBySidAssumption {Err : Type}
    (stock : rusqlite.Connection → Prop) (sqlOwn : database.KeystoreDB → Prop)
    (intact : database.KeystoreDB → Prop)
    (walks : Err → Prop) (root : Err → ErrRoot)
    (candidates : database.KeystoreDB → utils.AndroidUserId →
      Option (List (Std.I64 × utils.AppUid)))
    (bound : database.KeystoreDB → Std.I64 → utils.SecureUserId → Option Bool)
    (storedBound : database.KeystoreDB → Std.I64 → utils.SecureUserId → Prop)
    (f : database.KeystoreDB → utils.AndroidUserId → utils.SecureUserId →
      Result ((core.result.Result (alloc.vec.Vec utils.AppUid) Err) × database.KeystoreDB)) :
    Prop :=
  ∀ db user sid r db', f db user sid = ok (r, db') →
    (candidates db user = none → ∃ e, r = .Err e ∧
      (DatabaseKeystoreDb.KeystoreConn stock db.conn → walks e ∧ root e = ErrRoot.other)) ∧
    ∀ ks, candidates db user = some ks → DatabaseKeystoreDb.KeystoreConn stock db.conn →
      sqlOwn db → intact db →
      (∀ id u b, (id, u) ∈ ks → bound db id sid = some b → (b = true ↔ storedBound db id sid)) ∧
      ((ks.map Prod.fst).Nodup → ks.length ≤ Std.Usize.max →
        (∀ p ∈ ks, ∃ b, bound db p.1 sid = some b) →
        ∃ uids, r = .Ok uids ∧ uids.val.Nodup ∧
          ∀ u, u ∈ uids.val ↔ ∃ id, (id, u) ∈ ks ∧ bound db id sid = some true)

/-- Unproved assumption about keystore2 code: `KeystoreDB::get_app_uids_affected_by_sid` (record
`ks2-ext-database-keystoredb-get-app-uids-affected-by-sid`), the contract
`GetAppUidsAffectedBySidAssumption` at the opaque function, for `anyhow::Error`.
Intent: database.rs:3056-3059; database/tests.rs:2846.
Domain: runs that return; for the class and the walk of the error of a failed first transaction,
connections of keystore2; for the agreement of a successful parameter read with the stored rows,
connections of keystore2 of the class `sqlOwn` and intact database files; for the result of a
success, moreover candidate rows with distinct ids, at most `usize::MAX` of them, whose parameter
reads succeed; call sites: maintenance.rs:399. -/
def GetAppUidsAffectedBySidContract
    (stock : rusqlite.Connection → Prop) (sqlOwn : database.KeystoreDB → Prop)
    (intact : database.KeystoreDB → Prop)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (candidates : database.KeystoreDB → utils.AndroidUserId →
      Option (List (Std.I64 × utils.AppUid)))
    (bound : database.KeystoreDB → Std.I64 → utils.SecureUserId → Option Bool)
    (storedBound : database.KeystoreDB → Std.I64 → utils.SecureUserId → Prop) : Prop :=
  GetAppUidsAffectedBySidAssumption (Err := anyhow.Error) stock sqlOwn intact walks root candidates
    bound storedBound
    database.KeystoreDB.get_app_uids_affected_by_sid

/-! ## The legacy key store

The statement of the service entry `get_app_uids_affected_by_sid` observes the keys of the user
that are still in the legacy (Keystore 1.0) store, through the translation's own functions of the
legacy loader, read once each (idealisation I3). keystore2's loader is the static
`LEGACY_BLOB_LOADER` (globals.rs:165), which the legacy importer `LEGACY_IMPORTER` holds
(globals.rs:171); the statics are not in the translation, so the loader is a parameter `ldr` of
the statement. -/

/-- The aliases of the legacy keys of one app, as the listing of the legacy store gives them. -/
abbrev LegacyAliases : Type :=
  std.collections.hash.set.HashSet String std.hash.random.RandomState alloc.alloc.Global

/-- The listing of the legacy keys of a user that `list_keystore_entries_for_user` returns: a map
from an app uid to the aliases of its legacy keys. -/
abbrev LegacyListing : Type := Globals.HMap utils.AppUid LegacyAliases

/-- The key characteristics `kc` of a legacy key hold `UserSecureID(sid)`: one of the key
parameters that the characteristics file gives (`LegacyBlob.lkcList`, the hardware and the
software lists) has the value `UserSecureID(sid)`, the parameter that binds a key to an
authenticator. -/
def LegacyCharsBound (kc : legacy_blob.LegacyKeyCharacteristics) (sid : utils.SecureUserId) :
    Prop :=
  ∃ kp ∈ LegacyBlob.lkcList kc, kp.value = .UserSecureID sid

/-- The reads of the legacy store for the user `user`, on the loader `ldr`, one read each
(idealisation I3), over the observations `lents` of the entries of the listing and `lset` of the
aliases of an entry, and the observation `kmb` of the key blob part of a load:
* the listing `list ldr user` (`list_keystore_entries_for_user`, legacy_blob.rs:1037-1058)
  returns `Ok m`, the map from an app uid to the aliases of its legacy keys;
* for each listed app `u` and alias `a`, the load `load ldr u a None` (`load_by_uid_alias`,
  legacy_blob.rs:1239-1306, with no super key, as the legacy importer loads a key to classify it,
  legacy_importer.rs:780-783) returns `Ok`, with the key blob and its characteristics `kmb u a`
  (`None` when the key has no key blob file).
Only runs in which these reads succeed are described: a run in which the listing or a load fails
is not stated. The loader, map, alias set, blob, super key, error and rest types are parameters of
the shape only; the statement fixes keystore2's types and functions. -/
def LegacyReads {L M A B SK E R : Type}
    (list : L → utils.AndroidUserId → Result (core.result.Result M E))
    (load : L → utils.AppUid → Str → Option SK →
      Result (core.result.Result (Option (B × legacy_blob.LegacyKeyCharacteristics) × R) E))
    (ldr : L) (user : utils.AndroidUserId) (m : M) (lents : M → List (utils.AppUid × A))
    (lset : A → List String)
    (kmb : utils.AppUid → String → Option (B × legacy_blob.LegacyKeyCharacteristics)) : Prop :=
  list ldr user = ok (.Ok m) ∧
  ∀ u s a, (u, s) ∈ lents m → a ∈ lset s → ∀ sa : Str, sa.val = ExternalsMore.utf8Bytes a →
    ∃ rest, load ldr u sa none = ok (.Ok (kmb u a, rest))

/-- The app `u` has a key in the legacy store, not imported into the database yet, that is bound
to `sid`, as the reads of `LegacyReads` give the store: `u` is an app of the user `user`
(`u / 100000 = user`, the user offset of Android uids), the listing `m` has a key of `u` with an
alias `a`, and the characteristics that the load of that key gives hold `UserSecureID(sid)`
(`LegacyCharsBound`). A key that the legacy importer has imported is no longer in the legacy
store. -/
def LegacyBoundApp {M A B : Type} (lents : M → List (utils.AppUid × A)) (lset : A → List String)
    (m : M) (kmb : utils.AppUid → String → Option (B × legacy_blob.LegacyKeyCharacteristics))
    (user : utils.AndroidUserId) (sid : utils.SecureUserId) (u : utils.AppUid) : Prop :=
  u.val / 100000 = user.val ∧ ∃ s a b kc, (u, s) ∈ lents m ∧ a ∈ lset s ∧
    kmb u a = some (b, kc) ∧ LegacyCharsBound kc sid

end Keystore2Verify.Maintenance
