import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Specs.Defs.Globals

/-!
# Definitions for the statements about `maintenance.rs`

The contract for `KeystoreDB::get_app_uids_affected_by_sid`, which the translation keeps opaque.
Nothing here is an axiom.
-/

namespace Keystore2Verify.Maintenance
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals (ErrRoot)

/-- Unproved assumption about keystore2 code: `KeystoreDB::get_app_uids_affected_by_sid`
(database.rs:3056-3123), over six observations of the database, the observation `walks` and the
root classifier `root` of its errors, and the function `f`:
* `candidates db user`, the outcome of the whole first `with_transaction` call
  (database.rs:3067-3094), one observed result (idealisation I3): `some ks`, the key ids and
  namespaces (app uids) of the rows of `persistent.keyentry` with key type `Client`, domain `APP`,
  state `Live` and `namespace / 100000 = user`; `none` when that call returns an error;
* `bound db id sid`, the outcome of the whole `with_transaction` call that reads the parameters of
  the key `id` (database.rs:3101-3112), one observed result per key: `some b` when it succeeds,
  with `b` true exactly when a parameter row that the read gives for the key is
  `UserSecureID(sid)`; `none` when it returns an error;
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
  the process replaces them. In that schema `persistent.keyentry` and `persistent.keyparameter` are
  the ordinary tables that `init_tables` creates (database.rs:1046-1056, 1125-1133), whose rows store
  the values that the queries read; `CREATE TABLE IF NOT EXISTS` keeps an object of another kind with
  the same name, such as a view that computes `namespace` with `random()`, which SQLite can evaluate
  once for the `WHERE` clause and once for the result, so that a returned namespace need not satisfy
  the filter. SQLite reads a column by its position in the schema that the connection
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
the outcome after the retries, so no premise on first attempts is needed (idealisation I4, for
statements that observe a whole retrying operation).
When the call returns `r`: if the first transaction fails, `r` is an error, and on a connection of
keystore2 its cause chain can be walked (`walks`) and its root cause is of class `other`: every
error of that transaction and of `with_transaction` around it is a `rusqlite` error (of the start,
the prepare, the query, a column read or the commit, database.rs:1584-1607, 3067-3094) with string
contexts, whose own source, if any, is an SQLite error code (`rusqlite::ffi::Error`); the
parameters bind as integers and cannot fail, and the `rusqlite` errors that wrap an error of
another type come from SQL functions or hooks, which keystore2 does not register (`stock`).
Otherwise, when the connection is one of keystore2 of the class `sqlOwn` and the database file is
intact, every candidate row has a namespace whose quotient by 100000 is `user`, in SQLite's integer
division, which rounds toward zero (`Int.tdiv`; the `WHERE` clause `cast ((namespace/100000) as
int) = ?` bound to `user`, database.rs:3070-3080, which SQLite evaluates with its own arithmetic on
such a connection); a successful parameter read of a candidate agrees with the stored rows
(`storedBound`); and when moreover the candidate rows have distinct ids and there are at most
`usize::MAX` of them, `r` is `Ok uids`, where `uids` has no duplicates and holds exactly the app
uids of the candidate keys whose parameter read succeeded and found `sid`. A candidate whose
parameter read fails is left out and the call still succeeds: the method ignores that error
(the comment database.rs:3097-3100, `if let Ok(..)` at 3101-3118). The order of `uids` is not
specified (it
comes from a `HashSet`).
Distinct ids: the method collects the candidate rows into a map keyed by the id
(database.rs:3085-3092), so of two rows with the same id it keeps one app uid. keystore2's schema
declares `id INTEGER UNIQUE` (database.rs:1046-1047), and keystore2 creates each key with a random
id that it draws again while the constraint rejects it (`insert_with_retry`, database.rs:2992-3015);
a table of another schema that `init_tables` keeps (`CREATE TABLE IF NOT EXISTS`) can repeat an id,
and the contract is not stated for it.
This contract states the database method as its doc comment describes it (database.rs:3056-3059):
it reads only the database. `get_app_uids_closure_db_result` states this database part for the
closure; the statements of the service entry and of its closure (`get_app_uids_affected_by_sid_ok`,
`get_app_uids_closure_ok`) state the result that the AIDL method intends
(IKeystoreMaintenance.aidl:122-138), the apps with keys of the legacy store included
(`AffectedApp`).
Intent: the doc comment database.rs:3056-3059; the comment database.rs:3097-3100; the test
`test_get_list_app_uids_for_sid` (database/tests.rs:2846).
Domain: runs that return; for the class and the walk of the error of a failed first transaction,
connections of keystore2; for the user of the candidate rows and the agreement of a successful
parameter read with the stored rows, connections of keystore2 of the class `sqlOwn` and intact
database files; for the result of a success, moreover candidate rows with distinct ids, at most
`usize::MAX` of them; call sites: maintenance.rs:399. -/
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
      (∀ p ∈ ks, p.2.val.tdiv 100000 = user.val) ∧
      (∀ id u b, (id, u) ∈ ks → bound db id sid = some b → (b = true ↔ storedBound db id sid)) ∧
      ((ks.map Prod.fst).Nodup → ks.length ≤ Std.Usize.max →
        ∃ uids, r = .Ok uids ∧ uids.val.Nodup ∧
          ∀ u, u ∈ uids.val ↔ ∃ id, (id, u) ∈ ks ∧ bound db id sid = some true)

/-- Unproved assumption about keystore2 code: `KeystoreDB::get_app_uids_affected_by_sid` (record
`ks2-ext-database-keystoredb-get-app-uids-affected-by-sid`), the contract
`GetAppUidsAffectedBySidAssumption` at the opaque function, for `anyhow::Error`.
Intent: database.rs:3056-3059, 3097-3100; database/tests.rs:2846.
Domain: runs that return; for the class and the walk of the error of a failed first transaction,
connections of keystore2; for the user of the candidate rows and the agreement of a successful
parameter read with the stored rows, connections of keystore2 of the class `sqlOwn` and intact
database files; for the result of a success, moreover candidate rows with distinct ids, at most
`usize::MAX` of them; call sites: maintenance.rs:399. -/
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

/-- At the successful candidate enumeration on `kd` for `user`, the legacy store holds a key
of app uid `u` bound to `sid` whose import has not committed in that snapshot. Import commits the
database entry before removing the legacy file (legacy_importer.rs:674-708). An import after
enumeration therefore leaves this binding in the legacy part of the intended result.
A genuine key's stored binding counts even if its metadata cannot be read. Malformed bytes
that encode no bound key supply no witness (legacy_blob/tests.rs:137-145, 349-371).
The translated call has no handle on the legacy store (globals.rs:149-171). This opaque
observation of the store at enumeration is fixed for the call (I3). -/
opaque legacyBound : database.KeystoreDB → utils.AndroidUserId → utils.SecureUserId →
  utils.AppUid → Prop

/-- `liveAtRead kd id`: in the call of `get_app_uids_affected_by_sid` on the database `kd`, the row
of the key `id` in `persistent.keyentry` has the state `Live` when the per-key transaction reads the
parameters of that key (database.rs:3101-3113). The translation's database value does not hold the
rows of the database file (ambient state, idealisation I3), so this is an opaque constant: only the
premises of a statement constrain it, and a statement that uses it does not choose it. -/
opaque liveAtRead : database.KeystoreDB → Std.I64 → Prop

/-- `appCandidates kd user`: the outcome of the first transaction of `get_app_uids_affected_by_sid`
on the database `kd` for the user `user` (database.rs:3067-3094): the key ids and app uids of the
live client `APP` keys of the user, after the retries of `with_transaction`, or `none` when that
transaction fails. The translation's database value does not hold the rows of the database file
(ambient state, idealisation I3), so this is an opaque constant: only the premises of a statement
constrain it (with the contract `GetAppUidsAffectedBySidContract`, of which it is the observation
`candidates`), and a statement that uses it does not choose it. -/
opaque appCandidates : database.KeystoreDB → utils.AndroidUserId →
  Option (List (Std.I64 × utils.AppUid))

/-- `storedSidBound kd id sid`: the parameter rows that the database file of `kd` stores for the key
`id` at the call of `get_app_uids_affected_by_sid` hold `UserSecureID(sid)` (database.rs:3103,
`load_key_parameters`). An opaque constant for the same reason as `appCandidates`; it is the
observation `storedBound` of `GetAppUidsAffectedBySidContract`, which relates it to a parameter read
that succeeds. -/
opaque storedSidBound : database.KeystoreDB → Std.I64 → utils.SecureUserId → Prop

/-- From enumeration through the parameter read in this query, no new key takes the enumerated
key's id, including a key of the same owner. Deletion without reuse satisfies this condition.
The database chooses a random id and tests uniqueness among current rows (database.rs:2463-2468,
2995-3016). The translation omits this row history (I3). -/
opaque candidateIdUnreused : database.KeystoreDB → utils.AndroidUserId → utils.SecureUserId →
  Std.I64 → Prop

/-- For the query on `kd` for `user` and `sid`, the candidate key `id` stays in domain
`APP` and namespace `u` while the key is live, from enumeration through its parameter read.
Retiring a key clears its domain and namespace and preserves this condition (database.rs:1826-1833).
An alias change preserves this property. A migration to another domain or namespace violates it
even if another migration restores the original owner before the read (database.rs:1906-1913).
The translation omits the row history, so this is an opaque observation of the call (I3). -/
opaque appOwnerStable : database.KeystoreDB → utils.AndroidUserId → utils.SecureUserId →
  Std.I64 → utils.AppUid → Prop

/-- The app uid `u` is one that `getAppUidsAffectedBySid(user, sid)` intends to return: an app uid
of the user `user` that has a key auth-bound to the secure user id `sid`, a key of the legacy
(Keystore 1.0) store that is not imported yet included (IKeystoreMaintenance.aidl:122-138), with
both stores excluding the keystore daemon’s own uid (`AID_KEYSTORE`, 1017). The predicate uses
the candidate keys `ks` of the first transaction of the database query, two observations of the
database at the parameter read of a key, and one observation of the legacy store:
* the database part: a candidate key `(id, u)` that is still live when its parameters are read
  (`live id`: its row of `persistent.keyentry` has the state `Live`) and whose stored parameter rows
  hold `UserSecureID(sid)` (`storedBound id`). A key retired after the first transaction keeps its
  parameter rows until the garbage collector removes them (database.rs:2592-2640); it is not a key
  that would be invalidated, and it is not in this part. A creation after enumeration is outside
  the candidate set. If one app creates a bound key and another app loses its enumerated key before
  its read, neither key qualifies, even if a bound key existed throughout the interval;
* the legacy part: `legacyBound u`, the legacy store holds a key of the app uid `u`, not imported
  into the database yet, bound to `sid`, for an app uid of the user (`u / 100000 = user`, the user
  offset of Android uids, as the AIDL text gives the form `AID + userId*AID_USER_OFFSET`) that is
  not negative (the legacy store names a key file by the uid as an unsigned number,
  legacy_blob.rs:1047, and Android uids are not negative). The
  translation has no handle on keystore2's legacy store at this call: the statics that name it
  (`DB_PATH`, `LEGACY_BLOB_LOADER`, `LEGACY_IMPORTER`, globals.rs:149-171) are not translated. So
  `legacyBound` is an observation of the store at the successful enumeration (one observed result,
  idealisation I3) that no hypothesis relates to the translated code. -/
def AffectedApp (user : utils.AndroidUserId) (ks : List (Std.I64 × utils.AppUid))
    (live storedBound : Std.I64 → Prop) (legacyBound : utils.AppUid → Prop)
    (u : utils.AppUid) : Prop :=
  u.val ≠ 1017 ∧
    ((∃ id, (id, u) ∈ ks ∧ live id ∧ storedBound id) ∨
      (legacyBound u ∧ 0 ≤ u.val ∧ u.val / 100000 = user.val))

end Keystore2Verify.Maintenance
