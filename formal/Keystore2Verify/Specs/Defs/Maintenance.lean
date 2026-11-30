import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

/-!
# Definitions for the statements about `maintenance.rs`

The contract for `KeystoreDB::get_app_uids_affected_by_sid`, which the translation keeps opaque.
Nothing here is an axiom.
-/

namespace Keystore2Verify.Maintenance
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals (ErrRoot)

/-- Unproved assumption about keystore2 code: `KeystoreDB::get_app_uids_affected_by_sid`
(database.rs:3056-3123), over five observations of the database, the observation `walks` and the
root classifier `root` of its errors, and the function `f`:
* `candidates db user`, the outcome of the whole first `with_transaction` call
  (database.rs:3067-3094), one read: `some ks`, the key ids and namespaces (app uids) of the rows of
  `persistent.keyentry` with key type `Client`, domain `APP`, state `Live` and
  `namespace / 100000 = user`; `none` when that call returns an error;
* `bound db id sid`, the outcome of the whole `with_transaction` call that reads the parameters of
  the key `id` (database.rs:3101-3112), one read per key: `some b` when it succeeds, with `b` true
  exactly when a parameter row stored for the key in `persistent.keyparameter` is
  `UserSecureID(sid)`; `none` when it returns an error. `b` is about the rows stored for the key,
  read on keystore2's connection, not about what a read on another connection returns;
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
Otherwise, when the connection is one of keystore2 of the class `sqlOwn`, the database file is
intact, the candidate rows have distinct ids and there are at most `usize::MAX` of them, `r` is
`Ok uids`, where `uids` has no duplicates and holds exactly the app uids of the candidate keys whose
parameter read succeeded and found `sid`. A failed parameter read skips its key (the key may have
been deleted meanwhile, database.rs:3097-3100). The order of `uids` is not specified (it comes from
a `HashSet`).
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
connections of keystore2; for the result of a success, connections of keystore2 of the class
`sqlOwn`, intact database files and candidate rows with distinct ids, at most `usize::MAX` of them;
call sites: maintenance.rs:399. -/
def GetAppUidsAffectedBySidAssumption {Err : Type}
    (stock : rusqlite.Connection → Prop) (sqlOwn : database.KeystoreDB → Prop)
    (intact : database.KeystoreDB → Prop)
    (walks : Err → Prop) (root : Err → ErrRoot)
    (candidates : database.KeystoreDB → utils.AndroidUserId →
      Option (List (Std.I64 × utils.AppUid)))
    (bound : database.KeystoreDB → Std.I64 → utils.SecureUserId → Option Bool)
    (f : database.KeystoreDB → utils.AndroidUserId → utils.SecureUserId →
      Result ((core.result.Result (alloc.vec.Vec utils.AppUid) Err) × database.KeystoreDB)) :
    Prop :=
  ∀ db user sid r db', f db user sid = ok (r, db') →
    (candidates db user = none → ∃ e, r = .Err e ∧
      (DatabaseKeystoreDb.KeystoreConn stock db.conn → walks e ∧ root e = ErrRoot.other)) ∧
    ∀ ks, candidates db user = some ks → DatabaseKeystoreDb.KeystoreConn stock db.conn →
      sqlOwn db → intact db → (ks.map Prod.fst).Nodup →
      ks.length ≤ Std.Usize.max →
      ∃ uids, r = .Ok uids ∧ uids.val.Nodup ∧
        ∀ u, u ∈ uids.val ↔ ∃ id, (id, u) ∈ ks ∧ bound db id sid = some true

/-- Unproved assumption about keystore2 code: `KeystoreDB::get_app_uids_affected_by_sid` (record
`ks2-ext-database-keystoredb-get-app-uids-affected-by-sid`), the contract
`GetAppUidsAffectedBySidAssumption` at the opaque function, for `anyhow::Error`.
Intent: database.rs:3056-3059; database/tests.rs:2846.
Domain: runs that return; for the class and the walk of the error of a failed first transaction,
connections of keystore2; for the result of a success, connections of keystore2 of the class
`sqlOwn`, intact database files and candidate rows with distinct ids, at most `usize::MAX` of them;
call sites: maintenance.rs:399. -/
def GetAppUidsAffectedBySidContract
    (stock : rusqlite.Connection → Prop) (sqlOwn : database.KeystoreDB → Prop)
    (intact : database.KeystoreDB → Prop)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (candidates : database.KeystoreDB → utils.AndroidUserId →
      Option (List (Std.I64 × utils.AppUid)))
    (bound : database.KeystoreDB → Std.I64 → utils.SecureUserId → Option Bool) : Prop :=
  GetAppUidsAffectedBySidAssumption (Err := anyhow.Error) stock sqlOwn intact walks root candidates
    bound
    database.KeystoreDB.get_app_uids_affected_by_sid

end Keystore2Verify.Maintenance
