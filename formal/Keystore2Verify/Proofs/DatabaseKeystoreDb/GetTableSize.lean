import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

open android_security_metrics.aidl.android.security.metrics

/-- boundary(KeystoreDB::do_table_size_query): the statement pins the arguments of the call and
passes its whole outcome on; the transaction and the SQLite state that the query reads are not in
its Lean signature (`get_table_size_stats` and `get_table_size_error` state the outcome through the
contract for `do_table_size_query`).
exact: the result, and the returned database, are those of `do_table_size_query` for the
storage type `storage_type`, the query on `dbstat` with the two parameters `schema` (`?1`) and
`table` (`?2`), in this order. Both strings are passed on unchanged, an empty one included.
Intent: the code database.rs:1240-1252 (`get_table_size` asks `do_table_size_query` for the size of
one table or index) and the test `test_query_all_valid_table_sizes` (database/tests.rs:2350). -/
theorem get_table_size_query (self : database.KeystoreDB) (storage_type : Storage.Storage)
    (schema table : Str) :
    database.KeystoreDB.get_table_size self storage_type schema table =
      database.KeystoreDB.do_table_size_query self storage_type (toStr
        "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;")
        (Array.to_slice (Array.make 2#usize [ schema, table ])) := by
  sorry

/-- conditional: when the first attempt of the size query gives the columns `a` and `b`, the result
of `get_table_size` is `Ok` of the stats for the requested storage type with `size` `a` (`pgsize`)
and `unused_size` `b` (`unused`) of the query on `dbstat` for the schema `schema` and the table or
index `table`. The database returned keeps the `gc` and `perboot` of `self` (`DbFrame`). Hypotheses:
the contract for `do_table_size_query` with the observations `walks`, `code` and `first`; the first
attempt of that query gives `Ok (a, b)`; the call returns `(r, self1)`. An attempt that ends in a
busy or locked error is retried, and a later attempt can read another state: that case is not stated
(idealisation I4).
Intent: the code database.rs:1240-1252 and 1219-1226, the struct database.rs:823-827 (no method
assigns `gc` or `perboot`), and the test `test_query_all_valid_table_sizes`
(database/tests.rs:2350). -/
theorem get_table_size_stats (self self1 : database.KeystoreDB) (storage_type : Storage.Storage)
    (schema table : Str)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (first : database.KeystoreDB → Str → Slice Str →
      core.result.Result (Std.I32 × Std.I32) anyhow.Error)
    (root : anyhow.Error → ErrRoot)
    (r : core.result.Result StorageStats.StorageStats anyhow.Error) (a b : Std.I32)
    (hc : DoTableSizeQueryContract walks code first root)
    (hfirst : first self (toStr
        "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;")
        (Array.to_slice (Array.make 2#usize [ schema, table ])) = .Ok (a, b))
    (hres : database.KeystoreDB.get_table_size self storage_type schema table = ok (r, self1)) :
    r = .Ok { storage_type := storage_type, size := a, unused_size := b } ∧
      DbFrame self self1 := by
  sorry

/-- conditional: when the first attempt of the size query fails with an error `e` that is final
(its cause chain can be walked and its root cause is not an SQLite busy or locked error), the
result of `get_table_size` is an error with the root cause of `e`: for example no row for a table
that `dbstat` does not know, or a size that does not fit in an `i32`. The database returned keeps
the `gc` and `perboot` of `self` (`DbFrame`). Hypotheses: the contract for `do_table_size_query`
with the observations `walks`, `code` and `first`; the first attempt of the query gives `Err e`, and
`e` is final (`FinalError`); the call returns `(r, self1)`.
message text not specified (idealisation I6)
Intent: the struct database.rs:823-827 (no method assigns `gc` or `perboot`), the code
database.rs:1219-1225 (`with_transaction(..)?` passes the error on) and the doc comment
database.rs:1576-1578 (only busy and locked errors are retried). -/
theorem get_table_size_error (self self1 : database.KeystoreDB) (storage_type : Storage.Storage)
    (schema table : Str)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (first : database.KeystoreDB → Str → Slice Str →
      core.result.Result (Std.I32 × Std.I32) anyhow.Error)
    (root : anyhow.Error → ErrRoot)
    (r : core.result.Result StorageStats.StorageStats anyhow.Error) (e : anyhow.Error)
    (hc : DoTableSizeQueryContract walks code first root)
    (hfirst : first self (toStr
        "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;")
        (Array.to_slice (Array.make 2#usize [ schema, table ])) = .Err e)
    (hfinal : FinalError walks code e)
    (hres : database.KeystoreDB.get_table_size self storage_type schema table = ok (r, self1)) :
    (∃ e', r = .Err e' ∧ root e' = root e) ∧ DbFrame self self1 := by
  sorry
