import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

open android_security_metrics.aidl.android.security.metrics

/-- boundary(KeystoreDB::do_table_size_query): the statement pins the arguments of the call and
passes its whole outcome on; the transaction and the SQLite state that the query reads are not in
its Lean signature (`get_total_size_stats` and `get_total_size_error` state the outcome through the
contract for `do_table_size_query`).
conditional: the result, and the returned database, are those of `do_table_size_query` for the
storage type `DATABASE` (15), the query on `page_count`, `page_size` and `freelist_count` of the
`persistent` schema, and no parameters. Nothing is said about the size values. Hypothesis: the
constant `Storage::DATABASE` is 15 (`StorageDatabaseSpec`).
Intent: the code database.rs:1229-1238 (`get_total_size` asks `do_table_size_query` for
`MetricsStorage::DATABASE`). -/
theorem get_total_size_query (self : database.KeystoreDB)
    (hdb : StorageDatabaseSpec) :
    database.KeystoreDB.get_total_size self =
      database.KeystoreDB.do_table_size_query self 15#i32 (toStr
        ("SELECT page_count * page_size, freelist_count * page_size\n" ++
         "             FROM pragma_page_count(\'persistent\'),\n" ++
         "                  pragma_page_size(\'persistent\'),\n" ++
         "                  persistent.pragma_freelist_count();"))
        (Array.to_slice (Std.Array.empty Str)) := by
  sorry

/-- conditional: when the first attempt of the size query gives the columns `a` and `b`, the result
of `get_total_size` is `Ok` of the stats for the storage type `DATABASE` (15) with `size` `a` and
`unused_size` `b` (the page count and the free-list count of the `persistent` schema, each times the
page size). The database returned keeps the `gc` and `perboot` of `self` (`DbFrame`). Hypotheses:
`Storage::DATABASE` is 15 (`StorageDatabaseSpec`); the contract for `do_table_size_query` with the
observations `walks`, `code` and `first`; the first attempt of the query on `page_count`,
`page_size` and `freelist_count` gives `Ok (a, b)`; the call returns `(r, self1)`. An attempt that
ends in a busy or locked error is retried, and a later attempt can read another state: that case is
not stated (idealisation I4).
Intent: the code database.rs:1229-1238 and 1219-1226, the struct database.rs:823-827 (no method
assigns `gc` or `perboot`), and the tests `test_query_all_valid_table_sizes`
(database/tests.rs:2350) and `test_verify_key_table_size_reporting` (database/tests.rs:2424), which
read the total size. -/
theorem get_total_size_stats (self self1 : database.KeystoreDB)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (first : database.KeystoreDB → Str → Slice Str →
      core.result.Result (Std.I32 × Std.I32) anyhow.Error)
    (root : anyhow.Error → ErrRoot)
    (r : core.result.Result StorageStats.StorageStats anyhow.Error) (a b : Std.I32)
    (hdb : StorageDatabaseSpec)
    (hc : DoTableSizeQueryContract walks code first root)
    (hfirst : first self (toStr
        ("SELECT page_count * page_size, freelist_count * page_size\n" ++
         "             FROM pragma_page_count(\'persistent\'),\n" ++
         "                  pragma_page_size(\'persistent\'),\n" ++
         "                  persistent.pragma_freelist_count();"))
        (Array.to_slice (Std.Array.empty Str)) = .Ok (a, b))
    (hres : database.KeystoreDB.get_total_size self = ok (r, self1)) :
    r = .Ok { storage_type := 15#i32, size := a, unused_size := b } ∧
      DbFrame self self1 := by
  sorry

/-- conditional: when the first attempt of the size query fails with an error `e` that is final
(its cause chain can be walked and its root cause is not an SQLite busy or locked error), the
result of `get_total_size` is an error with the root cause of `e`. The database returned keeps the
`gc` and `perboot` of `self` (`DbFrame`). Hypotheses: `Storage::DATABASE` evaluates to `s`; the
contract for `do_table_size_query` with the observations `walks`, `code` and `first`; the first
attempt of the query gives `Err e`, and `e` is final (`FinalError`); the call returns `(r, self1)`.
message text not specified (idealisation I6)
Intent: the struct database.rs:823-827 (no method assigns `gc` or `perboot`), the code
database.rs:1219-1225 (`with_transaction(..)?` passes the error on) and the doc comment
database.rs:1576-1578 (only busy and locked errors are retried). -/
theorem get_total_size_error (self self1 : database.KeystoreDB) (s : Storage.Storage)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (first : database.KeystoreDB → Str → Slice Str →
      core.result.Result (Std.I32 × Std.I32) anyhow.Error)
    (root : anyhow.Error → ErrRoot)
    (r : core.result.Result StorageStats.StorageStats anyhow.Error) (e : anyhow.Error)
    (hdb : Storage.Storage.DATABASE = ok s)
    (hc : DoTableSizeQueryContract walks code first root)
    (hfirst : first self (toStr
        ("SELECT page_count * page_size, freelist_count * page_size\n" ++
         "             FROM pragma_page_count(\'persistent\'),\n" ++
         "                  pragma_page_size(\'persistent\'),\n" ++
         "                  persistent.pragma_freelist_count();"))
        (Array.to_slice (Std.Array.empty Str)) = .Err e) (hfinal : FinalError walks code e)
    (hres : database.KeystoreDB.get_total_size self = ok (r, self1)) :
    (∃ e', r = .Err e' ∧ root e' = root e) ∧ DbFrame self self1 := by
  sorry
