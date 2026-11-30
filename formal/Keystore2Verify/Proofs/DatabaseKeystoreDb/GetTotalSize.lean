import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

open android_security_metrics.aidl.android.security.metrics

/-- conditional: the constant `Storage::DATABASE` evaluates to `s`. The result, and the returned
database, are those of `do_table_size_query` for the storage type `s`, the query on
`page_count`, `page_size` and `freelist_count` of the `persistent` schema, and no parameters.
Nothing is said about the size values. -/
theorem get_total_size_query (self : database.KeystoreDB) (s : Storage.Storage)
    (hdb : Storage.Storage.DATABASE = ok s) :
    database.KeystoreDB.get_total_size self =
      database.KeystoreDB.do_table_size_query self s (toStr
        ("SELECT page_count * page_size, freelist_count * page_size\n" ++
         "             FROM pragma_page_count(\'persistent\'),\n" ++
         "                  pragma_page_size(\'persistent\'),\n" ++
         "                  persistent.pragma_freelist_count();"))
        (Array.to_slice (Std.Array.empty Str)) := by
  sorry

/-- conditional: when `get_total_size` returns `Ok stats`, `stats` is for the storage type
`DATABASE`, its `size` is column 0 and its `unused_size` column 1 of the first row of the query on
`page_count`, `page_size` and `freelist_count` (the page count and the free-list count, each times
the page size). Hypotheses: `Storage::DATABASE` evaluates to `s`; the contract for
`do_table_size_query` with the observation `cols`; the call returns `(Ok stats, self1)`.
Intent: the code database.rs:1229-1238 and 1219-1226, and the tests
`test_query_all_valid_table_sizes` (database/tests.rs:2350) and
`test_verify_key_table_size_reporting` (database/tests.rs:2424), which read the total size. -/
theorem get_total_size_stats (self self1 : database.KeystoreDB) (s : Storage.Storage)
    (cols : database.KeystoreDB → Str → Slice Str → Option (Std.I32 × Std.I32))
    (stats : StorageStats.StorageStats)
    (hdb : Storage.Storage.DATABASE = ok s)
    (hc : DoTableSizeQueryContract cols)
    (hres : database.KeystoreDB.get_total_size self = ok (.Ok stats, self1)) :
    ∃ a b, cols self (toStr
        ("SELECT page_count * page_size, freelist_count * page_size\n" ++
         "             FROM pragma_page_count(\'persistent\'),\n" ++
         "                  pragma_page_size(\'persistent\'),\n" ++
         "                  persistent.pragma_freelist_count();"))
        (Array.to_slice (Std.Array.empty Str)) = some (a, b) ∧
      stats = { storage_type := s, size := a, unused_size := b } := by
  sorry
