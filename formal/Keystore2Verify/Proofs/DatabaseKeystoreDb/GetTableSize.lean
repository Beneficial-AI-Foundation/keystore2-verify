import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

open android_security_metrics.aidl.android.security.metrics

/-- exact: the result, and the returned database, are those of `do_table_size_query` for the
storage type `storage_type`, the query on `dbstat` with the two parameters `schema` (`?1`) and
`table` (`?2`), in this order. Both strings are passed on unchanged, an empty one included. -/
theorem get_table_size_query (self : database.KeystoreDB) (storage_type : Storage.Storage)
    (schema table : Str) :
    database.KeystoreDB.get_table_size self storage_type schema table =
      database.KeystoreDB.do_table_size_query self storage_type (toStr
        "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;")
        (Array.to_slice (Array.make 2#usize [ schema, table ])) := by
  sorry

/-- conditional: when `get_table_size` returns `Ok stats`, `stats` is for the requested storage type,
its `size` is column 0 (`pgsize`) and its `unused_size` column 1 (`unused`) of the first row of the
query on `dbstat` for the schema `schema` and the table or index `table`. Hypotheses: the contract
for `do_table_size_query` with the observation `cols`; the call returns `(Ok stats, self1)`.
Intent: the code database.rs:1240-1252 and 1219-1226, and the test
`test_query_all_valid_table_sizes` (database/tests.rs:2350). -/
theorem get_table_size_stats (self self1 : database.KeystoreDB) (storage_type : Storage.Storage)
    (schema table : Str)
    (cols : database.KeystoreDB → Str → Slice Str → Option (Std.I32 × Std.I32))
    (stats : StorageStats.StorageStats)
    (hc : DoTableSizeQueryContract cols)
    (hres : database.KeystoreDB.get_table_size self storage_type schema table =
      ok (.Ok stats, self1)) :
    ∃ a b, cols self (toStr
        "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;")
        (Array.to_slice (Array.make 2#usize [ schema, table ])) = some (a, b) ∧
      stats = { storage_type := storage_type, size := a, unused_size := b } := by
  sorry
