/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `KeystoreDB::get_total_size`

Specifications for querying total database storage size statistics.

Source: "keystore2/src/database.rs"
-/

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

open android_security_metrics.aidl.android.security.metrics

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
    (first : TableSizeFirst)
    (root : anyhow.Error → ErrRoot)
    (r : core.result.Result StorageStats.StorageStats anyhow.Error) (a b : Std.I32)
    (hdb : StorageDatabaseSpec)
    (hc : DoTableSizeQueryContract walks code first root)
    (hfirst : (first self (toStr
        ("SELECT page_count * page_size, freelist_count * page_size\n" ++
         "             FROM pragma_page_count(\'persistent\'),\n" ++
         "                  pragma_page_size(\'persistent\'),\n" ++
         "                  persistent.pragma_freelist_count();"))
        (Array.to_slice (Std.Array.empty Str))).outcome = .Ok (a, b))
    (hres : database.KeystoreDB.get_total_size self = ok (r, self1)) :
    r = .Ok { storage_type := 15#i32, size := a, unused_size := b } ∧
      DbFrame self self1 := by
  have hq : database.KeystoreDB.get_total_size self =
      database.KeystoreDB.do_table_size_query self 15#i32 (toStr
        ("SELECT page_count * page_size, freelist_count * page_size\n" ++
         "             FROM pragma_page_count(\'persistent\'),\n" ++
         "                  pragma_page_size(\'persistent\'),\n" ++
         "                  persistent.pragma_freelist_count();"))
        (Array.to_slice (Std.Array.empty Str)) := by
    change Storage.Storage.DATABASE = ok (15#i32 : Storage.Storage) at hdb
    simp only [database.KeystoreDB.get_total_size, lift, hdb, bind_ok, String.reduceAppend]
  rw [hq] at hres
  have h := hc _ _ _ _ _ _ hres
  exact ⟨h.2.1 a b hfirst, h.1⟩

/-- conditional: a final error in the first attempt is returned with its root class.
For a failure of either ordered column read, finality is determined by the walk and code of
the original rusqlite error. The contextual result retains that cause, its root class and
its retry classification. The database keeps its `gc` and `perboot` fields.
Hypotheses: the observed first attempt, `DoTableSizeQueryContract`, and a returning call.
message text not specified (idealisation I6)
Intent: the struct database.rs:823-827 (no method assigns `gc` or `perboot`), the code
database.rs:1219-1225 (`with_transaction(..)?` passes the error on) and the doc comment
database.rs:1576-1578 (only busy and locked errors are retried). -/
theorem get_total_size_error (self self1 : database.KeystoreDB) (s : Storage.Storage)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (first : TableSizeFirst)
    (root : anyhow.Error → ErrRoot)
    (r : core.result.Result StorageStats.StorageStats anyhow.Error) (failure : TableSizeFailure)
    (hdb : Storage.Storage.DATABASE = ok s)
    (hc : DoTableSizeQueryContract walks code first root)
    (hfirst : (first self (toStr
        ("SELECT page_count * page_size, freelist_count * page_size\n" ++
         "             FROM pragma_page_count(\'persistent\'),\n" ++
         "                  pragma_page_size(\'persistent\'),\n" ++
         "                  persistent.pragma_freelist_count();"))
        (Array.to_slice (Std.Array.empty Str))).outcome = .Err failure)
    (hfinal : failure.isFinal first walks code)
    (hres : database.KeystoreDB.get_total_size self = ok (r, self1)) :
    (∃ e, r = .Err e ∧ failure.returnedAs first walks code root e) ∧ DbFrame self self1 := by
  simp only [database.KeystoreDB.get_total_size, lift, hdb, bind_ok] at hres
  simp only [String.reduceAppend] at hfirst
  have h := hc _ _ _ _ _ _ hres
  exact ⟨h.2.2 failure hfirst hfinal, h.1⟩

end Keystore2Verify.DatabaseKeystoreDb

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open android_security_metrics.aidl.android.security.metrics

/-- **Spec theorem for
`keystore2::database::{keystore2::database::KeystoreDB}::get_total_size`**

boundary(KeystoreDB::do_table_size_query): `do_table_size_query` is left opaque by extraction, so
the `DbFrame`, `StorageStats`, and final-error postconditions come from its contract
(`DoTableSizeQueryContract walks code first root`), while `get_total_size` proves resolution of
`Storage::DATABASE` (`15`) and forwarding of the `persistent` pragma size query and empty
parameter slice.
message text not specified (idealisation I6).
conditional: when `Storage::DATABASE` resolves to `15` (`StorageDatabaseSpec`) and
`do_table_size_query` returns on the total-size pragma query with empty parameters,
`get_total_size` returns `(res, self1)` preserving `self.gc` and `self.perboot` (`DbFrame`); if
the first attempt yields `Ok (a, b)` then `res` is `Ok` of `StorageStats` for `DATABASE` (`15`)
with `size := a` and `unused_size := b`, and if the first attempt ends in a final error `failure`
then `res` is `Err e` satisfying `failure.returnedAs first walks code root e`.
Intent: database.rs:1229-1238 (`get_total_size` queries `pragma_page_count`, `pragma_page_size`,
and `pragma_freelist_count` for `Storage::DATABASE`), database.rs:823-827 (`DbFrame`), and
database/tests.rs:2350, 2424. -/
@[step]
theorem get_total_size_spec (self : database.KeystoreDB)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (first : TableSizeFirst) (root : anyhow.Error → ErrRoot)
    (hdb : StorageDatabaseSpec)
    (hc : DoTableSizeQueryContract walks code first root)
    (hret : do_table_size_query self 15#i32 (toStr
        ("SELECT page_count * page_size, freelist_count * page_size\n" ++
         "             FROM pragma_page_count(\'persistent\'),\n" ++
         "                  pragma_page_size(\'persistent\'),\n" ++
         "                  persistent.pragma_freelist_count();"))
        (Array.to_slice (Std.Array.empty Str)) ⦃ fun _ => True ⦄) :
    get_total_size self ⦃
        ((res : core.result.Result StorageStats.StorageStats anyhow.Error),
          (self1 : database.KeystoreDB)) =>
      DbFrame self self1 ∧
      (∀ a b, (first self (toStr
          ("SELECT page_count * page_size, freelist_count * page_size\n" ++
           "             FROM pragma_page_count(\'persistent\'),\n" ++
           "                  pragma_page_size(\'persistent\'),\n" ++
           "                  persistent.pragma_freelist_count();"))
          (Array.to_slice (Std.Array.empty Str))).outcome = .Ok (a, b) →
        res = .Ok { storage_type := 15#i32, size := a, unused_size := b }) ∧
      (∀ failure, (first self (toStr
          ("SELECT page_count * page_size, freelist_count * page_size\n" ++
           "             FROM pragma_page_count(\'persistent\'),\n" ++
           "                  pragma_page_size(\'persistent\'),\n" ++
           "                  persistent.pragma_freelist_count();"))
          (Array.to_slice (Std.Array.empty Str))).outcome = .Err failure →
        failure.isFinal first walks code →
        ∃ e, res = .Err e ∧ failure.returnedAs first walks code root e) ⦄ := by
  have hq : get_total_size self =
      do_table_size_query self 15#i32 (toStr
        ("SELECT page_count * page_size, freelist_count * page_size\n" ++
         "             FROM pragma_page_count(\'persistent\'),\n" ++
         "                  pragma_page_size(\'persistent\'),\n" ++
         "                  persistent.pragma_freelist_count();"))
        (Array.to_slice (Std.Array.empty Str)) := by
    change Storage.Storage.DATABASE = ok (15#i32 : Storage.Storage) at hdb
    simp only [get_total_size, lift, hdb, bind_ok, String.reduceAppend]
  rw [hq]
  step with Keystore2Verify.StepAdapters.spec_with_eq hret as ⟨res, self1, hres⟩
  exact hc _ _ _ _ _ _ hres

end keystore2.database.KeystoreDB
