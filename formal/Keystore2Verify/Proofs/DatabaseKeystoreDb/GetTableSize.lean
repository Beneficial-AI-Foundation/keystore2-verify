/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `KeystoreDB::get_table_size`

Specifications for querying table storage size statistics.

Source: "keystore2/src/database.rs"
-/

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

open android_security_metrics.aidl.android.security.metrics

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
    (first : TableSizeFirst)
    (root : anyhow.Error → ErrRoot)
    (r : core.result.Result StorageStats.StorageStats anyhow.Error) (a b : Std.I32)
    (hc : DoTableSizeQueryContract walks code first root)
    (hfirst : (first self (toStr
        "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;")
        (Array.to_slice (Array.make 2#usize [schema, table]))).outcome = .Ok (a, b))
    (hres : database.KeystoreDB.get_table_size self storage_type schema table = ok (r, self1)) :
    r = .Ok { storage_type := storage_type, size := a, unused_size := b } ∧
      DbFrame self self1 := by
  simp only [database.KeystoreDB.get_table_size, lift, bind_ok] at hres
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
theorem get_table_size_error (self self1 : database.KeystoreDB) (storage_type : Storage.Storage)
    (schema table : Str)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (first : TableSizeFirst)
    (root : anyhow.Error → ErrRoot)
    (r : core.result.Result StorageStats.StorageStats anyhow.Error) (failure : TableSizeFailure)
    (hc : DoTableSizeQueryContract walks code first root)
    (hfirst : (first self (toStr
        "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;")
        (Array.to_slice (Array.make 2#usize [schema, table]))).outcome = .Err failure)
    (hfinal : failure.isFinal first walks code)
    (hres : database.KeystoreDB.get_table_size self storage_type schema table = ok (r, self1)) :
    (∃ e, r = .Err e ∧ failure.returnedAs first walks code root e) ∧ DbFrame self self1 := by
  simp only [database.KeystoreDB.get_table_size, lift, bind_ok] at hres
  have h := hc _ _ _ _ _ _ hres
  exact ⟨h.2.2 failure hfirst hfinal, h.1⟩

end Keystore2Verify.DatabaseKeystoreDb

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open android_security_metrics.aidl.android.security.metrics

/-- **Spec theorem for
`keystore2::database::{keystore2::database::KeystoreDB}::get_table_size`**

boundary(KeystoreDB::do_table_size_query): `do_table_size_query` is left opaque by extraction, so
the `DbFrame`, `StorageStats`, and final-error postconditions come from its contract
(`DoTableSizeQueryContract walks code first root`), while `get_table_size` proves forwarding of
`storage_type`, the `dbstat` query SQL, and the 2-element `[schema, table]` parameter slice.
message text not specified (idealisation I6).
conditional: when `do_table_size_query` returns on the `dbstat` query with parameters
`[schema, table]`, `get_table_size` returns `(res, self1)` preserving `self.gc` and
`self.perboot` (`DbFrame`); if the first attempt yields `Ok (a, b)` then `res` is `Ok` of
`StorageStats` for `storage_type` with `size := a` and `unused_size := b`, and if the first
attempt ends in a final error `failure` then `res` is `Err e` satisfying
`failure.returnedAs first walks code root e`.
Intent: database.rs:1240-1252 (`get_table_size` queries `dbstat(?1)` for `name=?2`),
database.rs:823-827 (`DbFrame`), and database/tests.rs:2350. -/
@[step]
theorem get_table_size_spec (self : database.KeystoreDB) (storage_type : Storage.Storage)
    (schema table : Str)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (first : TableSizeFirst) (root : anyhow.Error → ErrRoot)
    (hc : DoTableSizeQueryContract walks code first root)
    (hret : do_table_size_query self storage_type (toStr
        "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;")
        (Array.to_slice (Array.make 2#usize [schema, table])) ⦃ fun _ => True ⦄) :
    get_table_size self storage_type schema table ⦃
        ((res : core.result.Result StorageStats.StorageStats anyhow.Error),
          (self1 : database.KeystoreDB)) =>
      DbFrame self self1 ∧
      (∀ a b, (first self (toStr
          "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;")
          (Array.to_slice (Array.make 2#usize [schema, table]))).outcome = .Ok (a, b) →
        res = .Ok { storage_type := storage_type, size := a, unused_size := b }) ∧
      (∀ failure, (first self (toStr
          "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;")
          (Array.to_slice (Array.make 2#usize [schema, table]))).outcome = .Err failure →
        failure.isFinal first walks code →
        ∃ e, res = .Err e ∧ failure.returnedAs first walks code root e) ⦄ := by
  unfold get_table_size
  simp only [lift, bind_ok]
  step with Keystore2Verify.StepAdapters.spec_with_eq hret as ⟨res, self1, hres⟩
  exact hc _ _ _ _ _ _ hres

end keystore2.database.KeystoreDB
