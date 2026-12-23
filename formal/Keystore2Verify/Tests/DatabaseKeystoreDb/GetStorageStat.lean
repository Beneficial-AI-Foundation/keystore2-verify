/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.DatabaseKeystoreDb.GetStorageStat

/-!
# Regression tests for `KeystoreDB::get_storage_stat_spec`

Tests covering the `DATABASE` (`15`) and table/index (`KEY_ENTRY = 1`, etc.)
storage categories that the previous primary specification excluded through
`storage_type.val ≠ storageDatabase` and `storageTableName storage_type.val = none`,
together with a concrete parametric witness showing the query premises are
jointly satisfiable.
-/

namespace Keystore2Verify.Tests.DatabaseKeystoreDb.GetStorageStat
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open database.perboot.PerbootDB renaming auth_tokens_len → authTokensLen
open android_security_metrics.aidl.android.security.metrics

/-- SQL query used by `get_total_size` for `Storage::DATABASE`. -/
private def totalSizeSql : Str :=
  toStr
    ("SELECT page_count * page_size, freelist_count * page_size\n" ++
     "             FROM pragma_page_count('persistent'),\n" ++
     "                  pragma_page_size('persistent'),\n" ++
     "                  persistent.pragma_freelist_count();")

/-- SQL query used by `get_table_size` for table and index categories. -/
private def tableSizeSql : Str :=
  toStr "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;"

/-- Previous domain guard of `get_storage_stat_spec` excluding all SQLite arms. -/
private def oldPre (st : Storage.Storage) : Prop :=
  st.val ≠ storageDatabase ∧ storageTableName st.val = none

/-- Strengthened postcondition of `get_storage_stat_spec` on `(res, db1)`. -/
private def newPost (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (st : Storage.Storage)
    (res : core.result.Result StorageStats.StorageStats anyhow.Error)
    (db1 : database.KeystoreDB) : Prop :=
  (st.val = storageDatabase →
    ∀ (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
      (first : TableSizeFirst),
      StorageDatabaseSpec → DoTableSizeQueryContract walks code first root →
      DbFrame self db1 ∧
      (∀ a b, (first self totalSizeSql (Array.to_slice (Std.Array.empty Str))).outcome =
          .Ok (a, b) →
        res = .Ok { storage_type := 15#i32, size := a, unused_size := b }) ∧
      (∀ failure, (first self totalSizeSql (Array.to_slice (Std.Array.empty Str))).outcome =
          .Err failure →
        failure.isFinal first walks code →
        ∃ e, res = .Err e ∧ failure.returnedAs first walks code root e)) ∧
  (∀ t, storageTableName st.val = some t →
    ∀ (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
      (first : TableSizeFirst),
      DoTableSizeQueryContract walks code first root →
      DbFrame self db1 ∧
      (∀ a b, (first self tableSizeSql
          (Array.to_slice (Array.make 2#usize [toStr "persistent", t]))).outcome = .Ok (a, b) →
        res = .Ok { storage_type := st, size := a, unused_size := b }) ∧
      (∀ failure, (first self tableSizeSql
          (Array.to_slice (Array.make 2#usize [toStr "persistent", t]))).outcome = .Err failure →
        failure.isFinal first walks code →
        ∃ e, res = .Err e ∧ failure.returnedAs first walks code root e)) ∧
  (st.val ≠ storageDatabase → storageTableName st.val = none →
    db1 = self ∧
    match res with
    | .Ok stats => st.val = storageAuthToken ∧ ∃ (pd : database.perboot.PerbootDB)
        (n sz : Std.Usize), arcDeref alloc.alloc.Global self.perboot = ok pd ∧
        authTokensLen pd = ok n ∧ core.mem.size_of database.AuthTokenEntry = ok sz ∧
        stats.storage_type = st ∧ stats.unused_size = 0#i32 ∧
        stats.size.val = ((n.val * sz.val : Nat) : Int)
    | .Err e => st.val ≠ storageAuthToken ∧ root e = ErrRoot.other)

/-- Against the old specification: `Storage::DATABASE` (`15#i32`) and
`Storage::KEY_ENTRY` (`1#i32`) both violate `oldPre`. -/
theorem get_storage_stat_sqlite_arms_old_gap :
    ¬ oldPre 15#i32 ∧ ¬ oldPre 1#i32 := by
  refine ⟨fun h => h.1 (by decide), fun h => ?_⟩
  have h1 : storageTableName (1#i32 : Storage.Storage).val ≠ none := by decide
  exact h1 h.2

/-- Against the new specification: on `Storage::DATABASE` (`15#i32`) when the
first query attempt returns `Ok (81920#i32, 8192#i32)`, `newPost` forces the
exact `StorageStats` payload (rejecting `size = 0, unused_size = 0`) and
preserves `DbFrame`. -/
theorem get_storage_stat_database_new_covered
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (code : anyhow.Error → SqliteRootCode) (first : TableSizeFirst)
    (self db1 : database.KeystoreDB)
    (res : core.result.Result StorageStats.StorageStats anyhow.Error)
    (hsd : StorageDatabaseSpec)
    (hc : DoTableSizeQueryContract walks code first root)
    (hok : (first self totalSizeSql (Array.to_slice (Std.Array.empty Str))).outcome =
      .Ok (81920#i32, 8192#i32))
    (hpost : newPost root self 15#i32 res db1) :
    res = .Ok { storage_type := 15#i32, size := 81920#i32, unused_size := 8192#i32 } ∧
    res ≠ .Ok { storage_type := 15#i32, size := 0#i32, unused_size := 0#i32 } ∧
    DbFrame self db1 := by
  have ⟨hframe, hok_post, _⟩ := hpost.1 (by decide) walks code first hsd hc
  have hres := hok_post 81920#i32 8192#i32 hok
  refine ⟨hres, ?_, hframe⟩
  rw [hres]
  intro heq
  cases heq

/-- Against the old specification: a stub that fails `DATABASE` and every SQLite
table arm satisfies the old postcondition on all inputs meeting `oldPre`. -/
theorem get_storage_stat_caller_sqlite_old_weak :
    let stub : Storage.Storage →
        Result (core.result.Result StorageStats.StorageStats ErrRoot × Unit) :=
      fun st =>
        if st = 11#i32 then
          ok (.Ok { storage_type := 11#i32, size := 72#i32, unused_size := 0#i32 }, ())
        else
          ok (.Err .other, ())
    (∀ st : Storage.Storage, oldPre st →
      stub st ⦃ fun (res, db1) => db1 = () ∧
        match res with
        | .Ok stats => st.val = storageAuthToken ∧ stats.storage_type = st ∧
            stats.unused_size = 0#i32 ∧ stats.size.val = 72
        | .Err e => st.val ≠ storageAuthToken ∧ e = ErrRoot.other ⦄) ∧
    (∀ stats, stub 15#i32 ≠ ok (.Ok stats, ())) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro st _
    split_ifs with h
    · subst h
      exact (WP.spec_ok _).2 ⟨rfl, by decide, rfl, rfl, by decide⟩
    · refine (WP.spec_ok _).2 ⟨rfl, ?_, rfl⟩
      intro hv
      exact h (IScalar.val_eq_imp st 11#i32 (by simpa [storageAuthToken] using hv))
  · intro stats h
    have hne : (15#i32 : Storage.Storage) ≠ 11#i32 := by decide
    simp only [hne, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    cases h.1

/-- Against the new specification: from `newPost` alone, every table/index arm
(`storageTableName st.val = some t`) whose first query attempt yields `Ok (a, b)`
returns `Ok { storage_type := st, size := a, unused_size := b }` and preserves
`DbFrame`. -/
theorem get_storage_stat_caller_table_new_proved
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (code : anyhow.Error → SqliteRootCode) (first : TableSizeFirst)
    (self db1 : database.KeystoreDB) (st : Storage.Storage) (t : Str)
    (a b : Std.I32)
    (res : core.result.Result StorageStats.StorageStats anyhow.Error)
    (ht : storageTableName st.val = some t)
    (hc : DoTableSizeQueryContract walks code first root)
    (hok : (first self tableSizeSql
      (Array.to_slice (Array.make 2#usize [toStr "persistent", t]))).outcome = .Ok (a, b))
    (hpost : newPost root self st res db1) :
    res = .Ok { storage_type := st, size := a, unused_size := b } ∧ DbFrame self db1 := by
  have ⟨hframe, hok_post, _⟩ := hpost.2.1 t ht walks code first hc
  exact ⟨hok_post a b hok, hframe⟩

/-- Parametric witness showing that the query premises for `DATABASE` (`15#i32`),
`KEY_ENTRY` (`1#i32`), and `AUTH_TOKEN` (`11#i32`, 1 entry of 72 bytes) are
jointly satisfiable. -/
theorem get_storage_stat_premises_satisfiable :
    ∃ (watchFn : Str → Std.U64 → Storage.Storage → Result (Option Unit))
      (dbConst : Result Storage.Storage)
      (queryFn : Unit → Storage.Storage → Str → Slice Str →
        Result (core.result.Result StorageStats.StorageStats ErrRoot × Unit))
      (authLen : Unit → Result Std.Usize)
      (entrySize : Result Std.Usize),
      watchFn (toStr "KeystoreDB::get_storage_stat") 500#u64 15#i32 = ok (some ()) ∧
      dbConst = ok 15#i32 ∧
      queryFn () 15#i32 totalSizeSql (Array.to_slice (Std.Array.empty Str)) =
        ok (.Ok { storage_type := 15#i32, size := 81920#i32, unused_size := 8192#i32 }, ()) ∧
      queryFn () 1#i32 tableSizeSql
        (Array.to_slice (Array.make 2#usize [toStr "persistent", toStr "keyentry"])) =
        ok (.Ok { storage_type := 1#i32, size := 4096#i32, unused_size := 0#i32 }, ()) ∧
      authLen () = ok 1#usize ∧
      entrySize = ok 72#usize ∧
      (((1#usize).val * (72#usize).val : Nat) : Int) ≤ Std.I32.max :=
  ⟨fun _ _ _ => ok (some ()), ok 15#i32,
   fun _ st _ _ =>
     if st = 15#i32 then
       ok (.Ok { storage_type := 15#i32, size := 81920#i32, unused_size := 8192#i32 }, ())
     else
       ok (.Ok { storage_type := st, size := 4096#i32, unused_size := 0#i32 }, ()),
   fun _ => ok 1#usize, ok 72#usize, rfl, rfl,
   by simp,
   by
     dsimp only
     have hne : (1#i32 : Storage.Storage) ≠ 15#i32 := by decide
     simp [hne],
   rfl, rfl, by scalar_tac⟩

end Keystore2Verify.Tests.DatabaseKeystoreDb.GetStorageStat
