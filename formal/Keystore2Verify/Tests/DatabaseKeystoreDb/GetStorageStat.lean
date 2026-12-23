/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.DatabaseKeystoreDb.GetStorageStat

/-!
# Regression tests for `KeystoreDB::get_storage_stat_spec`

Tests directly exercising the exported `get_storage_stat_spec` on the `DATABASE` (`15`)
and table/index (`KEY_ENTRY = 1`, etc.) storage categories that the previous primary
specification excluded through `storage_type.val ≠ storageDatabase` and
`storageTableName storage_type.val = none`, together with a parametric witness exercising
`AidlConstAssumption` and frame preservation (`gc`/`perboot`).
-/

namespace Keystore2Verify.Tests.DatabaseKeystoreDb.GetStorageStat
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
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

/-- Against the old specification: `Storage::DATABASE` (`15#i32`) and
`Storage::KEY_ENTRY` (`1#i32`) both violate `oldPre`. -/
theorem get_storage_stat_sqlite_arms_old_gap :
    ¬ oldPre 15#i32 ∧ ¬ oldPre 1#i32 := by
  refine ⟨fun h => h.1 (by decide), fun h => ?_⟩
  have h1 : storageTableName (1#i32 : Storage.Storage).val ≠ none := by decide
  exact h1 h.2

/-- Direct application of `get_storage_stat_spec` on `Storage::DATABASE` (`15#i32`): when the
first query attempt returns `Ok (81920#i32, 8192#i32)`, `get_storage_stat` returns the exact
`StorageStats` payload (rejecting `size = 0, unused_size = 0`) and preserves `DbFrame`. -/
theorem get_storage_stat_database_from_spec
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (code : anyhow.Error → SqliteRootCode) (first : TableSizeFirst)
    (self : database.KeystoreDB) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 15#i32 = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hsd : StorageDatabaseSpec)
    (hc : DoTableSizeQueryContract walks code first root)
    (hret : database.KeystoreDB.do_table_size_query self 15#i32 totalSizeSql
      (Array.to_slice (Std.Array.empty Str)) ⦃ fun _ => True ⦄)
    (hok : (first self totalSizeSql (Array.to_slice (Std.Array.empty Str))).outcome =
      .Ok (81920#i32, 8192#i32)) :
    database.KeystoreDB.get_storage_stat self 15#i32 ⦃ fun (res, db1) =>
      res = .Ok { storage_type := 15#i32, size := 81920#i32, unused_size := 8192#i32 } ∧
      res ≠ .Ok { storage_type := 15#i32, size := 0#i32, unused_size := 0#i32 } ∧
      DbFrame self db1 ⦄ := by
  have hspec := database.KeystoreDB.get_storage_stat_spec root self 15#i32 w hw drops hwdrop
    (fun _ => ⟨walks, code, first, hsd, hc, hret⟩)
    (fun t ht => by have h15 : storageTableName (15#i32 : Storage.Storage).val = none := by decide
                    rw [h15] at ht; cases ht)
    (fun h => absurd h (by decide))
    (fun h => absurd (by decide) h)
  refine WP.spec_mono hspec ?_
  rintro ⟨res, db1⟩ hpost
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

/-- Direct application of `get_storage_stat_spec` on any table/index arm
(`storageTableName st.val = some t`): when the first query attempt yields `Ok (a, b)`,
`get_storage_stat` returns `Ok { storage_type := st, size := a, unused_size := b }` and
preserves `DbFrame`. -/
theorem get_storage_stat_caller_table_from_spec
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (code : anyhow.Error → SqliteRootCode) (first : TableSizeFirst)
    (self : database.KeystoreDB) (st : Storage.Storage) (t : Str)
    (a b : Std.I32) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 st = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (ht : storageTableName st.val = some t)
    (hc : DoTableSizeQueryContract walks code first root)
    (hret : database.KeystoreDB.do_table_size_query self st tableSizeSql
      (Array.to_slice (Array.make 2#usize [toStr "persistent", t])) ⦃ fun _ => True ⦄)
    (hok : (first self tableSizeSql
      (Array.to_slice (Array.make 2#usize [toStr "persistent", t]))).outcome = .Ok (a, b)) :
    database.KeystoreDB.get_storage_stat self st ⦃ fun (res, db1) =>
      res = .Ok { storage_type := st, size := a, unused_size := b } ∧ DbFrame self db1 ⦄ := by
  have hneDb : st.val ≠ storageDatabase := by
    intro h; rw [h] at ht
    have hnone : storageTableName storageDatabase = none := by decide
    rw [hnone] at ht; cases ht
  have hneAuth : st.val ≠ storageAuthToken := by
    intro h; rw [h] at ht
    have hnone : storageTableName storageAuthToken = none := by decide
    rw [hnone] at ht; cases ht
  have hspec := database.KeystoreDB.get_storage_stat_spec root self st w hw drops hwdrop
    (fun h => absurd h hneDb)
    (fun t' ht' => by rw [ht] at ht'; cases ht'; exact ⟨walks, code, first, hc, hret⟩)
    (fun h => absurd h hneAuth)
    (fun _ hnone => by rw [ht] at hnone; cases hnone)
  refine WP.spec_mono hspec ?_
  rintro ⟨res, db1⟩ hpost
  have ⟨hframe, hok_post, _⟩ := hpost.2.1 t ht walks code first hc
  exact ⟨hok_post a b hok, hframe⟩

/-- Parametric witness showing that `StorageDatabaseSpec` (`AidlConstAssumption _ 15#i32`),
frame preservation (`gc`, `perboot` unchanged across connection updates), and the query
premises for `DATABASE` (`15#i32`), `KEY_ENTRY` (`1#i32`), and `AUTH_TOKEN` (`11#i32`, 1 entry
of 72 bytes) are jointly satisfiable. -/
theorem get_storage_stat_premises_satisfiable :
    ∃ (Db : Type) (connOf gcOf perbootOf : Db → Nat)
      (watchFn : Str → Std.U64 → Storage.Storage → Result (Option Unit))
      (dbConst : Result Storage.Storage)
      (queryFn : Db → Storage.Storage → Str → Slice Str →
        Result (core.result.Result StorageStats.StorageStats ErrRoot × Db))
      (authLen : Nat → Result Std.Usize)
      (entrySize : Result Std.Usize),
      ExternalsMore.AidlConstAssumption dbConst 15#i32 ∧
      watchFn (toStr "KeystoreDB::get_storage_stat") 500#u64 15#i32 = ok (some ()) ∧
      (∀ db res db1,
        queryFn db 15#i32 totalSizeSql (Array.to_slice (Std.Array.empty Str)) = ok (res, db1) →
        res = .Ok { storage_type := 15#i32, size := 81920#i32, unused_size := 8192#i32 } ∧
        gcOf db1 = gcOf db ∧ perbootOf db1 = perbootOf db) ∧
      (∀ db, ∃ db1,
        queryFn db 1#i32 tableSizeSql
          (Array.to_slice (Array.make 2#usize [toStr "persistent", toStr "keyentry"])) =
          ok (.Ok { storage_type := 1#i32, size := 4096#i32, unused_size := 0#i32 }, db1) ∧
        gcOf db1 = gcOf db ∧ perbootOf db1 = perbootOf db ∧ connOf db1 = connOf db + 1) ∧
      authLen 0 = ok 1#usize ∧
      entrySize = ok 72#usize ∧
      (((1#usize).val * (72#usize).val : Nat) : Int) ≤ Std.I32.max := by
  let Db := Nat × Nat × Nat
  let queryFn : Db → Storage.Storage → Str → Slice Str →
      Result (core.result.Result StorageStats.StorageStats ErrRoot × Db) :=
    fun db st _ _ =>
      let db' := (db.1 + 1, db.2.1, db.2.2)
      if st = 15#i32 then
        ok (.Ok { storage_type := 15#i32, size := 81920#i32, unused_size := 8192#i32 }, db')
      else
        ok (.Ok { storage_type := st, size := 4096#i32, unused_size := 0#i32 }, db')
  refine ⟨Db, Prod.fst, fun d => d.2.1, fun d => d.2.2,
    fun _ _ _ => ok (some ()), ok 15#i32, queryFn, fun _ => ok 1#usize, ok 72#usize,
    rfl, rfl, ?_, ?_, rfl, rfl, by scalar_tac⟩
  · intro db res db1 h
    simp only [queryFn, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  · intro db
    have hne : (1#i32 : Storage.Storage) ≠ 15#i32 := by decide
    exact ⟨(db.1 + 1, db.2.1, db.2.2), by simp only [queryFn, hne, ↓reduceIte], rfl, rfl, rfl⟩

end Keystore2Verify.Tests.DatabaseKeystoreDb.GetStorageStat
