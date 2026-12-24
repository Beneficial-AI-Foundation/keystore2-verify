/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.DatabaseKeystoreDb.GetStorageStat
import Keystore2Verify.Proofs.Externals.Satisfiable

/-!
# Regression tests for `KeystoreDB::get_storage_stat_spec`

Tests directly exercising the exported `get_storage_stat_spec` on the `DATABASE` (`15`)
and table/index (`KEY_ENTRY = 1`, etc.) storage categories that the previous primary
specification excluded through `storage_type.val ≠ storageDatabase` and
`storageTableName storage_type.val = none`, together with a witness of the query premises exercising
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

/-- The two parameter lists of the size queries are different. -/
private theorem databaseParams_ne_tableParams :
    Array.to_slice (Std.Array.empty Str) ≠
      Array.to_slice (Array.make 2#usize [toStr "persistent", toStr "keyentry"]) := by
  intro h
  have := congrArg (fun s : Slice Str => s.val.length) h
  simp [Array.to_slice, Std.Array.empty, Array.make] at this

/-- The query premises of `get_storage_stat_spec` for `DATABASE` (`15#i32`) and `KEY_ENTRY`
(`1#i32`) are jointly satisfiable with the contract `DoTableSizeQueryAssumption`. The first
attempt is a `TableSizeFirst` whose two selected rows are the rows `rowDb` and `rowTab` with the
given column reads (`TableSizeRowRun.decoded`), and `do_table_size_query` returns the exact
`StorageStats` of each, with the database unchanged. `StorageDatabaseSpec` (`AidlConstAssumption`
at `15#i32`), the watchdog call and the `AUTH_TOKEN` size bound hold as well. -/
theorem get_storage_stat_premises_satisfiable
    (self : database.KeystoreDB)
    (rowDb : rusqlite.row.Row) (hDb0 : sizeColumn rowDb 0#usize = ok (.Ok 81920#i32))
    (hDb1 : sizeColumn rowDb 1#usize = ok (.Ok 8192#i32))
    (rowTab : rusqlite.row.Row) (hTab0 : sizeColumn rowTab 0#usize = ok (.Ok 4096#i32))
    (hTab1 : sizeColumn rowTab 1#usize = ok (.Ok 0#i32))
    (e0 : anyhow.Error) :
    ∃ (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
      (first : TableSizeFirst) (root : anyhow.Error → ErrRoot)
      (dtsq : database.KeystoreDB → Storage.Storage → Str → Slice Str →
        Result (core.result.Result StorageStats.StorageStats anyhow.Error × database.KeystoreDB))
      (watchFn : Str → Std.U64 → Storage.Storage → Result (Option Unit))
      (dbConst : Result Storage.Storage)
      (authLen : Nat → Result Std.Usize) (entrySize : Result Std.Usize),
      DoTableSizeQueryAssumption walks code first root dtsq ∧
      (database.KeystoreDB.do_table_size_query = dtsq →
        DoTableSizeQueryContract walks code first root) ∧
      (first self totalSizeSql (Array.to_slice (Std.Array.empty Str))).outcome =
        .Ok (81920#i32, 8192#i32) ∧
      dtsq self 15#i32 totalSizeSql (Array.to_slice (Std.Array.empty Str)) =
        ok (.Ok { storage_type := 15#i32, size := 81920#i32, unused_size := 8192#i32 }, self) ∧
      (first self tableSizeSql
        (Array.to_slice (Array.make 2#usize [toStr "persistent", toStr "keyentry"]))).outcome =
        .Ok (4096#i32, 0#i32) ∧
      dtsq self 1#i32 tableSizeSql
        (Array.to_slice (Array.make 2#usize [toStr "persistent", toStr "keyentry"])) =
        ok (.Ok { storage_type := 1#i32, size := 4096#i32, unused_size := 0#i32 }, self) ∧
      DbFrame self self ∧
      ExternalsMore.AidlConstAssumption dbConst 15#i32 ∧
      watchFn (toStr "KeystoreDB::get_storage_stat") 500#u64 15#i32 = ok (some ()) ∧
      authLen 0 = ok 1#usize ∧ entrySize = ok 72#usize ∧
      (((1#usize).val * (72#usize).val : Nat) : Int) ≤ Std.I32.max := by
  classical
  let p1 : Slice Str := Array.to_slice (Std.Array.empty Str)
  let p2 : Slice Str :=
    Array.to_slice (Array.make 2#usize [toStr "persistent", toStr "keyentry"])
  let first : TableSizeFirst :=
    { attempt := fun s q ps =>
        if s = self ∧ q = totalSizeSql ∧ ps = p1 then
          .selected rowDb (.decoded 81920#i32 8192#i32 hDb0 hDb1 (.Ok ()))
        else if s = self ∧ q = tableSizeSql ∧ ps = p2 then
          .selected rowTab (.decoded 4096#i32 0#i32 hTab0 hTab1 (.Ok ()))
        else .beforeRow e0
      walksSql := fun _ => False
      rootSql := fun _ => .other
      codeSql := fun _ => .notSqlite
      cause := fun _ => none }
  have hne : p1 ≠ p2 := databaseParams_ne_tableParams
  have hdb : (first self totalSizeSql p1).outcome = .Ok (81920#i32, 8192#i32) := by
    simp [first, TableSizeAttempt.outcome]
  have htab : (first self tableSizeSql p2).outcome = .Ok (4096#i32, 0#i32) := by
    simp [first, TableSizeAttempt.outcome, hne.symm]
  obtain ⟨dtsq0, hdtsq0, -⟩ := WitnessC2.do_table_size_query_satisfiable (fun _ => True)
    (fun _ => .notSqlite) first (fun _ => .other) (fun _ => e0) (fun _ h => h.elim)
  let dtsq : database.KeystoreDB → Storage.Storage → Str → Slice Str →
      Result (core.result.Result StorageStats.StorageStats anyhow.Error × database.KeystoreDB) :=
    fun s st q ps =>
      if s = self ∧ st = 15#i32 ∧ q = totalSizeSql ∧ ps = p1 then
        ok (.Ok { storage_type := 15#i32, size := 81920#i32, unused_size := 8192#i32 }, self)
      else if s = self ∧ st = 1#i32 ∧ q = tableSizeSql ∧ ps = p2 then
        ok (.Ok { storage_type := 1#i32, size := 4096#i32, unused_size := 0#i32 }, self)
      else dtsq0 s st q ps
  have hdtsq : DoTableSizeQueryAssumption (fun _ => True) (fun _ => .notSqlite) first
      (fun _ => .other) dtsq := by
    intro s st q ps r s1 h
    by_cases h1 : s = self ∧ st = 15#i32 ∧ q = totalSizeSql ∧ ps = p1
    · have e : dtsq s st q ps =
          ok (.Ok { storage_type := 15#i32, size := 81920#i32, unused_size := 8192#i32 }, self) :=
        ite_eq_left h1
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
      rw [e] at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨rfl, rfl⟩, fun a b hab => ?_, fun f hf => ?_⟩
      · rw [hdb] at hab
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hab
        obtain ⟨rfl, rfl⟩ := hab
        rfl
      · rw [hdb] at hf; cases hf
    · by_cases h2 : s = self ∧ st = 1#i32 ∧ q = tableSizeSql ∧ ps = p2
      · have e : dtsq s st q ps =
            ok (.Ok { storage_type := 1#i32, size := 4096#i32, unused_size := 0#i32 }, self) :=
          (ite_eq_right h1).trans (ite_eq_left h2)
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
        rw [e] at h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨⟨rfl, rfl⟩, fun a b hab => ?_, fun f hf => ?_⟩
        · rw [htab] at hab
          simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hab
          obtain ⟨rfl, rfl⟩ := hab
          rfl
        · rw [htab] at hf; cases hf
      · simp only [dtsq, h1, h2, ↓reduceIte] at h
        exact hdtsq0 s st q ps r s1 h
  have hret1 : dtsq self 15#i32 totalSizeSql p1 =
      ok (.Ok { storage_type := 15#i32, size := 81920#i32, unused_size := 8192#i32 }, self) := by
    simp [dtsq]
  have hret2 : dtsq self 1#i32 tableSizeSql p2 =
      ok (.Ok { storage_type := 1#i32, size := 4096#i32, unused_size := 0#i32 }, self) := by
    have h1 : ¬ ((1#i32 : Storage.Storage) = 15#i32) := by decide
    simp [dtsq, h1]
  exact ⟨fun _ => True, fun _ => .notSqlite, first, fun _ => .other, dtsq,
    fun _ _ _ => ok (some ()), ok 15#i32, fun _ => ok 1#usize, ok 72#usize, hdtsq,
    fun h => by unfold DoTableSizeQueryContract; rw [h]; exact hdtsq,
    hdb, hret1, htab, hret2, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, by scalar_tac⟩

end Keystore2Verify.Tests.DatabaseKeystoreDb.GetStorageStat
