/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.DatabaseKeystoreDb.GetTableSize
import Keystore2Verify.Proofs.DatabaseKeystoreDb.GetTotalSize
import Keystore2Verify.Proofs.DatabasePerboot.PerbootDB

/-!
# Spec theorem for `keystore2::database::KeystoreDB::get_storage_stat`

`get_storage_stat` gives the statistics of one storage type: the size of the whole database, the
size of one table or index, or the size of the in-memory auth token set. Every other storage type
is an error.

`get_storage_stat` arms a watch point with `wd::watch_millis_with` (500 ms, with the storage type
as context) and keeps it (`_wp`) until it returns; the translation discards it at once. The watch
helpers are opaque and may panic or return `None` (idealisation I8), and dropping a watch point
disarms it, which locks the state of the watchdog and panics when that lock is poisoned
(keystore2/watchdog/src/lib.rs:42-45, 325-331; idealisation I1). So every statement takes the
outcome `w` of the call as a hypothesis, and a statement about a returning path also takes the
premise that the drop of `w` returns (`WatchDropReturns`). The disarm is not represented.

The spec theorem covers `AUTH_TOKEN` and the unsupported storage types; `DATABASE` and the storage
types of a table or an index delegate to `get_total_size` and `get_table_size`
(`get_storage_stat_database`, `get_storage_stat_table`).

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open database.perboot.PerbootDB renaming auth_tokens_len → authTokensLen
open android_security_metrics.aidl.android.security.metrics

attribute [local step] UScalar.hcast_inBounds_spec

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::get_storage_stat`**

boundary(PerbootDB::auth_tokens_len, core::mem::size_of): the statement pins the number `n` of
token entries that the read of the per-boot token set gives (one read, idealisation I3) and the
size `sz` of an entry; the token set is ambient state that the model does not represent.
dropped effect: the watch point is disarmed when it drops at the end of the call; the model
does not represent the disarm (idealisation I1).
conditional: the storage type is neither `DATABASE` nor a table or an index. For
`Storage::AUTH_TOKEN` (11), if the number of token entries `n` times the size `sz` of an entry is
at most `i32::MAX`, the database is returned unchanged and the result is `Ok` of statistics with
this storage type, `unused_size` zero, and `size` equal to `n * sz`. For a storage type that is not
`AUTH_TOKEN` either (0, 14, 16 and every other number), the result is an `Err` whose root cause is
a plain message, and the database is returned unchanged.
Hypotheses: `watch_millis_with` returns `w`, and so does the drop of `w` when the call returns
(`WatchDropReturns`). Only for `AUTH_TOKEN`: `deref` of the shared per-boot state returns `pd`;
`auth_tokens_len pd` returns `n` (the read lock is not poisoned); `size_of::<AuthTokenEntry>()`
returns `sz`; the product is at most `i32::MAX` (a larger product is
`get_storage_stat_auth_token_large`). Only for another storage type: `format` does not panic
(`AllocFmtFormatSpec`), and the assumption about `anyhow::Error::msg`.
message text not specified (idealisation I6)
Intent: database.rs:1290-1299 (the size of the in-memory token set, no unused size), the caller
`pull_storage_stats` (metrics_store.rs:627) and the test `test_verify_auth_table_size_reporting`
(database/tests.rs:2481-2493: the reported size grows when a token is added).
Intent: database.rs:1307 (any other storage type is an error, "Unsupported storage type"). -/
private theorem get_storage_stat_spec_other (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (storage_type : Storage.Storage)
    (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 storage_type = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hdb : storage_type.val ≠ storageDatabase) (htab : storageTableName storage_type.val = none)
    (hauth : storage_type.val = storageAuthToken → ∃ (pd : database.perboot.PerbootDB)
      (n sz : Std.Usize), arcDeref alloc.alloc.Global self.perboot = ok pd ∧
      authTokensLen pd = ok n ∧ core.mem.size_of database.AuthTokenEntry = ok sz ∧
      ((n.val * sz.val : Nat) : Int) ≤ Std.I32.max)
    (hother : storage_type.val ≠ storageAuthToken →
      AllocFmtFormatSpec ∧ AnyhowErrorMsgSpec root) :
    get_storage_stat self storage_type ⦃
        ((res : core.result.Result StorageStats.StorageStats anyhow.Error),
          (db1 : database.KeystoreDB)) =>
      db1 = self ∧
      match res with
      | .Ok stats => storage_type.val = storageAuthToken ∧ ∃ (pd : database.perboot.PerbootDB)
          (n sz : Std.Usize), arcDeref alloc.alloc.Global self.perboot = ok pd ∧
          authTokensLen pd = ok n ∧ core.mem.size_of database.AuthTokenEntry = ok sz ∧
          stats.storage_type = storage_type ∧ stats.unused_size = 0#i32 ∧
          stats.size.val = ((n.val * sz.val : Nat) : Int)
      | .Err e => storage_type.val ≠ storageAuthToken ∧ root e = ErrRoot.other ⦄ := by
  have _ := hwdrop
  unfold get_storage_stat
  step with Keystore2Verify.SpecStyle.spec_of_ok (p := fun _ => True) hw trivial
  split
  all_goals try (exact False.elim (hdb (by decide)))
  all_goals try (change some _ = none at htab; cases htab)
  · have hs : (11#i32 : Storage.Storage).val = storageAuthToken := by decide
    obtain ⟨pd, n, sz, hd, hn, hz, hbound⟩ := hauth hs
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hd as ⟨pd', hpd'⟩
    subst pd'
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hn as ⟨n', hn'⟩
    subst n'
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hz as ⟨sz', hsz'⟩
    subst sz'
    step*
    exact ⟨hs, pd, n, sz, hd, hn, hz, by scalar_tac⟩
  · rename_i hne15 hne1 hne2 hne3 hne4 hne5 hne6 hne7 hne8 hne9 hne10 hne11 hne12 hne13
    have hna : storage_type.val ≠ storageAuthToken :=
      fun h => hne11 (IScalar.val_eq_imp storage_type _ h)
    obtain ⟨hf, hm⟩ := hother hna
    have := fun s => (hm s).elim fun _ h =>
      Keystore2Verify.SpecStyle.spec_of_ok (p := fun e => root e = ErrRoot.other) h.1 h.2
    step*

end keystore2.database.KeystoreDB

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open database.perboot.PerbootDB renaming auth_tokens_len → authTokensLen

open android_security_metrics.aidl.android.security.metrics

/-- dropped effect: the watch point is disarmed when it drops at the end of the call; the model
does not represent the disarm (idealisation I1).
exact: for `Storage::DATABASE` (15) the result, and the returned database, are those of
`get_total_size`. Hypotheses: `watch_millis_with` returns `w`, and so does the drop of `w` when
the call returns (`WatchDropReturns`).
Intent: the storage statistics atom of IKeystoreMetrics.aidl:27-38 and the caller
`pull_storage_stats` (metrics_store.rs:616); database.rs:1253-1261. -/
theorem get_storage_stat_database (self : database.KeystoreDB) (st : Storage.Storage)
    (h : st.val = storageDatabase) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 st = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w) :
    database.KeystoreDB.get_storage_stat self st = database.KeystoreDB.get_total_size self := by
  have _ := hwdrop
  have he : st = (15#i32 : Storage.Storage) :=
    IScalar.val_eq_imp st _ (by simpa [storageDatabase] using h)
  subst st
  simp only [database.KeystoreDB.get_storage_stat, hw, bind_ok]
  rfl

/-- dropped effect: the watch point is disarmed when it drops at the end of the call; the model
does not represent the disarm (idealisation I1).
exact: for the twelve storage types of a table or an index (1 to 10, 12 and 13), `t` is the
name given by `storageTableName`. The result, and the returned database, are those of
`get_table_size` for the same storage type, the schema `persistent` and the table `t`.
Hypotheses: `watch_millis_with` returns `w`, and so does the drop of `w` when the call returns
(`WatchDropReturns`).
Intent: database.rs:1262-1289, 1301-1306 (one table or index of the schema `persistent` per
storage type) and the caller `pull_storage_stats` (metrics_store.rs:617-629). -/
theorem get_storage_stat_table (self : database.KeystoreDB) (st : Storage.Storage) (t : Str)
    (h : storageTableName st.val = some t) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 st = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w) :
    database.KeystoreDB.get_storage_stat self st =
      database.KeystoreDB.get_table_size self st (toStr "persistent") t := by
  have _ := hwdrop
  unfold database.KeystoreDB.get_storage_stat
  simp only [hw, bind_ok]
  split
  all_goals try
    (first | change none = some t at h; cases h
           | change some _ = some t at h; obtain rfl := Option.some.inj h; rfl)
  rename_i h15 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have neqVal (n : Int) (s : Std.I32) (hn : s.val = n) (hne : st ≠ s) : st.val ≠ n :=
    fun he => hne (IScalar.val_eq_imp st s (he.trans hn.symm))
  have hn1 := neqVal 1 _ (by decide) h1
  have hn2 := neqVal 2 _ (by decide) h2
  have hn3 := neqVal 3 _ (by decide) h3
  have hn4 := neqVal 4 _ (by decide) h4
  have hn5 := neqVal 5 _ (by decide) h5
  have hn6 := neqVal 6 _ (by decide) h6
  have hn7 := neqVal 7 _ (by decide) h7
  have hn8 := neqVal 8 _ (by decide) h8
  have hn9 := neqVal 9 _ (by decide) h9
  have hn10 := neqVal 10 _ (by decide) h10
  have hn12 := neqVal 12 _ (by decide) h12
  have hn13 := neqVal 13 _ (by decide) h13
  unfold storageTableName at h
  split at h <;> simp_all

end Keystore2Verify.DatabaseKeystoreDb

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open database.perboot.PerbootDB renaming auth_tokens_len → authTokensLen
open android_security_metrics.aidl.android.security.metrics

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::get_storage_stat`**

boundary(PerbootDB::auth_tokens_len, core::mem::size_of): pins the count `n` read from the
per-boot token set (one read, idealisation I3) and entry size `sz`.
dropped effect: the watch point is disarmed on drop (idealisation I1).
conditional: covers all storage categories: `Storage::DATABASE` (15, delegating to
`get_total_size`), all twelve table/index categories (`1..10, 12, 13`, delegating to
`get_table_size` on schema `persistent`), `Storage::AUTH_TOKEN` (11, returning `size = n * sz`
and `unused_size = 0` when the product fits in `i32`), and all other storage types (`Err` with
`ErrRoot.other`, database unchanged).
message text not specified (idealisation I6)
Intent: database.rs:1253-1308 and `pull_storage_stats` (metrics_store.rs:616-629). -/
@[step]
theorem get_storage_stat_spec (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (storage_type : Storage.Storage)
    (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 storage_type = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hdb : storage_type.val = storageDatabase →
      ∃ (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
        (first : TableSizeFirst),
        StorageDatabaseSpec ∧ DoTableSizeQueryContract walks code first root ∧
        database.KeystoreDB.do_table_size_query self 15#i32 (toStr
          ("SELECT page_count * page_size, freelist_count * page_size\n" ++
           "             FROM pragma_page_count('persistent'),\n" ++
           "                  pragma_page_size('persistent'),\n" ++
           "                  persistent.pragma_freelist_count();"))
          (Array.to_slice (Std.Array.empty Str)) ⦃ fun _ => True ⦄)
    (htab : ∀ t, storageTableName storage_type.val = some t →
      ∃ (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
        (first : TableSizeFirst),
        DoTableSizeQueryContract walks code first root ∧
        database.KeystoreDB.do_table_size_query self storage_type (toStr
          "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;")
          (Array.to_slice (Array.make 2#usize [toStr "persistent", t])) ⦃ fun _ => True ⦄)
    (hauth : storage_type.val = storageAuthToken → ∃ (pd : database.perboot.PerbootDB)
      (n sz : Std.Usize), arcDeref alloc.alloc.Global self.perboot = ok pd ∧
      authTokensLen pd = ok n ∧ core.mem.size_of database.AuthTokenEntry = ok sz ∧
      ((n.val * sz.val : Nat) : Int) ≤ Std.I32.max)
    (hother : storage_type.val ≠ storageDatabase →
      storageTableName storage_type.val = none →
      storage_type.val ≠ storageAuthToken →
      AllocFmtFormatSpec ∧ AnyhowErrorMsgSpec root) :
    get_storage_stat self storage_type ⦃
        ((res : core.result.Result StorageStats.StorageStats anyhow.Error),
          (db1 : database.KeystoreDB)) =>
      (storage_type.val = storageDatabase →
        ∀ (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
          (first : TableSizeFirst),
          StorageDatabaseSpec → DoTableSizeQueryContract walks code first root →
          DbFrame self db1 ∧
          (∀ a b, (first self (toStr
              ("SELECT page_count * page_size, freelist_count * page_size\n" ++
               "             FROM pragma_page_count('persistent'),\n" ++
               "                  pragma_page_size('persistent'),\n" ++
               "                  persistent.pragma_freelist_count();"))
              (Array.to_slice (Std.Array.empty Str))).outcome = .Ok (a, b) →
            res = .Ok { storage_type := 15#i32, size := a, unused_size := b }) ∧
          (∀ failure, (first self (toStr
              ("SELECT page_count * page_size, freelist_count * page_size\n" ++
               "             FROM pragma_page_count('persistent'),\n" ++
               "                  pragma_page_size('persistent'),\n" ++
               "                  persistent.pragma_freelist_count();"))
              (Array.to_slice (Std.Array.empty Str))).outcome = .Err failure →
            failure.isFinal first walks code →
            ∃ e, res = .Err e ∧ failure.returnedAs first walks code root e)) ∧
      (∀ t, storageTableName storage_type.val = some t →
        ∀ (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
          (first : TableSizeFirst),
          DoTableSizeQueryContract walks code first root →
          DbFrame self db1 ∧
          (∀ a b, (first self (toStr
            "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;")
              (Array.to_slice (Array.make 2#usize [toStr "persistent", t]))).outcome = .Ok (a, b) →
            res = .Ok { storage_type := storage_type, size := a, unused_size := b }) ∧
          (∀ failure, (first self (toStr
            "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;")
              (Array.to_slice (Array.make 2#usize [toStr "persistent", t]))).outcome =
                .Err failure →
            failure.isFinal first walks code →
            ∃ e, res = .Err e ∧ failure.returnedAs first walks code root e)) ∧
      (storage_type.val ≠ storageDatabase → storageTableName storage_type.val = none →
        db1 = self ∧
        match res with
        | .Ok stats => storage_type.val = storageAuthToken ∧ ∃ (pd : database.perboot.PerbootDB)
            (n sz : Std.Usize), arcDeref alloc.alloc.Global self.perboot = ok pd ∧
            authTokensLen pd = ok n ∧ core.mem.size_of database.AuthTokenEntry = ok sz ∧
            stats.storage_type = storage_type ∧ stats.unused_size = 0#i32 ∧
            stats.size.val = ((n.val * sz.val : Nat) : Int)
        | .Err e => storage_type.val ≠ storageAuthToken ∧ root e = ErrRoot.other) ⦄ := by
  by_cases h15 : storage_type.val = storageDatabase
  · rw [get_storage_stat_database self storage_type h15 w hw drops hwdrop]
    obtain ⟨walks0, code0, first0, hsd0, hc0, hret0⟩ := hdb h15
    have hstep := get_total_size_spec self walks0 code0 first0 root hsd0 hc0 hret0
    obtain ⟨⟨res, db1⟩, hres, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hstep
    apply Keystore2Verify.SpecStyle.spec_of_ok hres
    refine ⟨?_, ?_, ?_⟩
    · intro _ walks code first hsd hc
      have hstep' := get_total_size_spec self walks code first root hsd hc hret0
      rw [hres] at hstep'
      exact (WP.spec_ok (res, db1)).mp hstep'
    · intro t ht
      rw [h15] at ht
      change none = some t at ht
      cases ht
    · intro hne _
      exact False.elim (hne h15)
  · cases htn : storageTableName storage_type.val with
    | some t =>
      rw [get_storage_stat_table self storage_type t htn w hw drops hwdrop]
      obtain ⟨walks0, code0, first0, hc0, hret0⟩ := htab t htn
      have hstep := get_table_size_spec self storage_type
        (toStr "persistent") t walks0 code0 first0 root hc0 hret0
      obtain ⟨⟨res, db1⟩, hres, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hstep
      apply Keystore2Verify.SpecStyle.spec_of_ok hres
      refine ⟨?_, ?_, ?_⟩
      · intro hbad
        exact False.elim (h15 hbad)
      · intro t' ht' walks code first hc
        cases ht'
        have hstep' := get_table_size_spec self storage_type
          (toStr "persistent") t walks code first root hc hret0
        rw [hres] at hstep'
        exact (WP.spec_ok (res, db1)).mp hstep'
      · intro _ hnone
        cases hnone
    | none =>
      have hstep := get_storage_stat_spec_other root self storage_type w hw
        drops hwdrop h15 htn hauth (hother h15 htn)
      obtain ⟨⟨res, db1⟩, hres, hpost⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hstep
      apply Keystore2Verify.SpecStyle.spec_of_ok hres
      refine ⟨fun hbad => False.elim (h15 hbad), ?_, fun _ _ => hpost⟩
      intro t ht
      cases ht

end keystore2.database.KeystoreDB
