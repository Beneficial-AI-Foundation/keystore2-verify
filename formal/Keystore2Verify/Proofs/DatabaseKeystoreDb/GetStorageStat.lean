import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.SpecStyle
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
@[step]
theorem get_storage_stat_spec (root : anyhow.Error → ErrRoot)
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
  simp only [hw, bind_ok]
  split
  all_goals try (exact False.elim (hdb (by decide)))
  all_goals try (change some _ = none at htab; cases htab)
  · have hs : (11#i32 : Storage.Storage).val = storageAuthToken := by decide
    obtain ⟨pd, n, sz, hd, hn, hz, hbound⟩ := hauth hs
    have hm : n.val * sz.val ≤ UScalar.max .Usize := by scalar_tac
    obtain ⟨size, hmul, hsize⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (UScalar.mul_spec (x := n) (y := sz) hm)
    have hcast : (UScalar.hcast .I32 size).val = (size.val : Int) := by
      have hb : (size.val : Int) ≤ IScalar.max .I32 := by
        simpa [hsize] using hbound
      have hh := UScalar.hcast_inBounds_spec .I32 size hb
      simpa only [lift, WP.spec_ok] using hh
    refine Keystore2Verify.SpecStyle.spec_of_ok
      (v := (.Ok { storage_type := 11#i32, size := UScalar.hcast .I32 size, unused_size := 0#i32 }, self))
      ?_ ⟨rfl, hs, pd, n, sz, hd, hn, hz, rfl, rfl, ?_⟩
    · simp [hd, hn, hz, hmul, lift]
      decide
    · rw [hcast, hsize]
  · rename_i hne15 hne1 hne2 hne3 hne4 hne5 hne6 hne7 hne8 hne9 hne10 hne11 hne12 hne13
    have hna : storage_type.val ≠ storageAuthToken := fun h => hne11 (IScalar.val_eq_imp storage_type _ h)
    obtain ⟨hf, hm⟩ := hother hna
    obtain ⟨msg, hmsg⟩ := hf ()
    obtain ⟨e, he, hr⟩ := hm msg
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := (.Err e, self)) ?_ ⟨rfl, hna, hr⟩
    simp [core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, core.hint.must_use]
    erw [bind_ok, bind_ok, hmsg, bind_ok, he, bind_ok]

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
  have he : st = (15#i32 : Storage.Storage) := IScalar.val_eq_imp st _ (by simpa [storageDatabase] using h)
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

/-- boundary(PerbootDB::auth_tokens_len, core::mem::size_of): the statement pins the number `n` of
token entries that the read of the per-boot token set gives (one read, idealisation I3) and the
size `sz` of an entry; the token set is ambient state that the model does not represent.
dropped effect: the watch point is disarmed when it drops at the end of the call; the model
does not represent the disarm (idealisation I1).
conditional: for `Storage::AUTH_TOKEN` (11), if the number of token entries `n` times the size
`sz` of an entry is above `i32::MAX` and fits in a `usize`, every `Ok stats` result, with the
database `db'`, has the database unchanged (`db' = self`), this storage type, `unused_size` zero
and a size of at least `(i32::MAX / sz) * sz`, the largest multiple of `sz` that is at most
`i32::MAX`. The statement does not say that the call returns `Ok`: a result that is an error, or a
run that does not return, is not constrained.
open: verification of this intended behaviour is incomplete
Why this size: the tests ask `size >= unused_size` for every storage type, an unused size of zero
for this table (database.rs:1297), and a size that does not decrease when a token is inserted
(`test_verify_auth_table_size_reporting`, database/tests.rs:2481-2493, through
`assert_storage_increased`, database/tests.rs:2385-2392). While the product fits in an `i32`, the
size is `n * sz` (`get_storage_stat_auth_token`), so the largest size reported there is
`(i32::MAX / sz) * sz`, for the largest `n` whose product fits; a size that does not decrease from
there when more entries make the product pass `i32::MAX` is at least that multiple (and so not
negative).
Hypotheses: those of `get_storage_stat_auth_token`, with the product above `i32::MAX` and at most
`usize::MAX`, and an entry size `sz` with `0 < sz ≤ i32::MAX`.
Domain: entry sizes `sz` with `0 < sz ≤ i32::MAX` (`sz` is `size_of::<AuthTokenEntry>()`, 72 bytes
on a 64-bit build); call sites: database.rs:1296.
Intent: `test_query_all_valid_table_sizes` (database/tests.rs:2363: `stat.size >=
stat.unused_size` for every storage type, `AUTH_TOKEN` included), database.rs:1297 (`unused_size:
0`), and `test_verify_auth_table_size_reporting` with `assert_storage_increased`
(database/tests.rs:2385-2392, 2481-2493: the size of the token set does not decrease when a token is
added). -/
theorem get_storage_stat_auth_token_large (self : database.KeystoreDB) (st : Storage.Storage)
    (pd : database.perboot.PerbootDB) (n sz : Std.Usize)
    (h : st.val = storageAuthToken) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 st = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hderef : arcDeref alloc.alloc.Global self.perboot = ok pd)
    (hlen : authTokensLen pd = ok n)
    (hsz : core.mem.size_of database.AuthTokenEntry = ok sz)
    (hsz0 : 0 < sz.val) (hszmax : (sz.val : Int) ≤ Std.I32.max)
    (hbig : Std.I32.max < ((n.val * sz.val : Nat) : Int))
    (hfit : n.val * sz.val ≤ Std.Usize.max) :
    ∀ (stats : StorageStats.StorageStats) (db' : database.KeystoreDB),
      database.KeystoreDB.get_storage_stat self st = ok (.Ok stats, db') →
      db' = self ∧ stats.storage_type = st ∧ stats.unused_size.val = 0 ∧
      (Std.I32.max / (sz.val : Int)) * (sz.val : Int) ≤ stats.size.val := by
  sorry

end Keystore2Verify.DatabaseKeystoreDb
