import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open database.perboot.PerbootDB renaming auth_tokens_len → authTokensLen

open android_security_metrics.aidl.android.security.metrics

/-! `get_storage_stat` arms a watch point with `wd::watch_millis_with` (500 ms, with the storage
type as context) and keeps it (`_wp`) until it returns; the translation discards it at once. The
watch helpers are opaque and may panic or return `None` (idealisation I8), and dropping a watch
point disarms it, which locks the state of the watchdog and panics when that lock is poisoned
(keystore2/watchdog/src/lib.rs:42-45, 325-331; idealisation I1). So every statement takes the
outcome `w` of the call as a hypothesis, and a statement about a returning path also takes the
premise that the drop of `w` returns (`WatchDropReturns`). The disarm is not represented. -/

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
  sorry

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
  sorry

/-- boundary(PerbootDB::auth_tokens_len, core::mem::size_of): the statement pins the number `n` of
token entries that the read of the per-boot token set gives (one read, idealisation I3) and the
size `sz` of an entry; the token set is ambient state that the model does not represent.
dropped effect: the watch point is disarmed when it drops at the end of the call; the model
does not represent the disarm (idealisation I1).
conditional: for `Storage::AUTH_TOKEN` (11), if the number of token entries `n` times the size
`sz` of an entry is at most `i32::MAX`, the database is returned unchanged and the result is `Ok`
of statistics with this storage type, `unused_size` zero, and `size` equal to `n * sz`.
Hypotheses: `watch_millis_with` returns `w`, and so does the drop of `w` when the call returns
(`WatchDropReturns`); `deref` of the shared per-boot state returns `pd`; `auth_tokens_len pd`
returns `n` (the read lock is not poisoned); `size_of::<AuthTokenEntry>()` returns `sz`; the
product is at most `i32::MAX`.
Intent: database.rs:1290-1299 (the size of the in-memory token set, no unused size), the caller
`pull_storage_stats` (metrics_store.rs:627) and the test `test_verify_auth_table_size_reporting`
(database/tests.rs:2481-2493: the reported size grows when a token is added). -/
theorem get_storage_stat_auth_token (self : database.KeystoreDB) (st : Storage.Storage)
    (pd : database.perboot.PerbootDB) (n sz : Std.Usize)
    (h : st.val = storageAuthToken) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 st = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hderef : arcDeref alloc.alloc.Global self.perboot =
      ok pd)
    (hlen : authTokensLen pd = ok n)
    (hsz : core.mem.size_of database.AuthTokenEntry = ok sz)
    (hfit : ((n.val * sz.val : Nat) : Int) ≤ Std.I32.max) :
    ∃ stats : StorageStats.StorageStats,
      database.KeystoreDB.get_storage_stat self st = ok (.Ok stats, self) ∧
      stats.storage_type = st ∧ stats.unused_size = 0#i32 ∧
      stats.size.val = ((n.val * sz.val : Nat) : Int) := by
  sorry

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

/-- boundary(PerbootDB::auth_tokens_len, core::mem::size_of): the statement pins the number `n` of
token entries that the read of the per-boot token set gives (one read) and the size `sz` of an
entry; the token set is ambient state that the model does not represent.
conditional: for `Storage::AUTH_TOKEN` (11), if the product of `n` and `sz` does not fit in a
`usize`, the function fails with an integer overflow (a panic in debug builds of the Rust source).
Hypotheses as in `get_storage_stat_auth_token`, except the last, and without the drop of the
watch point (the call does not return).
Intent: database.rs:1296 (`len * size_of`, a `usize` product). -/
theorem get_storage_stat_auth_token_overflow (self : database.KeystoreDB) (st : Storage.Storage)
    (pd : database.perboot.PerbootDB) (n sz : Std.Usize)
    (h : st.val = storageAuthToken) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 st = ok w)
    (hderef : arcDeref alloc.alloc.Global self.perboot =
      ok pd)
    (hlen : authTokensLen pd = ok n)
    (hsz : core.mem.size_of database.AuthTokenEntry = ok sz)
    (hover : Std.Usize.max < n.val * sz.val) :
    database.KeystoreDB.get_storage_stat self st = fail Error.integerOverflow := by
  sorry

/-- boundary(PerbootDB::auth_tokens_len): the statement pins the failure of the read of the
per-boot token set.
conditional: for `Storage::AUTH_TOKEN` (11), if `auth_tokens_len` fails with `err`, the function
fails with the same `err`, and `size_of` and the multiplication are not needed. In the Rust source
this includes the panic on a poisoned read lock; `err` can also come from another failure inside
that helper. Hypotheses: `watch_millis_with` returns `w`; `deref` of the shared per-boot state
returns `pd`.
Intent: database.rs:1296 and `PerbootDB::auth_tokens_len` (database/perboot.rs:100-102, a
read lock). -/
theorem get_storage_stat_auth_token_len_failure (self : database.KeystoreDB)
    (st : Storage.Storage) (pd : database.perboot.PerbootDB) (err : Error)
    (h : st.val = storageAuthToken) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 st = ok w)
    (hderef : arcDeref alloc.alloc.Global self.perboot = ok pd)
    (hlen : authTokensLen pd = fail err) :
    database.KeystoreDB.get_storage_stat self st = fail err := by
  sorry

/-- dropped effect: the watch point is disarmed when it drops at the end of the call; the model
does not represent the disarm (idealisation I1).
conditional: for a storage type that is neither `DATABASE`, nor `AUTH_TOKEN`, nor a table or
an index (0, 14, 16 and every other number), the result is an `Err` whose root cause is a plain
message, and the database is returned unchanged. Hypotheses: `watch_millis_with` returns `w`, and
so does the drop of `w` when the call returns (`WatchDropReturns`); `format` does not panic
(`AllocFmtFormatSpec`), and the assumption about `anyhow::Error::msg`.
message text not specified (idealisation I6)
Intent: database.rs:1307 (any other storage type is an error, "Unsupported storage
type"). -/
theorem get_storage_stat_unsupported (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (st : Storage.Storage) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 st = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hdb : st.val ≠ storageDatabase) (hauth : st.val ≠ storageAuthToken)
    (htab : storageTableName st.val = none)
    (hfmt : AllocFmtFormatSpec) (hmsg : AnyhowErrorMsgSpec root) :
    ∃ e, database.KeystoreDB.get_storage_stat self st = ok (.Err e, self) ∧
      root e = ErrRoot.other := by
  sorry
