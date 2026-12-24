/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

/-!
# Open intent statements for `DatabaseKeystoreDb`

Each `def` here states an intended behaviour as a `Prop`. None has a proof, and no theorem assumes
any of them. The proved statements about the same functions are in `Proofs/`.
-/

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open database.perboot.PerbootDB renaming auth_tokens_len → authTokensLen
open android_security_metrics.aidl.android.security.metrics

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
def get_storage_stat_auth_token_large_intent : Prop :=
  ∀ (self : database.KeystoreDB) (st : Storage.Storage)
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
    (hfit : n.val * sz.val ≤ Std.Usize.max),
    ∀ (stats : StorageStats.StorageStats) (db' : database.KeystoreDB),
      database.KeystoreDB.get_storage_stat self st = ok (.Ok stats, db') →
      db' = self ∧ stats.storage_type = st ∧ stats.unused_size.val = 0 ∧
      (Std.I32.max / (sz.val : Int)) * (sz.val : Int) ≤ stats.size.val

end Keystore2Verify.DatabaseKeystoreDb
