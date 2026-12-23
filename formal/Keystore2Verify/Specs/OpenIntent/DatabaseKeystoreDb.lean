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

open Keystore2Verify.Permission (KeyDesc)

/-- boundary(KeystoreDB::set_blob_internal): the statement observes the two successive writes of
the key blob in the transaction closure of `store_new_key` (database.rs:1962-1983) as the separate
results `firstWrite` and `secondWrite`, which the translation cannot do when the two calls have the
same arguments: under idealisation I3 they are one Lean term.
dropped effect: the drop of the entry guard `g` when the closure returns its error (a drop that
returns: `dropsGuard g`), and the rollback of the transaction (idealisations I1, I2).
conditional: an accepted descriptor (alias `a`, domain `APP` or `SELINUX`, no blob) whose blob
information has the superseded blob equal to the key blob, with equal metadata
(`blob_info.superseded_blob = some (blob_info.blob, blob_info.metadata)`), the case that
`store_new_key_spec` excludes (`StoreNewKeyDistinctSupersededBlob`). The first attempt of
`with_transaction` starts a transaction `tx` on `self.conn` with its watch point returning, the
key entry is created with guard `g`, the first `set_blob_internal` write returns `Ok ()`, and the
second `set_blob_internal` write returns `Err e` for a final error `e` (`FinalError walks code e`,
so its cause chain can be walked and it is neither SQLite busy nor locked). Every call of
`store_new_key` that returns gives an `Err e'` with the root cause of `e` and a database that keeps
the `gc` and `perboot` of `self` (`DbFrame`). The statement does not say that the call returns: a
run that does not return is not constrained.
open: verification of this intended behaviour is incomplete
Hypotheses: those of `store_new_key_spec` for an accepted descriptor (`watch` returns and so does
its drop, `format` and `from_str_nonconst` do not panic, the contract for `with_transaction`, the
connection of `self`, the first-attempt begin on `self.conn` and its watch point, key-entry
creation and guard drop, the walked `context` assumptions), with the identical superseded blob and
the separate write observations `firstWrite`, `secondWrite` with `FinalError walks code e`.
Domain: accepted descriptors whose superseded blob equals the key blob and its metadata; call sites:
database.rs:667 (`BlobInfo::new_with_superseded`) and database.rs:1962-1983.
Intent: the code database.rs:1962-1983 (each `.context(..)?` returns the error of its write at
once, so that `with_transaction` rolls the transaction back and nothing of the new key stays), and
the doc comment database.rs:1924-1928. -/
def store_new_key_same_superseded_blob_intent : Prop :=
  ∀ (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key : KeyDesc) (key_type : database.KeyType)
    (params : Slice key_parameter.KeyParameter) (blob_info : database.BlobInfo)
    (cert_info : database.CertificateInfo) (metadata : database.KeyMetaData)
    (km_uuid : database.Uuid) (a : String) (w : Option watchdog_rs.WatchPoint)
    (tx : rusqlite.transaction.Transaction) (g : database.KeyIdGuard)
    (firstWrite secondWrite : core.result.Result Unit anyhow.Error) (e : anyhow.Error)
    (dropsGuard : database.KeyIdGuard → Prop)
    (_hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (_hwdrop : WatchDropReturns drops w)
    (_hfmt : AllocFmtFormatSpec) (_hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (_ha : key.alias = some a) (_hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (_hblob : key.blob = none)
    (_hsame : blob_info.superseded_blob = some (blob_info.blob, blob_info.metadata))
    (_hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (_hconn : KeystoreConn stock self.conn)
    (_hbegin : begin self (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")) =
      .Ok tx)
    (_hderef : rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx =
      ok self.conn)
    (_htw : TxWatchReturns drops
      (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")))
    (_hcreate : database.KeystoreDB.create_key_entry_internal tx key.domain key.nspace key_type
      km_uuid = ok (.Ok g))
    (_hdropsGuard : dropsGuard g)
    (_hfirstWrite : firstWrite = .Ok ())
    (_hsecondWrite : secondWrite = .Err e)
    (_hfinal : FinalError walks code e)
    (_hctxGuard : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (_hctxUnit : ExternalsMore.AnyWalkedStrCtxSpec walks root Unit)
    (_hctx : ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard),
    ∀ (res : core.result.Result database.KeyIdGuard anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.store_new_key self key key_type params blob_info cert_info metadata
        km_uuid = ok (res, db1) →
      (∃ e', res = .Err e' ∧ root e' = root e) ∧ DbFrame self db1

end Keystore2Verify.DatabaseKeystoreDb
