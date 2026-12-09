import Keystore2Verify.Proofs.DatabaseKeystoreDb.MakePersistentPath
import Keystore2Verify.Proofs.DatabaseKeystoreDb.GetTotalSize
import Keystore2Verify.Proofs.DatabaseKeystoreDb.GetTableSize
import Keystore2Verify.Proofs.DatabaseKeystoreDb.GetStorageStat
import Keystore2Verify.Proofs.DatabaseKeystoreDb.SetDeletedBlob
import Keystore2Verify.Proofs.DatabaseKeystoreDb.StoreNewKey
import Keystore2Verify.Proofs.DatabaseKeystoreDb.StoreNewCertificate
import Keystore2Verify.Proofs.DatabaseKeystoreDb.LoadKeyEntry
import Keystore2Verify.Proofs.DatabaseKeystoreDb.DeleteReceivedGrants
import Keystore2Verify.Proofs.DatabaseKeystoreDb.UnbindKey
import Keystore2Verify.Proofs.DatabaseKeystoreDb.GetKeyKmUuid
import Keystore2Verify.Proofs.DatabaseKeystoreDb.LoadKeyComponents
import Keystore2Verify.Proofs.DatabaseKeystoreDb.InsertAuthToken
import Keystore2Verify.Proofs.DatabaseKeystoreDb.FindAuthTokenEntry
import Keystore2Verify.Proofs.DatabaseKeystoreDb.LoadKeyDescriptor
import Keystore2Verify.Proofs.DatabaseKeystoreDb.Pragma

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

section MakePersistentPath

recall make_persistent_path_ok (db_root : std.path.Path)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec)
    (hpb : LegacyBlob.PathToPathBufSpec pview view) (hjoin : LegacyBlob.PathBufPushStrSpec view)
    (hder : LegacyBlob.PathBufDerefSpec pview view)
    (hlossy : LegacyBlob.PathToStringLossySpec pview)
    (hcow : LegacyBlob.CowStrDerefSpec) (u : String)
    (hu : ExternalsMore.utf8Bytes u = LegacyBlob.pathPush (pview db_root)
    (toStr "persistent.sqlite").val)
    (hlen : 2 * ((ExternalsMore.utf8Bytes u).length + 5) ≤ Std.Isize.max) :
    database.KeystoreDB.make_persistent_path db_root = ok (.Ok ("file:" ++ u))

recall make_persistent_path_not_utf8 (db_root : std.path.Path)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec)
    (hpb : LegacyBlob.PathToPathBufSpec pview view) (hjoin : LegacyBlob.PathBufPushStrSpec view)
    (hder : LegacyBlob.PathBufDerefSpec pview view)
    (hlossy : LegacyBlob.PathToStringLossySpec pview)
    (hcow : LegacyBlob.CowStrDerefSpec)
    (hbad : ¬ LegacyBlob.ValidUtf8
      (LegacyBlob.pathPush (pview db_root) (toStr "persistent.sqlite").val))
    (hcap : 4 * (LegacyBlob.pathPush (pview db_root) (toStr "persistent.sqlite").val).length ≤
      Std.Isize.max) :
    ∃ u, database.KeystoreDB.make_persistent_path db_root = ok (.Ok ("file:" ++ u)) ∧
      ExternalsMore.utf8Bytes u = LegacyBlob.utf8LossyBytes
        (LegacyBlob.pathPush (pview db_root) (toStr "persistent.sqlite").val) ∧
      (ExternalsMore.utf8Bytes u).length ≤
        3 * (LegacyBlob.pathPush (pview db_root) (toStr "persistent.sqlite").val).length

end MakePersistentPath

section GetTotalSize
open android_security_metrics.aidl.android.security.metrics

recall get_total_size_query (self : database.KeystoreDB)
    (hdb : StorageDatabaseSpec) :
    database.KeystoreDB.get_total_size self =
      database.KeystoreDB.do_table_size_query self 15#i32 (toStr
        ("SELECT page_count * page_size, freelist_count * page_size\n" ++
         "             FROM pragma_page_count(\'persistent\'),\n" ++
         "                  pragma_page_size(\'persistent\'),\n" ++
         "                  persistent.pragma_freelist_count();"))
        (Array.to_slice (Std.Array.empty Str))

recall get_total_size_stats (self self1 : database.KeystoreDB)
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
      DbFrame self self1

recall get_total_size_error (self self1 : database.KeystoreDB) (s : Storage.Storage)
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
        (Array.to_slice (Std.Array.empty Str))).outcome = .Err failure) (hfinal : failure.isFinal first walks code)
    (hres : database.KeystoreDB.get_total_size self = ok (r, self1)) :
    (∃ e, r = .Err e ∧ failure.returnedAs first walks code root e) ∧ DbFrame self self1

end GetTotalSize

section GetTableSize
open android_security_metrics.aidl.android.security.metrics

recall get_table_size_query (self : database.KeystoreDB) (storage_type : Storage.Storage)
    (schema table : Str) :
    database.KeystoreDB.get_table_size self storage_type schema table =
      database.KeystoreDB.do_table_size_query self storage_type (toStr
        "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;")
        (Array.to_slice (Array.make 2#usize [ schema, table ]))

recall get_table_size_stats (self self1 : database.KeystoreDB) (storage_type : Storage.Storage)
    (schema table : Str)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (first : TableSizeFirst)
    (root : anyhow.Error → ErrRoot)
    (r : core.result.Result StorageStats.StorageStats anyhow.Error) (a b : Std.I32)
    (hc : DoTableSizeQueryContract walks code first root)
    (hfirst : (first self (toStr
        "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;")
        (Array.to_slice (Array.make 2#usize [ schema, table ]))).outcome = .Ok (a, b))
    (hres : database.KeystoreDB.get_table_size self storage_type schema table = ok (r, self1)) :
    r = .Ok { storage_type := storage_type, size := a, unused_size := b } ∧
      DbFrame self self1

recall get_table_size_error (self self1 : database.KeystoreDB) (storage_type : Storage.Storage)
    (schema table : Str)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (first : TableSizeFirst)
    (root : anyhow.Error → ErrRoot)
    (r : core.result.Result StorageStats.StorageStats anyhow.Error) (failure : TableSizeFailure)
    (hc : DoTableSizeQueryContract walks code first root)
    (hfirst : (first self (toStr
        "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;")
        (Array.to_slice (Array.make 2#usize [ schema, table ]))).outcome = .Err failure)
    (hfinal : failure.isFinal first walks code)
    (hres : database.KeystoreDB.get_table_size self storage_type schema table = ok (r, self1)) :
    (∃ e, r = .Err e ∧ failure.returnedAs first walks code root e) ∧ DbFrame self self1

end GetTableSize

section GetStorageStat
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open database.perboot.PerbootDB renaming auth_tokens_len → authTokensLen
open android_security_metrics.aidl.android.security.metrics

recall get_storage_stat_database (self : database.KeystoreDB) (st : Storage.Storage)
    (h : st.val = storageDatabase) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 st = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w) :
    database.KeystoreDB.get_storage_stat self st = database.KeystoreDB.get_total_size self

recall get_storage_stat_table (self : database.KeystoreDB) (st : Storage.Storage) (t : Str)
    (h : storageTableName st.val = some t) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 st = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w) :
    database.KeystoreDB.get_storage_stat self st =
      database.KeystoreDB.get_table_size self st (toStr "persistent") t

recall get_storage_stat_auth_token (self : database.KeystoreDB) (st : Storage.Storage)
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
      stats.size.val = ((n.val * sz.val : Nat) : Int)

recall get_storage_stat_auth_token_large (self : database.KeystoreDB) (st : Storage.Storage)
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
      (Std.I32.max / (sz.val : Int)) * (sz.val : Int) ≤ stats.size.val

recall get_storage_stat_auth_token_overflow (self : database.KeystoreDB) (st : Storage.Storage)
    (pd : database.perboot.PerbootDB) (n sz : Std.Usize)
    (h : st.val = storageAuthToken) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 st = ok w)
    (hderef : arcDeref alloc.alloc.Global self.perboot =
      ok pd)
    (hlen : authTokensLen pd = ok n)
    (hsz : core.mem.size_of database.AuthTokenEntry = ok sz)
    (hover : Std.Usize.max < n.val * sz.val) :
    database.KeystoreDB.get_storage_stat self st = fail Error.integerOverflow

recall get_storage_stat_auth_token_len_failure (self : database.KeystoreDB)
    (st : Storage.Storage) (pd : database.perboot.PerbootDB) (err : Error)
    (h : st.val = storageAuthToken) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 st = ok w)
    (hderef : arcDeref alloc.alloc.Global self.perboot = ok pd)
    (hlen : authTokensLen pd = fail err) :
    database.KeystoreDB.get_storage_stat self st = fail err

recall get_storage_stat_unsupported (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (st : Storage.Storage) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 st = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hdb : st.val ≠ storageDatabase) (hauth : st.val ≠ storageAuthToken)
    (htab : storageTableName st.val = none)
    (hfmt : AllocFmtFormatSpec) (hmsg : AnyhowErrorMsgSpec root) :
    ∃ e, database.KeystoreDB.get_storage_stat self st = ok (.Err e, self) ∧
      root e = ErrRoot.other

end GetStorageStat

section SetDeletedBlob
open database.KeystoreDB.set_deleted_blob.closure.Insts renaming
  CoreOpsFunctionFnTupleShared2TransactionResultPairBoolTupleError → deletedBlobFn

recall set_deleted_blob_closure_ok (tx : rusqlite.transaction.Transaction)
    (blob : Slice Std.U8) (blob_metadata : database.BlobMetaData)
    (hset : database.KeystoreDB.set_blob_internal tx database.KeystoreDB.UNASSIGNED_KEY_ID
      database.SubComponentType.KEY_BLOB (some blob) (some blob_metadata) = ok (.Ok ())) :
    deletedBlobFn.call (blob, blob_metadata) tx = ok (.Ok (true, ()))

recall set_deleted_blob_closure_error (tx : rusqlite.transaction.Transaction)
    (blob : Slice Std.U8) (blob_metadata : database.BlobMetaData) (e : anyhow.Error)
    (hset : database.KeystoreDB.set_blob_internal tx database.KeystoreDB.UNASSIGNED_KEY_ID
      database.SubComponentType.KEY_BLOB (some blob) (some blob_metadata) = ok (.Err e)) :
    deletedBlobFn.call (blob, blob_metadata) tx = ok (.Err e)

recall set_deleted_blob_transaction (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (blob : Slice Std.U8) (blob_metadata : database.BlobMetaData)
    (w : Option watchdog_rs.WatchPoint)
    (r0 : core.result.Result Unit anyhow.Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::set_deleted_blob") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (hfirst : TxFirstAttempt walks code begin commit drops deletedBlobFn
      (blob, blob_metadata) self
      (database.TransactionBehavior.Immediate (toStr "TX_set_deleted_blob")) r0)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxLaw walks root Unit)
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction deletedBlobFn self
        (.Immediate (toStr "TX_set_deleted_blob")) (blob, blob_metadata) =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result Unit anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.set_deleted_blob self blob blob_metadata = ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1

end SetDeletedBlob

section StoreNewKey
open Keystore2Verify.Permission (KeyDesc)
open database.KeystoreDB.store_new_key.closure.Insts renaming
  CoreOpsFunctionFnTupleShared10TransactionResultPairBoolKeyIdGuardError → newKeyFn
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
  renaming INVALID_ARGUMENT → invalidArgument

recall store_new_key_no_alias (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blob_info : database.BlobInfo) (cert_info : database.CertificateInfo)
    (metadata : database.KeyMetaData) (km_uuid : database.Uuid)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (halias : key.alias = none)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : KsErrCtxLaw root database.KeyIdGuard) :
    ∃ e, database.KeystoreDB.store_new_key self key key_type params blob_info cert_info metadata
        km_uuid = ok (.Err e, self) ∧ root e = ErrRoot.ks (error.Error.Rc invalidArgument)

recall store_new_key_bad_domain (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blob_info : database.BlobInfo) (cert_info : database.CertificateInfo)
    (metadata : database.KeyMetaData) (km_uuid : database.Uuid) (a : String)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (halias : key.alias = some a) (h0 : key.domain ≠ 0#i32) (h2 : key.domain ≠ 2#i32)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : KsErrCtxLaw root database.KeyIdGuard) :
    ∃ e, database.KeystoreDB.store_new_key self key key_type params blob_info cert_info metadata
        km_uuid = ok (.Err e, self) ∧ root e = ErrRoot.ks (error.Error.Rc invalidArgument)

recall store_new_key_has_blob (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blob_info : database.BlobInfo) (cert_info : database.CertificateInfo)
    (metadata : database.KeyMetaData) (km_uuid : database.Uuid) (a : String)
    (b : alloc.vec.Vec Std.U8) (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (halias : key.alias = some a) (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hblob : key.blob = some b)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : KsErrCtxLaw root database.KeyIdGuard) :
    ∃ e, database.KeystoreDB.store_new_key self key key_type params blob_info cert_info metadata
        km_uuid = ok (.Err e, self) ∧ root e = ErrRoot.ks (error.Error.Rc invalidArgument)

recall store_new_key_closure_ok
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (g : database.KeyIdGuard) (sa : Str) (b : Bool)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (hsup : ∀ sb smd, bi.superseded_blob = some (sb, smd) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB (some sb)
        (some smd) = ok (.Ok ()))
    (hkey : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
      (some bi.blob) (some bi.metadata) = ok (.Ok ()))
    (hcert : ∀ c, ci.cert = some c →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT
        (some (alloc.vec.Vec.deref c)) none = ok (.Ok ()))
    (hchain : ∀ c, ci.cert_chain = some c →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
        (some (alloc.vec.Vec.deref c)) none = ok (.Ok ()))
    (hparams : database.KeystoreDB.insert_keyparameter_internal tx g params = ok (.Ok ()))
    (hmeta : database.KeyMetaData.store_in_db md g tx = ok (.Ok ()))
    (hsd : ExternalsMore.StringDerefSpec) (hsa : sa.val = ExternalsMore.utf8Bytes a)
    (updated : rusqlite.transaction.Transaction → database.KeyIdGuard → Str → Std.I32 →
      Std.I64 → database.KeyType → Nat) (hflag : RebindAliasFlagContract updated)
    (hrebind : database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Ok b))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec Unit)
    (h3 : ExternalsMore.AnyStrCtxPreservesOkSpec Bool) :
    newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx =
      ok (.Ok (b || bi.superseded_blob.isSome, g)) ∧
      b = decide (0 < updated tx g sa d ns kt)

recall store_new_key_closure_create_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Err e))
    (h1 : ExternalsMore.AnyWalkedStrCtxLaw walks root database.KeyIdGuard)
    (hwe : walks e) :
    ∃ e', newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx = ok (.Err e') ∧
      root e' = root e

recall store_new_key_closure_create_fails
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (err : Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = fail err) :
    newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx = fail err

recall store_new_key_closure_superseded_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (g : database.KeyIdGuard)
    (sb : Slice Std.U8) (smd : database.BlobMetaData) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hsb : bi.superseded_blob = some (sb, smd))
    (hset : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB (some sb)
      (some smd) = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root Unit)
    (hwe : walks e) :
    ∃ e', newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx = ok (.Err e') ∧
      root e' = root e

recall store_new_key_closure_key_blob_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (g : database.KeyIdGuard) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hsup : ∀ sb smd, bi.superseded_blob = some (sb, smd) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB (some sb)
        (some smd) = ok (.Ok ()))
    (hkey : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
      (some bi.blob) (some bi.metadata) = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root Unit)
    (hwe : walks e) :
    ∃ e', newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx = ok (.Err e') ∧
      root e' = root e

recall store_new_key_closure_cert_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (g : database.KeyIdGuard)
    (c : alloc.vec.Vec Std.U8) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hsup : ∀ sb smd, bi.superseded_blob = some (sb, smd) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB (some sb)
        (some smd) = ok (.Ok ()))
    (hkey : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
      (some bi.blob) (some bi.metadata) = ok (.Ok ()))
    (hc : ci.cert = some c)
    (hcert : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT
      (some (alloc.vec.Vec.deref c)) none = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root Unit)
    (hwe : walks e) :
    ∃ e', newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx = ok (.Err e') ∧
      root e' = root e

recall store_new_key_closure_chain_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (g : database.KeyIdGuard)
    (c : alloc.vec.Vec Std.U8) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hsup : ∀ sb smd, bi.superseded_blob = some (sb, smd) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB (some sb)
        (some smd) = ok (.Ok ()))
    (hkey : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
      (some bi.blob) (some bi.metadata) = ok (.Ok ()))
    (hcert : ∀ c, ci.cert = some c →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT
        (some (alloc.vec.Vec.deref c)) none = ok (.Ok ()))
    (hc : ci.cert_chain = some c)
    (hchain : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some (alloc.vec.Vec.deref c)) none = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root Unit)
    (hwe : walks e) :
    ∃ e', newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx = ok (.Err e') ∧
      root e' = root e

recall store_new_key_closure_params_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (g : database.KeyIdGuard) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hsup : ∀ sb smd, bi.superseded_blob = some (sb, smd) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB (some sb)
        (some smd) = ok (.Ok ()))
    (hkey : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
      (some bi.blob) (some bi.metadata) = ok (.Ok ()))
    (hcert : ∀ c, ci.cert = some c →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT
        (some (alloc.vec.Vec.deref c)) none = ok (.Ok ()))
    (hchain : ∀ c, ci.cert_chain = some c →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
        (some (alloc.vec.Vec.deref c)) none = ok (.Ok ()))
    (hparams : database.KeystoreDB.insert_keyparameter_internal tx g params = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root Unit)
    (hwe : walks e) :
    ∃ e', newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx = ok (.Err e') ∧
      root e' = root e

recall store_new_key_closure_metadata_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (g : database.KeyIdGuard) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hsup : ∀ sb smd, bi.superseded_blob = some (sb, smd) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB (some sb)
        (some smd) = ok (.Ok ()))
    (hkey : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
      (some bi.blob) (some bi.metadata) = ok (.Ok ()))
    (hcert : ∀ c, ci.cert = some c →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT
        (some (alloc.vec.Vec.deref c)) none = ok (.Ok ()))
    (hchain : ∀ c, ci.cert_chain = some c →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
        (some (alloc.vec.Vec.deref c)) none = ok (.Ok ()))
    (hparams : database.KeystoreDB.insert_keyparameter_internal tx g params = ok (.Ok ()))
    (hmeta : database.KeyMetaData.store_in_db md g tx = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root Unit)
    (hwe : walks e) :
    ∃ e', newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx = ok (.Err e') ∧
      root e' = root e

recall store_new_key_closure_rebind_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (g : database.KeyIdGuard) (sa : Str)
    (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hsup : ∀ sb smd, bi.superseded_blob = some (sb, smd) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB (some sb)
        (some smd) = ok (.Ok ()))
    (hkey : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
      (some bi.blob) (some bi.metadata) = ok (.Ok ()))
    (hcert : ∀ c, ci.cert = some c →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT
        (some (alloc.vec.Vec.deref c)) none = ok (.Ok ()))
    (hchain : ∀ c, ci.cert_chain = some c →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
        (some (alloc.vec.Vec.deref c)) none = ok (.Ok ()))
    (hparams : database.KeystoreDB.insert_keyparameter_internal tx g params = ok (.Ok ()))
    (hmeta : database.KeyMetaData.store_in_db md g tx = ok (.Ok ()))
    (hsd : ExternalsMore.StringDerefSpec) (hsa : sa.val = ExternalsMore.utf8Bytes a)
    (hrebind : database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec Unit)
    (h3 : ExternalsMore.AnyWalkedStrCtxLaw walks root Bool)
    (hwe : walks e) :
    ∃ e', newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx = ok (.Err e') ∧
      root e' = root e

recall store_new_key_transaction (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blob_info : database.BlobInfo) (cert_info : database.CertificateInfo)
    (metadata : database.KeyMetaData) (km_uuid : database.Uuid) (a : String)
    (w : Option watchdog_rs.WatchPoint)
    (r0 : core.result.Result database.KeyIdGuard anyhow.Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (halias : key.alias = some a) (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hblob : key.blob = none)
    (hfirst : TxFirstAttempt walks code begin commit drops newKeyFn
      (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a)
      self (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")) r0)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxLaw walks root database.KeyIdGuard)
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction newKeyFn self
        (.Immediate (toStr "TX_store_new_key"))
        (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a) =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result database.KeyIdGuard anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.store_new_key self key key_type params blob_info cert_info metadata
      km_uuid = ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1

recall store_new_key_transaction_fails (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blob_info : database.BlobInfo) (cert_info : database.CertificateInfo)
    (metadata : database.KeyMetaData) (km_uuid : database.Uuid) (a : String)
    (w : Option watchdog_rs.WatchPoint) (tx : rusqlite.transaction.Transaction) (err : Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (halias : key.alias = some a) (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hblob : key.blob = none)
    (hbegin : begin self (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")) =
      .Ok tx)
    (htw : TxWatchReturns drops
      (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")))
    (hdtx : dropsTx tx)
    (hfail : newKeyFn.call
      (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a) tx =
        fail err) :
    database.KeystoreDB.store_new_key self key key_type params blob_info cert_info metadata
      km_uuid = fail err

end StoreNewKey

section StoreNewCertificate
open Keystore2Verify.Permission (KeyDesc)
open database.KeystoreDB.store_new_certificate.closure.Insts renaming
  CoreOpsFunctionFnTupleShared6TransactionResultPairBoolKeyIdGuardError → newCertFn
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
  renaming INVALID_ARGUMENT → invalidArgument

recall store_new_certificate_no_alias (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (cert : Slice Std.U8) (km_uuid : database.Uuid)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (halias : key.alias = none)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : KsErrCtxLaw root database.KeyIdGuard) :
    ∃ e, database.KeystoreDB.store_new_certificate self key key_type cert km_uuid =
        ok (.Err e, self) ∧ root e = ErrRoot.ks (error.Error.Rc invalidArgument)

recall store_new_certificate_bad_domain (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (cert : Slice Std.U8) (km_uuid : database.Uuid) (a : String)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (halias : key.alias = some a) (h0 : key.domain ≠ 0#i32) (h2 : key.domain ≠ 2#i32)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : KsErrCtxLaw root database.KeyIdGuard) :
    ∃ e, database.KeystoreDB.store_new_certificate self key key_type cert km_uuid =
        ok (.Err e, self) ∧ root e = ErrRoot.ks (error.Error.Rc invalidArgument)

recall store_new_certificate_has_blob (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (cert : Slice Std.U8) (km_uuid : database.Uuid) (a : String)
    (b : alloc.vec.Vec Std.U8) (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (halias : key.alias = some a) (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hblob : key.blob = some b)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : KsErrCtxLaw root database.KeyIdGuard) :
    ∃ e, database.KeystoreDB.store_new_certificate self key key_type cert km_uuid =
        ok (.Err e, self) ∧ root e = ErrRoot.ks (error.Error.Rc invalidArgument)

recall store_new_certificate_closure_ok (root : anyhow.Error → ErrRoot)
    (rootDt : database.DateTimeError → ErrRoot)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8) (a : String)
    (g : database.KeyIdGuard) (m0 m1 : database.KeyMetaData) (t : database.DateTime)
    (sa : Str) (b : Bool)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (hset : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some cert) none = ok (.Ok ()))
    (hnew : database.KeyMetaData.new = ok m0) (hnow : database.DateTime.now = ok (.Ok t))
    (hadd : database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) = ok m1)
    (hmeta : database.KeyMetaData.store_in_db m1 g tx = ok (.Ok ()))
    (hsd : ExternalsMore.StringDerefSpec) (hsa : sa.val = ExternalsMore.utf8Bytes a)
    (updated : rusqlite.transaction.Transaction → database.KeyIdGuard → Str → Std.I32 →
      Std.I64 → database.KeyType → Nat) (hflag : RebindAliasFlagContract updated)
    (hrebind : database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Ok b))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec Unit)
    (h3 : ExternalsMore.AnyStrCtxPreservesOkSpec Bool)
    (hdt : DateTimeStrCtxLaw rootDt root) :
    newCertFn.call (d, ns, kt, u, cert, a) tx = ok (.Ok (b, g)) ∧
      b = decide (0 < updated tx g sa d ns kt)

recall store_new_certificate_closure_create_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8) (a : String)
    (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Err e))
    (h1 : ExternalsMore.AnyWalkedStrCtxLaw walks root database.KeyIdGuard)
    (hwe : walks e) :
    ∃ e', newCertFn.call (d, ns, kt, u, cert, a) tx = ok (.Err e') ∧ root e' = root e

recall store_new_certificate_closure_set_blob_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8) (a : String)
    (g : database.KeyIdGuard) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hset : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some cert) none = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root Unit)
    (hwe : walks e) :
    ∃ e', newCertFn.call (d, ns, kt, u, cert, a) tx = ok (.Err e') ∧ root e' = root e

recall store_new_certificate_closure_metadata_new_fails
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8) (a : String)
    (g : database.KeyIdGuard) (err : Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (hset : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some cert) none = ok (.Ok ()))
    (hnew : database.KeyMetaData.new = fail err)
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec Unit) :
    newCertFn.call (d, ns, kt, u, cert, a) tx = fail err

recall store_new_certificate_closure_now_error (root : anyhow.Error → ErrRoot)
    (rootDt : database.DateTimeError → ErrRoot)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8) (a : String)
    (g : database.KeyIdGuard) (m0 : database.KeyMetaData)
    (x : database.DateTimeError)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hset : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some cert) none = ok (.Ok ()))
    (hnew : database.KeyMetaData.new = ok m0) (hnow : database.DateTime.now = ok (.Err x))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec Unit)
    (hdt : DateTimeStrCtxLaw rootDt root) :
    ∃ e', newCertFn.call (d, ns, kt, u, cert, a) tx = ok (.Err e') ∧ root e' = rootDt x

recall store_new_certificate_closure_metadata_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (rootDt : database.DateTimeError → ErrRoot)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8) (a : String)
    (g : database.KeyIdGuard) (m0 m1 : database.KeyMetaData)
    (t : database.DateTime) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hset : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some cert) none = ok (.Ok ()))
    (hnew : database.KeyMetaData.new = ok m0) (hnow : database.DateTime.now = ok (.Ok t))
    (hadd : database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) = ok m1)
    (hmeta : database.KeyMetaData.store_in_db m1 g tx = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root Unit)
    (hdt : DateTimeStrCtxLaw rootDt root)
    (hwe : walks e) :
    ∃ e', newCertFn.call (d, ns, kt, u, cert, a) tx = ok (.Err e') ∧ root e' = root e

recall store_new_certificate_closure_rebind_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (rootDt : database.DateTimeError → ErrRoot)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8) (a : String)
    (g : database.KeyIdGuard) (m0 m1 : database.KeyMetaData)
    (t : database.DateTime) (sa : Str) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hset : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some cert) none = ok (.Ok ()))
    (hnew : database.KeyMetaData.new = ok m0) (hnow : database.DateTime.now = ok (.Ok t))
    (hadd : database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) = ok m1)
    (hmeta : database.KeyMetaData.store_in_db m1 g tx = ok (.Ok ()))
    (hsd : ExternalsMore.StringDerefSpec) (hsa : sa.val = ExternalsMore.utf8Bytes a)
    (hrebind : database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec Unit)
    (h3 : ExternalsMore.AnyWalkedStrCtxLaw walks root Bool)
    (hdt : DateTimeStrCtxLaw rootDt root)
    (hwe : walks e) :
    ∃ e', newCertFn.call (d, ns, kt, u, cert, a) tx = ok (.Err e') ∧ root e' = root e

recall store_new_certificate_transaction (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (cert : Slice Std.U8) (km_uuid : database.Uuid) (a : String)
    (w : Option watchdog_rs.WatchPoint)
    (r0 : core.result.Result database.KeyIdGuard anyhow.Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (halias : key.alias = some a) (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hblob : key.blob = none)
    (hfirst : TxFirstAttempt walks code begin commit drops newCertFn
      (key.domain, key.nspace, key_type, km_uuid, cert, a)
      self (database.TransactionBehavior.Immediate (toStr "TX_store_new_certificate")) r0)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxLaw walks root database.KeyIdGuard)
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction newCertFn self
        (.Immediate (toStr "TX_store_new_certificate")) (key.domain, key.nspace, key_type, km_uuid, cert, a) =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result database.KeyIdGuard anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.store_new_certificate self key key_type cert km_uuid =
      ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1

recall store_new_certificate_transaction_fails (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (cert : Slice Std.U8) (km_uuid : database.Uuid) (a : String)
    (w : Option watchdog_rs.WatchPoint) (tx : rusqlite.transaction.Transaction) (err : Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (halias : key.alias = some a) (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hblob : key.blob = none)
    (hbegin : begin self
      (database.TransactionBehavior.Immediate (toStr "TX_store_new_certificate")) = .Ok tx)
    (htw : TxWatchReturns drops
      (database.TransactionBehavior.Immediate (toStr "TX_store_new_certificate")))
    (hdtx : dropsTx tx)
    (hfail : newCertFn.call (key.domain, key.nspace, key_type, km_uuid, cert, a) tx = fail err) :
    database.KeystoreDB.store_new_certificate self key key_type cert km_uuid = fail err

end StoreNewCertificate

section LoadKeyEntry
open core.ops.function renaming Fn → FnTrait
open std.thread.functions renaming sleep → threadSleep
open Keystore2Verify.Permission (KeyDesc)

recall load_key_entry_success (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : LoadEntryAccess)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (w : Option watchdog_rs.WatchPoint)
    (x : database.KeyIdGuard × database.KeyEntry)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_entry") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Ok x, self1)) :
    database.KeystoreDB.load_key_entry inst self key key_type load_bits caller_uid
      check_permission = ok (.Ok x, self1) ∧
    LoadedEntryOf inst access post commitTx self key key_type load_bits caller_uid check_permission
      x ∧ DbFrame self self1 ∧
    AuthorizedComponentRead inst access post self key key_type load_bits caller_uid check_permission x

recall load_key_entry_completed (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : LoadEntryAccess)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (w : Option watchdog_rs.WatchPoint) (acc : database.KeyAccessInfo)
    (tx : rusqlite.transaction.Transaction) (ent : database.KeyEntry)
    (r : core.result.Result (database.KeyIdGuard × database.KeyEntry) anyhow.Error)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_entry") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hacc : access self key key_type caller_uid = .Ok acc)
    (hperm : inst.call check_permission (acc.descriptor, acc.vector) = ok (.Ok ()))
    (hread : LoadEntryReadTx post self key key_type caller_uid acc tx)
    (hcomp : database.KeystoreDB.load_key_components tx load_bits acc.key_id = ok (.Ok ent))
    (hcommit : commitTx tx = .Ok ())
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (r, self1)) :
    database.KeystoreDB.load_key_entry inst self key key_type load_bits caller_uid
      check_permission = ok (.Ok (acc.key_id, ent), self1) ∧ DbFrame self self1

recall load_key_entry_other_error (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : LoadEntryAccess)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (w : Option watchdog_rs.WatchPoint) (e : anyhow.Error)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_entry") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Err e, self1))
    (hlk : IsLockedErrorContract walks code) (hfinal : FinalError walks code e)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxLaw walks root (database.KeyIdGuard × database.KeyEntry)) :
    (∃ e', database.KeystoreDB.load_key_entry inst self key key_type load_bits caller_uid
        check_permission = ok (.Err e', self1) ∧ root e' = root e) ∧
    LoadEntryErrorFrom inst access post commitTx root self key key_type load_bits caller_uid
      check_permission e ∧ DbFrame self self1

recall load_key_entry_locked_retry (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : LoadEntryAccess)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (w : Option watchdog_rs.WatchPoint) (e : anyhow.Error)
    (d : core.time.Duration)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_entry") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Err e, self1))
    (hlk : IsLockedErrorContract walks code) (hw : walks e)
    (hbl : (code e).isBusyOrLocked = true)
    (hd : database.DB_BUSY_RETRY_INTERVAL = ok d)
    (hsleep : threadSleep d = ok ()) :
    database.KeystoreDB.load_key_entry inst self key key_type load_bits caller_uid
      check_permission =
    database.KeystoreDB.load_key_entry_loop inst check_permission self1 key key_type load_bits
      caller_uid ∧ DbFrame self self1

recall load_key_entry_permission_denied (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : LoadEntryAccess)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (w : Option watchdog_rs.WatchPoint) (acc : database.KeyAccessInfo) (e e' : anyhow.Error)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_entry") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Err e', self1))
    (hlk : IsLockedErrorContract walks code) (hfinal : FinalError walks code e')
    (hacc : access self key key_type caller_uid = .Ok acc)
    (hperm : inst.call check_permission (acc.descriptor, acc.vector) = ok (.Err e))
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxLaw walks root (database.KeyIdGuard × database.KeyEntry)) :
    ∃ e'', database.KeystoreDB.load_key_entry inst self key key_type load_bits caller_uid
        check_permission = ok (.Err e'', self1) ∧ root e'' = root e ∧ DbFrame self self1

recall load_key_entry_internal_fails {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (w : Option watchdog_rs.WatchPoint) (err : Error) (hcb : PermCheckCallback inst)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_entry") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = fail err) :
    database.KeystoreDB.load_key_entry inst self key key_type load_bits caller_uid
      check_permission = fail err

recall load_key_entry_loop_success (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : LoadEntryAccess)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (x : database.KeyIdGuard × database.KeyEntry)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Ok x, self1)) :
    database.KeystoreDB.load_key_entry_loop inst check_permission self key key_type load_bits
      caller_uid = ok (.Ok x, self1) ∧
    LoadedEntryOf inst access post commitTx self key key_type load_bits caller_uid check_permission
      x ∧ DbFrame self self1

recall load_key_entry_loop_other_error (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : LoadEntryAccess)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0) (e : anyhow.Error)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Err e, self1))
    (hlk : IsLockedErrorContract walks code) (hfinal : FinalError walks code e)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxLaw walks root (database.KeyIdGuard × database.KeyEntry)) :
    (∃ e', database.KeystoreDB.load_key_entry_loop inst check_permission self key key_type
        load_bits caller_uid = ok (.Err e', self1) ∧ root e' = root e) ∧
    LoadEntryErrorFrom inst access post commitTx root self key key_type load_bits caller_uid
      check_permission e ∧ DbFrame self self1

recall load_key_entry_loop_locked_step (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : LoadEntryAccess)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0) (e : anyhow.Error)
    (d : core.time.Duration)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Err e, self1))
    (hlk : IsLockedErrorContract walks code) (hw : walks e)
    (hbl : (code e).isBusyOrLocked = true)
    (hd : database.DB_BUSY_RETRY_INTERVAL = ok d)
    (hsleep : threadSleep d = ok ()) :
    database.KeystoreDB.load_key_entry_loop inst check_permission self key key_type load_bits
      caller_uid =
    database.KeystoreDB.load_key_entry_loop inst check_permission self1 key key_type load_bits
      caller_uid ∧ DbFrame self self1

recall load_key_entry_loop_internal_fails {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0) (err : Error)
    (hcb : PermCheckCallback inst)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = fail err) :
    database.KeystoreDB.load_key_entry_loop inst check_permission self key key_type load_bits
      caller_uid = fail err

end LoadKeyEntry

section DeleteReceivedGrants
open I32.Insts renaming RusqliteTypesTo_sqlToSql → i32ToSql

recall delete_received_grants_deleted (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (user : utils.AndroidUserId)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection) (n : Std.Usize) (sv : Str)
    (hderef : ExternalsMore.TxDerefSpec conn) (hoff : ExternalsMore.AidUserOffsetSpec)
    (hto : StrToOwnedSpec) (hstr : ExternalsMore.ToStringSpec) (hpush : StringPushStrSpec)
    (hsd : ExternalsMore.StringDerefSpec) (hfmt : AllocFmtFormatSpec)
    (hsv : sv.val = ExternalsMore.utf8Bytes deleteGrantsSql)
    (hexec : rusqlite.Connection.execute
      Shared0SliceShared1P.Insts.RusqliteParamsParams (conn tx) sv
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i32ToSql user ])) = ok (.Ok n))
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteCtxLaw walksSql rootSql root Std.Usize) :
    ∃ b, database.KeystoreDB.delete_received_grants tx user = ok (.Ok b) ∧
      (b = true ↔ n.val ≠ 0)

recall delete_received_grants_error (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (user : utils.AndroidUserId)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection) (x : rusqlite.error.Error)
    (sv : Str)
    (hderef : ExternalsMore.TxDerefSpec conn) (hoff : ExternalsMore.AidUserOffsetSpec)
    (hto : StrToOwnedSpec) (hstr : ExternalsMore.ToStringSpec) (hpush : StringPushStrSpec)
    (hsd : ExternalsMore.StringDerefSpec) (hfmt : AllocFmtFormatSpec)
    (hsv : sv.val = ExternalsMore.utf8Bytes deleteGrantsSql)
    (hexec : rusqlite.Connection.execute
      Shared0SliceShared1P.Insts.RusqliteParamsParams (conn tx) sv
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i32ToSql user ])) = ok (.Err x))
    (walksSql : rusqlite.error.Error → Prop) (hwx : walksSql x)
    (hctx : RusqliteCtxLaw walksSql rootSql root Std.Usize) :
    ∃ e, database.KeystoreDB.delete_received_grants tx user = ok (.Err e) ∧
      root e = rootSql x

end DeleteReceivedGrants

section UnbindKey
open core.ops.function renaming Fn → FnTrait
open Keystore2Verify.Permission (KeyDesc)
open database.KeystoreDB.unbind_key.closure.Insts renaming
  CoreOpsFunctionFnTupleShared4TransactionResultPairBoolTupleError → unbindFn

recall unbind_key_closure_ok (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    {T0 : Type}
    (inst : FnTrait T0 (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (tx : rusqlite.transaction.Transaction) (key : KeyDesc) (key_type : database.KeyType)
    (caller_uid : utils.AppUid) (check_permission : T0) (acc : database.KeyAccessInfo)
    (g : Bool)
    (hacc : database.KeystoreDB.load_access_tuple tx key key_type caller_uid = ok (.Ok acc))
    (hperm : inst.call check_permission (acc.descriptor, acc.vector) = ok (.Ok ()))
    (deleted : rusqlite.transaction.Transaction → Std.I64 → Nat)
    (hflag : RemoveKeyRowsFlagContract deleted)
    (hrm : database.KeystoreDB.remove_key_rows tx acc.key_id = ok (.Ok g))
    (h1 : ExternalsMore.AnyWalkedStrCtxLaw walks root database.KeyAccessInfo) (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root Unit)
    (h3 : ExternalsMore.AnyWalkedStrCtxLaw walks root (Bool × Unit)) :
    (unbindFn inst).call (key, key_type, caller_uid, check_permission) tx = ok (.Ok (g, ())) ∧
      g = decide (0 < deleted tx acc.key_id)

recall unbind_key_closure_permission_fail (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    {T0 : Type}
    (inst : FnTrait T0 (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (tx : rusqlite.transaction.Transaction) (key : KeyDesc) (key_type : database.KeyType)
    (caller_uid : utils.AppUid) (check_permission : T0) (acc : database.KeyAccessInfo)
    (x : Error)
    (hacc : database.KeystoreDB.load_access_tuple tx key key_type caller_uid = ok (.Ok acc))
    (h1 : ExternalsMore.AnyWalkedStrCtxLaw walks root database.KeyAccessInfo)
    (hperm : inst.call check_permission (acc.descriptor, acc.vector) = fail x) :
    (unbindFn inst).call (key, key_type, caller_uid, check_permission) tx = fail x

recall unbind_key_closure_denied (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    {T0 : Type}
    (inst : FnTrait T0 (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (tx : rusqlite.transaction.Transaction) (key : KeyDesc) (key_type : database.KeyType)
    (caller_uid : utils.AppUid) (check_permission : T0) (acc : database.KeyAccessInfo)
    (e : anyhow.Error) (hw : walks e)
    (hacc : database.KeystoreDB.load_access_tuple tx key key_type caller_uid = ok (.Ok acc))
    (hperm : inst.call check_permission (acc.descriptor, acc.vector) = ok (.Err e))
    (h1 : ExternalsMore.AnyWalkedStrCtxLaw walks root database.KeyAccessInfo) (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root Unit) :
    ∃ e', (unbindFn inst).call (key, key_type, caller_uid, check_permission) tx = ok (.Err e') ∧
      root e' = root e

recall unbind_key_closure_access_error (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    {T0 : Type}
    (inst : FnTrait T0 (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (tx : rusqlite.transaction.Transaction) (key : KeyDesc) (key_type : database.KeyType)
    (caller_uid : utils.AppUid) (check_permission : T0) (e : anyhow.Error) (hw : walks e)
    (hacc : database.KeystoreDB.load_access_tuple tx key key_type caller_uid = ok (.Err e))
    (h1 : ExternalsMore.AnyWalkedStrCtxLaw walks root database.KeyAccessInfo) :
    ∃ e', (unbindFn inst).call (key, key_type, caller_uid, check_permission) tx = ok (.Err e') ∧
      root e' = root e

recall unbind_key_closure_remove_error (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    {T0 : Type}
    (inst : FnTrait T0 (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (tx : rusqlite.transaction.Transaction) (key : KeyDesc) (key_type : database.KeyType)
    (caller_uid : utils.AppUid) (check_permission : T0) (acc : database.KeyAccessInfo)
    (e : anyhow.Error) (hw : walks e)
    (hacc : database.KeystoreDB.load_access_tuple tx key key_type caller_uid = ok (.Ok acc))
    (hperm : inst.call check_permission (acc.descriptor, acc.vector) = ok (.Ok ()))
    (hrm : database.KeystoreDB.remove_key_rows tx acc.key_id = ok (.Err e))
    (h1 : ExternalsMore.AnyWalkedStrCtxLaw walks root database.KeyAccessInfo) (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root Unit)
    (h3 : ExternalsMore.AnyWalkedStrCtxLaw walks root (Bool × Unit)) :
    ∃ e', (unbindFn inst).call (key, key_type, caller_uid, check_permission) tx = ok (.Err e') ∧
      root e' = root e

recall unbind_key_transaction (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (inst : FnTrait Unit
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (caller_uid : utils.AppUid) (check_permission : Unit)
    (w : Option watchdog_rs.WatchPoint)
    (r0 : core.result.Result Unit anyhow.Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::unbind_key") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (hfirst : TxFirstAttempt walks code begin commit drops (unbindFn inst)
      (key, key_type, caller_uid, check_permission) self
      (database.TransactionBehavior.Immediate (toStr "TX_unbind_key")) r0)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxLaw walks root Unit)
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction (unbindFn inst) self
        (.Immediate (toStr "TX_unbind_key")) (key, key_type, caller_uid, check_permission) =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result Unit anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.unbind_key inst self key key_type caller_uid check_permission =
      ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1

end UnbindKey

section GetKeyKmUuid
open I64.Insts renaming RusqliteTypesTo_sqlToSql → i64ToSql
open database.KeystoreDB.get_key_km_uuid.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultUuidError → kmUuidRow

recall km_uuid_row_uuid (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row) (v : rusqlite.types.value_ref.ValueRef) (bs : List Std.U8)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (hu : Database.UuidFromSqlContract vref fsk)
    (hc : cell row 0#usize = some v) (hv : vref v = .blob bs) (hl : bs.length = 16) :
    ∃ u, kmUuidRow.call_once () row = ok (.Ok u) ∧ u.val = bs

recall km_uuid_row_bad_column (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (hu : Database.UuidFromSqlContract vref fsk)
    (hbad : ∀ v, cell row 0#usize = some v →
      (∀ bs, vref v = .blob bs → bs.length ≠ 16) ∧
      ((¬ ∃ bs, vref v = .blob bs) → ExternalsMore.Utf8Ok (colName row 0#usize))) :
    ∃ x, kmUuidRow.call_once () row = ok (.Err x) ∧ rootSql x = ErrRoot.other

recall get_key_km_uuid_found (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row) (v : rusqlite.types.value_ref.ValueRef) (bs : List Std.U8)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (hu : Database.UuidFromSqlContract vref fsk)
    (hfound : foundS (conn tx) (toStr "SELECT km_uuid FROM persistent.keyentry WHERE id = ?")
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some (.row row))
    (hc : cell row 0#usize = some v) (hv : vref v = .blob bs) (hl : bs.length = 16)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : RusqliteCtxLaw walksSql rootSql root database.Uuid) :
    ∃ u, database.KeystoreDB.get_key_km_uuid tx key_id = ok (.Ok u) ∧ u.val = bs

recall get_key_km_uuid_no_row (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (hfound : foundS (conn tx) (toStr "SELECT km_uuid FROM persistent.keyentry WHERE id = ?")
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some .noRow)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteCtxLaw walksSql rootSql root database.Uuid) (hwn : walksSql noRows) :
    ∃ e, database.KeystoreDB.get_key_km_uuid tx key_id = ok (.Err e) ∧
      root e = ErrRoot.other

recall get_key_km_uuid_error (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (x : rusqlite.error.Error)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (hfound : foundS (conn tx) (toStr "SELECT km_uuid FROM persistent.keyentry WHERE id = ?")
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some (.failed x))
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteCtxLaw walksSql rootSql root database.Uuid) (hwx : walksSql x) :
    ∃ e, database.KeystoreDB.get_key_km_uuid tx key_id = ok (.Err e) ∧
      root e = rootSql x

recall get_key_km_uuid_bad_column (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (hu : Database.UuidFromSqlContract vref fsk)
    (hfound : foundS (conn tx) (toStr "SELECT km_uuid FROM persistent.keyentry WHERE id = ?")
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some (.row row))
    (hbad : ∀ v, cell row 0#usize = some v →
      (∀ bs, vref v = .blob bs → bs.length ≠ 16) ∧
      ((¬ ∃ bs, vref v = .blob bs) → ExternalsMore.Utf8Ok (colName row 0#usize)))
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : RusqliteCtxLaw walksSql rootSql root database.Uuid) :
    ∃ e, database.KeystoreDB.get_key_km_uuid tx key_id = ok (.Err e) ∧
      root e = ErrRoot.other

end GetKeyKmUuid

section LoadKeyComponents

recall load_key_components_ok (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (has : Bool)
    (kbi : Option ((alloc.vec.Vec Std.U8) × database.BlobMetaData))
    (cert chain : Option (alloc.vec.Vec Std.U8))
    (ps : alloc.vec.Vec key_parameter.KeyParameter) (u : database.Uuid)
    (stock : rusqlite.Connection → Prop) (sqlOwn : rusqlite.transaction.Transaction → Prop)
    (rows : rusqlite.transaction.Transaction → Std.I64 → List BlobEntryRow)
    (scanOk decodes : rusqlite.transaction.Transaction → Std.I64 → Prop)
    (typeFails : BlobTypeReads decodes)
    (km pub : Bool)
    (intact : rusqlite.transaction.Transaction → Prop)
    (hlbc : LoadBlobComponentsContract stock sqlOwn rows scanOk decodes typeFails intact root)
    (htx : OnKeystoreConn stock tx) (hown : sqlOwn tx) (hint : intact tx)
    (hdec : decodes tx key_id)
    (hkm : database.KeyEntryLoadBits.load_km load_bits = ok km)
    (hpub : database.KeyEntryLoadBits.load_public load_bits = ok pub)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx =
      ok (.Ok (has, kbi, cert, chain)))
    (hp : database.KeystoreDB.load_key_parameters key_id tx = ok (.Ok ps))
    (hu : database.KeystoreDB.get_key_km_uuid tx key_id = ok (.Ok u))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec BlobComponents)
    (h3 : ExternalsMore.AnyStrCtxPreservesOkSpec (alloc.vec.Vec key_parameter.KeyParameter))
    (h4 : ExternalsMore.AnyStrCtxPreservesOkSpec database.Uuid) :
    database.KeystoreDB.load_key_components tx load_bits key_id =
      ok (.Ok { id := key_id, key_blob_info := kbi, cert := cert, cert_chain := chain,
                km_uuid := u, parameters := ps, metadata := m, pure_cert := (¬ has) }) ∧
    BlobComponentsOf (rows tx key_id) tx km pub (has, kbi, cert, chain)

recall load_key_components_scan_ok (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (r : core.result.Result BlobComponents anyhow.Error)
    (ps : alloc.vec.Vec key_parameter.KeyParameter) (u : database.Uuid)
    (stock : rusqlite.Connection → Prop) (sqlOwn : rusqlite.transaction.Transaction → Prop)
    (rows : rusqlite.transaction.Transaction → Std.I64 → List BlobEntryRow)
    (scanOk decodes : rusqlite.transaction.Transaction → Std.I64 → Prop)
    (typeFails : BlobTypeReads decodes)
    (km pub : Bool)
    (intact : rusqlite.transaction.Transaction → Prop)
    (hlbc : LoadBlobComponentsContract stock sqlOwn rows scanOk decodes typeFails intact root)
    (htx : OnKeystoreConn stock tx) (hown : sqlOwn tx) (hint : intact tx)
    (hkm : database.KeyEntryLoadBits.load_km load_bits = ok km)
    (hpub : database.KeyEntryLoadBits.load_public load_bits = ok pub)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = ok r)
    (hscan : scanOk tx key_id) (hdec : decodes tx key_id) (htf : ¬ typeFails tx key_id)
    (hknown : ∀ row ∈ rows tx key_id, KnownSubcomponent row.2.1)
    (hpresent : LoadedBlobsPresent (rows tx key_id) km pub)
    (hmd : km = true → ∀ id b, NewestOf (rows tx key_id) database.SubComponentType.KEY_BLOB
        (id, database.SubComponentType.KEY_BLOB, some b) →
      ∃ md, database.BlobMetaData.load_from_db id tx = ok (.Ok md))
    (hp : database.KeystoreDB.load_key_parameters key_id tx = ok (.Ok ps))
    (hu : database.KeystoreDB.get_key_km_uuid tx key_id = ok (.Ok u))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec BlobComponents)
    (h3 : ExternalsMore.AnyStrCtxPreservesOkSpec (alloc.vec.Vec key_parameter.KeyParameter))
    (h4 : ExternalsMore.AnyStrCtxPreservesOkSpec database.Uuid) :
    ∃ has kbi cert chain, r = .Ok (has, kbi, cert, chain) ∧
      database.KeystoreDB.load_key_components tx load_bits key_id =
        ok (.Ok { id := key_id, key_blob_info := kbi, cert := cert, cert_chain := chain,
                  km_uuid := u, parameters := ps, metadata := m, pure_cert := (¬ has) }) ∧
      BlobComponentsOf (rows tx key_id) tx km pub (has, kbi, cert, chain)

recall load_key_components_metadata_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (x : anyhow.Error)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Err x))
    (h1 : ExternalsMore.AnyWalkedStrCtxLaw walks root database.KeyMetaData)
    (hwx : walks x) :
    ∃ e, database.KeystoreDB.load_key_components tx load_bits key_id = ok (.Err e) ∧
      root e = root x

recall load_key_components_metadata_fails (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64) (err : Error)
    (hm : database.KeyMetaData.load_from_db key_id tx = fail err) :
    database.KeystoreDB.load_key_components tx load_bits key_id = fail err

recall blob_components_type_decode_error (root : anyhow.Error → ErrRoot)
    (stock : rusqlite.Connection → Prop) (sqlOwn : rusqlite.transaction.Transaction → Prop)
    (rows : rusqlite.transaction.Transaction → Std.I64 → List BlobEntryRow)
    (scanOk decodes : rusqlite.transaction.Transaction → Std.I64 → Prop)
    (typeReads : BlobTypeReads decodes) (intact : rusqlite.transaction.Transaction → Prop)
    (h : LoadBlobComponentsContract stock sqlOwn rows scanOk decodes typeReads intact root)
    (key : Std.I64) (lb : database.KeyEntryLoadBits) (tx : rusqlite.transaction.Transaction)
    (row : rusqlite.row.Row) (sql : rusqlite.error.Error)
    (r : core.result.Result BlobComponents anyhow.Error)
    (hc : OnKeystoreConn stock tx) (ho : sqlOwn tx) (hi : intact tx)
    (hr : typeReads.reached tx key lb = some (row, sql))
    (md : database.KeyMetaData) (hm : database.KeyMetaData.load_from_db key tx = ok (.Ok md))
    (walks : anyhow.Error → Prop) (hmeta : ExternalsMore.AnyWalkedStrCtxLaw walks root database.KeyMetaData)
    (hctx : BlobErrorContextSpec walks root typeReads.cause)
    (hwalk : ∀ x, r = .Err x → walks x)
    (hret : database.KeystoreDB.load_blob_components key lb tx = ok r) :
    ∃ e, database.KeystoreDB.load_key_components tx lb key = ok (.Err e) ∧
      typeReads.cause e = some sql ∧ root e = .other

recall load_key_components_blob_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (x : anyhow.Error)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = ok (.Err x))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root BlobComponents)
    (hwx : walks x) :
    ∃ e, database.KeystoreDB.load_key_components tx load_bits key_id = ok (.Err e) ∧
      root e = root x

recall load_key_components_blob_fails
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (err : Error)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = fail err)
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData) :
    database.KeystoreDB.load_key_components tx load_bits key_id = fail err

recall load_key_components_unknown_subcomponent (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (r : core.result.Result BlobComponents anyhow.Error)
    (stock : rusqlite.Connection → Prop) (sqlOwn : rusqlite.transaction.Transaction → Prop)
    (rows : rusqlite.transaction.Transaction → Std.I64 → List BlobEntryRow)
    (scanOk decodes : rusqlite.transaction.Transaction → Std.I64 → Prop)
    (typeFails : BlobTypeReads decodes)
    (km pub : Bool)
    (intact : rusqlite.transaction.Transaction → Prop)
    (hlbc : LoadBlobComponentsContract stock sqlOwn rows scanOk decodes typeFails intact root)
    (htx : OnKeystoreConn stock tx) (hown : sqlOwn tx) (hint : intact tx)
    (hkm : database.KeyEntryLoadBits.load_km load_bits = ok km)
    (hpub : database.KeyEntryLoadBits.load_public load_bits = ok pub)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = ok r)
    (hunk : ∃ row ∈ rows tx key_id, ¬ KnownSubcomponent row.2.1)
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root BlobComponents)
    (hwalk : ∀ x, r = .Err x → walks x) :
    ∃ e, database.KeystoreDB.load_key_components tx load_bits key_id = ok (.Err e) ∧
      (scanOk tx key_id → decodes tx key_id → LoadedBlobsPresent (rows tx key_id) km pub →
        root e = ErrRoot.ks Keystore2Verify.Permission.sysError)

recall load_key_components_blob_missing (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (r : core.result.Result BlobComponents anyhow.Error)
    (stock : rusqlite.Connection → Prop) (sqlOwn : rusqlite.transaction.Transaction → Prop)
    (rows : rusqlite.transaction.Transaction → Std.I64 → List BlobEntryRow)
    (scanOk decodes : rusqlite.transaction.Transaction → Std.I64 → Prop)
    (typeFails : BlobTypeReads decodes)
    (km pub : Bool)
    (intact : rusqlite.transaction.Transaction → Prop)
    (hlbc : LoadBlobComponentsContract stock sqlOwn rows scanOk decodes typeFails intact root)
    (htx : OnKeystoreConn stock tx) (hown : sqlOwn tx) (hint : intact tx)
    (hdec : decodes tx key_id)
    (hkm : database.KeyEntryLoadBits.load_km load_bits = ok km)
    (hpub : database.KeyEntryLoadBits.load_public load_bits = ok pub)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = ok r)
    (hids : ((rows tx key_id).map Prod.fst).Nodup)
    (hknown : ∀ row ∈ rows tx key_id, KnownSubcomponent row.2.1)
    (hmiss : ¬ LoadedBlobsPresent (rows tx key_id) km pub)
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root BlobComponents)
    (hwalk : ∀ x, r = .Err x → walks x) :
    ∃ e, database.KeystoreDB.load_key_components tx load_bits key_id = ok (.Err e) ∧
      (scanOk tx key_id → root e = ErrRoot.other)

recall load_key_components_blob_metadata_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (r : core.result.Result BlobComponents anyhow.Error)
    (stock : rusqlite.Connection → Prop) (sqlOwn : rusqlite.transaction.Transaction → Prop)
    (rows : rusqlite.transaction.Transaction → Std.I64 → List BlobEntryRow)
    (scanOk decodes : rusqlite.transaction.Transaction → Std.I64 → Prop)
    (typeFails : BlobTypeReads decodes) (pub : Bool)
    (id : Std.I64) (b : alloc.vec.Vec Std.U8) (x : anyhow.Error)
    (intact : rusqlite.transaction.Transaction → Prop)
    (hlbc : LoadBlobComponentsContract stock sqlOwn rows scanOk decodes typeFails intact root)
    (htx : OnKeystoreConn stock tx) (hown : sqlOwn tx) (hint : intact tx)
    (hdec : decodes tx key_id)
    (hkm : database.KeyEntryLoadBits.load_km load_bits = ok true)
    (hpub : database.KeyEntryLoadBits.load_public load_bits = ok pub)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = ok r)
    (hknown : ∀ row ∈ rows tx key_id, KnownSubcomponent row.2.1)
    (hpresent : LoadedBlobsPresent (rows tx key_id) true pub)
    (hnewest : NewestOf (rows tx key_id) database.SubComponentType.KEY_BLOB
      (id, database.SubComponentType.KEY_BLOB, some b))
    (hmd : database.BlobMetaData.load_from_db id tx = ok (.Err x))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root BlobComponents)
    (hwalk : ∀ x, r = .Err x → walks x) :
    ∃ e, database.KeystoreDB.load_key_components tx load_bits key_id = ok (.Err e) ∧
      (scanOk tx key_id → root e = root x)

recall load_key_components_parameters_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (blobs : BlobComponents) (x : anyhow.Error)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = ok (.Ok blobs))
    (hp : database.KeystoreDB.load_key_parameters key_id tx = ok (.Err x))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec BlobComponents)
    (h3 : ExternalsMore.AnyWalkedStrCtxLaw walks root (alloc.vec.Vec key_parameter.KeyParameter))
    (hwx : walks x) :
    ∃ e, database.KeystoreDB.load_key_components tx load_bits key_id = ok (.Err e) ∧
      root e = root x

recall load_key_components_parameters_fails
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (blobs : BlobComponents) (err : Error)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = ok (.Ok blobs))
    (hp : database.KeystoreDB.load_key_parameters key_id tx = fail err)
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec BlobComponents) :
    database.KeystoreDB.load_key_components tx load_bits key_id = fail err

recall load_key_components_uuid_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (blobs : BlobComponents)
    (ps : alloc.vec.Vec key_parameter.KeyParameter) (x : anyhow.Error)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = ok (.Ok blobs))
    (hp : database.KeystoreDB.load_key_parameters key_id tx = ok (.Ok ps))
    (hu : database.KeystoreDB.get_key_km_uuid tx key_id = ok (.Err x))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec BlobComponents)
    (h3 : ExternalsMore.AnyStrCtxPreservesOkSpec (alloc.vec.Vec key_parameter.KeyParameter))
    (h4 : ExternalsMore.AnyWalkedStrCtxLaw walks root database.Uuid)
    (hwx : walks x) :
    ∃ e, database.KeystoreDB.load_key_components tx load_bits key_id = ok (.Err e) ∧
      root e = root x

recall load_key_components_uuid_fails
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (blobs : BlobComponents)
    (ps : alloc.vec.Vec key_parameter.KeyParameter) (err : Error)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = ok (.Ok blobs))
    (hp : database.KeystoreDB.load_key_parameters key_id tx = ok (.Ok ps))
    (hu : database.KeystoreDB.get_key_km_uuid tx key_id = fail err)
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec BlobComponents)
    (h3 : ExternalsMore.AnyStrCtxPreservesOkSpec (alloc.vec.Vec key_parameter.KeyParameter)) :
    database.KeystoreDB.load_key_components tx load_bits key_id = fail err

end LoadKeyComponents

section InsertAuthToken
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open database.perboot.PerbootDB renaming insert_auth_token_entry → insertAuthTokenEntry
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open HardwareAuthToken.HardwareAuthToken.Insts.CoreCloneClone renaming clone → hatClone

recall insert_auth_token_ok (self : database.KeystoreDB)
    (auth_token : HardwareAuthToken.HardwareAuthToken)
    (pd : database.perboot.PerbootDB) (hat : HardwareAuthToken.HardwareAuthToken)
    (bt : database.BootTime) (ate : database.AuthTokenEntry)
    (hderef : arcDeref alloc.alloc.Global self.perboot =
      ok pd)
    (hclone : hatClone auth_token = ok hat)
    (hnow : database.BootTime.now = ok bt)
    (hnew : database.AuthTokenEntry.new hat bt = ok ate)
    (hins : insertAuthTokenEntry pd ate = ok ()) :
    database.KeystoreDB.insert_auth_token self auth_token = ok self

recall insert_auth_token_failure (self : database.KeystoreDB)
    (auth_token : HardwareAuthToken.HardwareAuthToken)
    (pd : database.perboot.PerbootDB) (hat : HardwareAuthToken.HardwareAuthToken)
    (bt : database.BootTime) (ate : database.AuthTokenEntry) (err : Error)
    (hderef : arcDeref alloc.alloc.Global self.perboot =
      ok pd)
    (hclone : hatClone auth_token = ok hat)
    (hnow : database.BootTime.now = ok bt)
    (hnew : database.AuthTokenEntry.new hat bt = ok ate)
    (hins : insertAuthTokenEntry pd ate = fail err) :
    database.KeystoreDB.insert_auth_token self auth_token = fail err

end InsertAuthToken

section FindAuthTokenEntry
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open core.ops.function renaming Fn → FnTrait

recall find_auth_token_entry_newest {F : Type}
    (inst : FnTrait F database.AuthTokenEntry Bool)
    (self : database.KeystoreDB) (p : F) (pd : database.perboot.PerbootDB)
    (tokens : database.perboot.PerbootDB → List database.AuthTokenEntry)
    (o : Option database.AuthTokenEntry)
    (hp : AuthTokenPredicate inst)
    (hderef : arcDeref alloc.alloc.Global self.perboot = ok pd)
    (hfind : FindAuthTokenEntryContract tokens)
    (hres : database.KeystoreDB.find_auth_token_entry inst self p = ok o) :
    (o = none ↔ ∀ x ∈ tokens pd, inst.call p x = ok false) ∧
    ∀ x, o = some x → x ∈ tokens pd ∧ inst.call p x = ok true ∧
      ∀ y ∈ tokens pd, inst.call p y = ok true → y.time_received.val ≤ x.time_received.val

recall find_auth_token_entry_poisoned {F : Type}
    (inst : FnTrait F database.AuthTokenEntry Bool)
    (self : database.KeystoreDB) (p : F) (pd : database.perboot.PerbootDB)
    (tokens : database.perboot.PerbootDB → List database.AuthTokenEntry)
    (perr : std.sync.poison.PoisonError (std.sync.poison.rwlock.RwLockReadGuard
      (std.collections.hash.set.HashSet database.perboot.AuthTokenEntryWrap
        std.hash.random.RandomState alloc.alloc.Global)))
    (hp : AuthTokenPredicate inst)
    (hderef : arcDeref alloc.alloc.Global self.perboot = ok pd)
    (hfind : FindAuthTokenEntryContract tokens)
    (hr : std.sync.poison.rwlock.RwLock.read pd.auth_tokens = ok (.Err perr)) :
    database.KeystoreDB.find_auth_token_entry inst self p = fail Error.panic

end FindAuthTokenEntry

section LoadKeyDescriptor
open Keystore2Verify.Permission (KeyDesc)
open I64.Insts renaming RusqliteTypesTo_sqlToSql → i64ToSql
open database.KeystoreDB.load_key_descriptor.closure.Insts renaming
  CoreOpsFunctionFnTupleShared1TransactionResultPairBoolOptionKeyDescriptorError → descriptorFn
open database.KeystoreDB.load_key_descriptor.closure.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultKeyDescriptorError → descriptorRow

recall descriptor_row_read (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row) (v0 v1 v2 : rusqlite.types.value_ref.ValueRef)
    (i n : Std.I64) (a : Option String)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (h32 : ExternalsMore.I32FromSqlSpec vref fsk) (h64 : ExternalsMore.I64FromSqlSpec vref fsk)
    (hos : ExternalsMore.OptionStringFromSqlSpec vref fsk)
    (hc0 : cell row 0#usize = some v0) (hv0 : vref v0 = .integer i)
    (hr : Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max)
    (hc1 : cell row 1#usize = some v1) (hv1 : vref v1 = .integer n)
    (hc2 : cell row 2#usize = some v2)
    (hv2 : (vref v2 = .null ∧ a = none) ∨
      ∃ s, vref v2 = .text (ExternalsMore.utf8Bytes s) ∧ a = some s) :
    ∃ k : KeyDesc, descriptorRow.call_once () row = ok (.Ok k) ∧
      k.domain.val = i.val ∧ k.nspace = n ∧ k.alias = a ∧ k.blob = none

recall descriptor_row_domain_error
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row) (noRows : rusqlite.error.Error)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (h32 : ExternalsMore.I32FromSqlSpec vref fsk) (hnr : DescriptorRowGetSpec noRows)
    (hbad : ∀ v, cell row 0#usize = some v →
      (∀ i : Std.I64, vref v = .integer i → i.val < Std.I32.min ∨ Std.I32.max < i.val) ∧
      ((¬ ∃ i, vref v = .integer i) → ExternalsMore.Utf8Ok (colName row 0#usize))) :
    ∃ x, descriptorRow.call_once () row = ok (.Err x) ∧ x ≠ noRows ∧ rootSql x = ErrRoot.other

recall descriptor_row_namespace_error
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row) (noRows : rusqlite.error.Error)
    (v0 : rusqlite.types.value_ref.ValueRef) (i : Std.I64)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (h32 : ExternalsMore.I32FromSqlSpec vref fsk) (h64 : ExternalsMore.I64FromSqlSpec vref fsk)
    (hnr : DescriptorRowGetSpec noRows)
    (hc0 : cell row 0#usize = some v0) (hv0 : vref v0 = .integer i)
    (hr : Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max)
    (hbad : ∀ v, cell row 1#usize = some v →
      (¬ ∃ n, vref v = .integer n) ∧ ExternalsMore.Utf8Ok (colName row 1#usize)) :
    ∃ x, descriptorRow.call_once () row = ok (.Err x) ∧ x ≠ noRows ∧ rootSql x = ErrRoot.other

recall descriptor_row_alias_error
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row) (noRows : rusqlite.error.Error)
    (v0 v1 : rusqlite.types.value_ref.ValueRef) (i n : Std.I64)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (h32 : ExternalsMore.I32FromSqlSpec vref fsk) (h64 : ExternalsMore.I64FromSqlSpec vref fsk)
    (hos : ExternalsMore.OptionStringFromSqlSpec vref fsk) (hnr : DescriptorRowGetSpec noRows)
    (hc0 : cell row 0#usize = some v0) (hv0 : vref v0 = .integer i)
    (hr : Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max)
    (hc1 : cell row 1#usize = some v1) (hv1 : vref v1 = .integer n)
    (hbad : ∀ v, cell row 2#usize = some v → vref v ≠ .null ∧
      (∀ bs, vref v = .text bs → ¬ ExternalsMore.Utf8Ok bs) ∧
      ((¬ ∃ bs, vref v = .text bs) → ExternalsMore.Utf8Ok (colName row 2#usize))) :
    ∃ x, descriptorRow.call_once () row = ok (.Err x) ∧ x ≠ noRows ∧
      ((¬ ∃ v bs, cell row 2#usize = some v ∧ vref v = .text bs) → rootSql x = ErrRoot.other)

recall load_key_descriptor_closure_found (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (row : rusqlite.row.Row) (k : KeyDesc)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (hopt : OptionalSpec noRows)
    (hfound : foundS (conn tx)
      (toStr "SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;")
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some (.row row))
    (hrow : descriptorRow.call_once () row = ok (.Ok k))
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteStrCtxLaw walksSql rootSql root (Option KeyDesc)) :
    descriptorFn.call key_id tx = ok (.Ok (false, some k))

recall load_key_descriptor_closure_no_row (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (hopt : OptionalSpec noRows)
    (hfound : foundS (conn tx)
      (toStr "SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;")
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some .noRow)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteStrCtxLaw walksSql rootSql root (Option KeyDesc)) :
    descriptorFn.call key_id tx = ok (.Ok (false, none))

recall load_key_descriptor_closure_error (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (x : rusqlite.error.Error)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (hopt : OptionalSpec noRows)
    (hfound : foundS (conn tx)
      (toStr "SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;")
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some (.failed x))
    (hx : x ≠ noRows) (walksSql : rusqlite.error.Error → Prop) (hwx : walksSql x)
    (hctx : RusqliteStrCtxLaw walksSql rootSql root (Option KeyDesc)) :
    ∃ e, descriptorFn.call key_id tx = ok (.Err e) ∧ root e = rootSql x

recall load_key_descriptor_closure_row_error (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (row : rusqlite.row.Row) (x : rusqlite.error.Error)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (hopt : OptionalSpec noRows)
    (hfound : foundS (conn tx)
      (toStr "SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;")
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some (.row row))
    (hrow : descriptorRow.call_once () row = ok (.Err x)) (hnr : DescriptorRowGetSpec noRows)
    (walksSql : rusqlite.error.Error → Prop) (hwx : walksSql x)
    (hctx : RusqliteStrCtxLaw walksSql rootSql root (Option KeyDesc)) :
    ∃ e, descriptorFn.call key_id tx = ok (.Err e) ∧ root e = rootSql x

recall load_key_descriptor_closure_null_column (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (hopt : OptionalSpec noRows)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (h32 : ExternalsMore.I32FromSqlSpec vref fsk) (h64 : ExternalsMore.I64FromSqlSpec vref fsk)
    (hnr : DescriptorRowGetSpec noRows)
    (hfound : foundS (conn tx)
      (toStr "SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;")
      (Array.to_slice (Array.make 1#usize [ Dyn.mk _ i64ToSql key_id ])) = some (.row row))
    (hnull : (∃ v0, cell row 0#usize = some v0 ∧ vref v0 = .null ∧
        ExternalsMore.Utf8Ok (colName row 0#usize)) ∨
      (∃ v0 v1, ∃ i : Std.I64, cell row 0#usize = some v0 ∧ vref v0 = .integer i ∧
        Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max ∧ cell row 1#usize = some v1 ∧
        vref v1 = .null ∧ ExternalsMore.Utf8Ok (colName row 1#usize)))
    (hctx : RusqliteStrCtxLaw walksSql rootSql root (Option KeyDesc)) :
    ∃ e, descriptorFn.call key_id tx = ok (.Err e) ∧ root e = ErrRoot.other

recall load_key_descriptor_transaction (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key_id : Std.I64)
    (w : Option watchdog_rs.WatchPoint)
    (r0 : core.result.Result (Option KeyDesc) anyhow.Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_descriptor") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (hfirst : TxFirstAttempt walks code begin commit drops descriptorFn key_id
      self database.TransactionBehavior.Deferred r0)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxLaw walks root (Option KeyDesc))
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction descriptorFn self .Deferred key_id =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result (Option KeyDesc) anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.load_key_descriptor self key_id = ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1

end LoadKeyDescriptor

section Pragma
open rusqlite.types.from_sql renaming FromSql → FromSqlTrait
open database.KeystoreDB.pragma.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultTError → pragmaRow

recall pragma_value (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) {T : Type} (inst : FromSqlTrait T) (names : List String)
    (self : database.KeystoreDB) (nm : Str) (pname : String) (sv : Str)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (row : rusqlite.row.Row) (v : T)
    (hread : PragmaRead inst names) (hpn : pname ∈ names)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec) (hsd : ExternalsMore.StringDerefSpec)
    (hfmt : AllocFmtFormatSpec)
    (hnm : ExternalsMore.utf8Bytes pname = nm.val)
    (hsv : sv.val = ExternalsMore.utf8Bytes (pragmaSql pname))
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock self.conn)
    (hfound : foundU self.conn sv = some (.row row))
    (hrow : (pragmaRow inst).call_once () row = ok (.Ok v))
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteCtxLaw walksSql rootSql root T) :
    database.KeystoreDB.pragma inst self nm = ok (.Ok v, self)

recall pragma_row_error (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) {T : Type} (inst : FromSqlTrait T) (names : List String)
    (self : database.KeystoreDB) (nm : Str) (pname : String) (sv : Str)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (row : rusqlite.row.Row) (x : rusqlite.error.Error)
    (hread : PragmaRead inst names) (hpn : pname ∈ names)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec) (hsd : ExternalsMore.StringDerefSpec)
    (hfmt : AllocFmtFormatSpec)
    (hnm : ExternalsMore.utf8Bytes pname = nm.val)
    (hsv : sv.val = ExternalsMore.utf8Bytes (pragmaSql pname))
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock self.conn)
    (hfound : foundU self.conn sv = some (.row row))
    (hrow : (pragmaRow inst).call_once () row = ok (.Err x))
    (walksSql : rusqlite.error.Error → Prop) (hwx : walksSql x)
    (hctx : RusqliteCtxLaw walksSql rootSql root T) :
    ∃ e, database.KeystoreDB.pragma inst self nm = ok (.Err e, self) ∧ root e = rootSql x

recall pragma_no_row (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) {T : Type} (inst : FromSqlTrait T) (names : List String)
    (self : database.KeystoreDB) (nm : Str) (pname : String) (sv : Str)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (hread : PragmaRead inst names) (hpn : pname ∈ names)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec) (hsd : ExternalsMore.StringDerefSpec)
    (hfmt : AllocFmtFormatSpec)
    (hnm : ExternalsMore.utf8Bytes pname = nm.val)
    (hsv : sv.val = ExternalsMore.utf8Bytes (pragmaSql pname))
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock self.conn)
    (hfound : foundU self.conn sv = some .noRow)
    (walksSql : rusqlite.error.Error → Prop) (hwn : walksSql noRows)
    (hctx : RusqliteCtxLaw walksSql rootSql root T) :
    ∃ e, database.KeystoreDB.pragma inst self nm = ok (.Err e, self) ∧ root e = ErrRoot.other

recall pragma_error (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) {T : Type} (inst : FromSqlTrait T) (names : List String)
    (self : database.KeystoreDB) (nm : Str) (pname : String) (sv : Str)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (x : rusqlite.error.Error)
    (hread : PragmaRead inst names) (hpn : pname ∈ names)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec) (hsd : ExternalsMore.StringDerefSpec)
    (hfmt : AllocFmtFormatSpec)
    (hnm : ExternalsMore.utf8Bytes pname = nm.val)
    (hsv : sv.val = ExternalsMore.utf8Bytes (pragmaSql pname))
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock self.conn)
    (hfound : foundU self.conn sv = some (.failed x))
    (walksSql : rusqlite.error.Error → Prop) (hwx : walksSql x)
    (hctx : RusqliteCtxLaw walksSql rootSql root T) :
    ∃ e, database.KeystoreDB.pragma inst self nm = ok (.Err e, self) ∧ root e = rootSql x

recall pragma_row_reads_column_zero {T : Type _} (inst : FromSqlTrait T)
    (row : rusqlite.row.Row) :
    (pragmaRow inst).call_once () row =
      rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex inst row 0#usize


recall pragma_row_i32
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue) (row : rusqlite.row.Row)
    (v : rusqlite.types.value_ref.ValueRef) (i : Std.I64)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (h32 : ExternalsMore.I32FromSqlSpec vref fsk)
    (hc : cell row 0#usize = some v) (hv : vref v = .integer i)
    (hr : Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max) :
    ∃ x, (pragmaRow I32.Insts.RusqliteTypesFrom_sqlFromSql).call_once () row = ok (.Ok x) ∧
      x.val = i.val

recall pragma_row_i32_bad
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue) (row : rusqlite.row.Row)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (h32 : ExternalsMore.I32FromSqlSpec vref fsk)
    (hbad : ∀ v, cell row 0#usize = some v →
      (∀ i : Std.I64, vref v = .integer i → i.val < Std.I32.min ∨ Std.I32.max < i.val) ∧
      ((¬ ∃ i, vref v = .integer i) → ExternalsMore.Utf8Ok (colName row 0#usize))) :
    ∃ x, (pragmaRow I32.Insts.RusqliteTypesFrom_sqlFromSql).call_once () row = ok (.Err x) ∧
      rootSql x = ErrRoot.other

recall pragma_row_string
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue) (row : rusqlite.row.Row)
    (v : rusqlite.types.value_ref.ValueRef) (s : String)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : RowGetStringSpec cell colName fsk walksSql rootSql) (hstr : StringFromSqlSpec vref fsk)
    (hc : cell row 0#usize = some v) (hv : vref v = .text (ExternalsMore.utf8Bytes s)) :
    (pragmaRow alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql).call_once () row =
      ok (.Ok s)

recall pragma_row_string_bad
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue) (row : rusqlite.row.Row)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : RowGetStringSpec cell colName fsk walksSql rootSql) (hstr : StringFromSqlSpec vref fsk)
    (hbad : ∀ v, cell row 0#usize = some v →
      (∀ bs, vref v = .text bs → ¬ ExternalsMore.Utf8Ok bs) ∧
      ((¬ ∃ bs, vref v = .text bs) → ExternalsMore.Utf8Ok (colName row 0#usize))) :
    ∃ x, (pragmaRow alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql).call_once () row =
        ok (.Err x) ∧
      ((¬ ∃ v bs, cell row 0#usize = some v ∧ vref v = .text bs) → rootSql x = ErrRoot.other)

end Pragma

end Keystore2Verify.DatabaseKeystoreDb
