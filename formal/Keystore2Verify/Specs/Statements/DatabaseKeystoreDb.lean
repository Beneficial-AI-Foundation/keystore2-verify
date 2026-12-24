/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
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
import Keystore2Verify.Specs.OpenIntent.DatabaseKeystoreDb

/-!
# Exported statements for `DatabaseKeystoreDb`

The statements of `Proofs/DatabaseKeystoreDb/`, restated with `recall`.
-/

section MakePersistentPath

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb

recall make_persistent_path_spec (db_root : std.path.Path)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec)
    (hpb : LegacyBlob.PathToPathBufSpec pview view) (hjoin : LegacyBlob.PathBufPushStrSpec view)
    (hder : LegacyBlob.PathBufDerefSpec pview view)
    (hlossy : LegacyBlob.PathToStringLossySpec pview)
    (hcow : LegacyBlob.CowStrDerefSpec)
    (hlen : ∀ u : String, ExternalsMore.utf8Bytes u = persistentSqlitePathBytes (pview db_root) →
      2 * ((ExternalsMore.utf8Bytes u).length + 5) ≤ Std.Isize.max)
    (hcap : ¬ LegacyBlob.ValidUtf8 (persistentSqlitePathBytes (pview db_root)) →
      4 * (persistentSqlitePathBytes (pview db_root)).length ≤ Std.Isize.max) :
    make_persistent_path db_root ⦃ (result : core.result.Result String anyhow.Error) =>
      match result with
      | .Ok s =>
          (∀ u : String, ExternalsMore.utf8Bytes u = persistentSqlitePathBytes (pview db_root) →
            s = "file:" ++ u) ∧
          (¬ LegacyBlob.ValidUtf8 (persistentSqlitePathBytes (pview db_root)) →
            ∃ u, s = "file:" ++ u ∧
              ExternalsMore.utf8Bytes u =
                LegacyBlob.utf8LossyBytes (persistentSqlitePathBytes (pview db_root)) ∧
              (ExternalsMore.utf8Bytes u).length ≤
                3 * (persistentSqlitePathBytes (pview db_root)).length)
      | .Err _ => False ⦄

/-- info: 'keystore2.database.KeystoreDB.make_persistent_path_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 std.path.Path,
 std.path.PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.push_str,
 std.path.Path.to_path_buf,
 std.path.Path.to_string_lossy,
 std.path.PathBuf.push,
 alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref,
 alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms make_persistent_path_spec

end keystore2.database.KeystoreDB

end MakePersistentPath

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

section GetTotalSize
open android_security_metrics.aidl.android.security.metrics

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

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.get_total_size_stats' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 alloc.sync.Arc,
 database.KeystoreDB.do_table_size_query,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.sync.atomic.Atomic,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 Storage.Storage.DATABASE] -/
#guard_msgs (whitespace := lax) in
#print axioms get_total_size_stats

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
        (Array.to_slice (Std.Array.empty Str))).outcome = .Err failure)
    (hfinal : failure.isFinal first walks code)
    (hres : database.KeystoreDB.get_total_size self = ok (r, self1)) :
    (∃ e, r = .Err e ∧ failure.returnedAs first walks code root e) ∧ DbFrame self self1

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.get_total_size_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 alloc.sync.Arc,
 database.KeystoreDB.do_table_size_query,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.sync.atomic.Atomic,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 Storage.Storage.DATABASE] -/
#guard_msgs (whitespace := lax) in
#print axioms get_total_size_error

end GetTotalSize

end Keystore2Verify.DatabaseKeystoreDb

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open android_security_metrics.aidl.android.security.metrics

recall get_total_size_spec (self : database.KeystoreDB)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (first : TableSizeFirst) (root : anyhow.Error → ErrRoot)
    (hdb : StorageDatabaseSpec)
    (hc : DoTableSizeQueryContract walks code first root)
    (hret : do_table_size_query self 15#i32 (toStr
        ("SELECT page_count * page_size, freelist_count * page_size\n" ++
         "             FROM pragma_page_count(\'persistent\'),\n" ++
         "                  pragma_page_size(\'persistent\'),\n" ++
         "                  persistent.pragma_freelist_count();"))
        (Array.to_slice (Std.Array.empty Str)) ⦃ fun _ => True ⦄) :
    get_total_size self ⦃
        ((res : core.result.Result StorageStats.StorageStats anyhow.Error),
          (self1 : database.KeystoreDB)) =>
      DbFrame self self1 ∧
      (∀ a b, (first self (toStr
          ("SELECT page_count * page_size, freelist_count * page_size\n" ++
           "             FROM pragma_page_count(\'persistent\'),\n" ++
           "                  pragma_page_size(\'persistent\'),\n" ++
           "                  persistent.pragma_freelist_count();"))
          (Array.to_slice (Std.Array.empty Str))).outcome = .Ok (a, b) →
        res = .Ok { storage_type := 15#i32, size := a, unused_size := b }) ∧
      (∀ failure, (first self (toStr
          ("SELECT page_count * page_size, freelist_count * page_size\n" ++
           "             FROM pragma_page_count(\'persistent\'),\n" ++
           "                  pragma_page_size(\'persistent\'),\n" ++
           "                  persistent.pragma_freelist_count();"))
          (Array.to_slice (Std.Array.empty Str))).outcome = .Err failure →
        failure.isFinal first walks code →
        ∃ e, res = .Err e ∧ failure.returnedAs first walks code root e) ⦄

/-- info: 'keystore2.database.KeystoreDB.get_total_size_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 alloc.sync.Arc,
 do_table_size_query,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.sync.atomic.Atomic,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 Storage.Storage.DATABASE] -/
#guard_msgs (whitespace := lax) in
#print axioms get_total_size_spec

end keystore2.database.KeystoreDB

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

section GetTableSize
open android_security_metrics.aidl.android.security.metrics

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

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.get_table_size_stats' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 alloc.sync.Arc,
 database.KeystoreDB.do_table_size_query,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.sync.atomic.Atomic,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock] -/
#guard_msgs (whitespace := lax) in
#print axioms get_table_size_stats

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

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.get_table_size_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 alloc.sync.Arc,
 database.KeystoreDB.do_table_size_query,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.sync.atomic.Atomic,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock] -/
#guard_msgs (whitespace := lax) in
#print axioms get_table_size_error

end GetTableSize

end Keystore2Verify.DatabaseKeystoreDb

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open android_security_metrics.aidl.android.security.metrics

recall get_table_size_spec (self : database.KeystoreDB) (storage_type : Storage.Storage)
    (schema table : Str)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (first : TableSizeFirst) (root : anyhow.Error → ErrRoot)
    (hc : DoTableSizeQueryContract walks code first root)
    (hret : do_table_size_query self storage_type (toStr
        "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;")
        (Array.to_slice (Array.make 2#usize [ schema, table ])) ⦃ fun _ => True ⦄) :
    get_table_size self storage_type schema table ⦃
        ((res : core.result.Result StorageStats.StorageStats anyhow.Error),
          (self1 : database.KeystoreDB)) =>
      DbFrame self self1 ∧
      (∀ a b, (first self (toStr
          "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;")
          (Array.to_slice (Array.make 2#usize [ schema, table ]))).outcome = .Ok (a, b) →
        res = .Ok { storage_type := storage_type, size := a, unused_size := b }) ∧
      (∀ failure, (first self (toStr
          "SELECT pgsize,unused FROM dbstat(?1)\n             WHERE name=?2 AND aggregate=TRUE;")
          (Array.to_slice (Array.make 2#usize [ schema, table ]))).outcome = .Err failure →
        failure.isFinal first walks code →
        ∃ e, res = .Err e ∧ failure.returnedAs first walks code root e) ⦄

/-- info: 'keystore2.database.KeystoreDB.get_table_size_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 alloc.sync.Arc,
 do_table_size_query,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.sync.atomic.Atomic,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock] -/
#guard_msgs (whitespace := lax) in
#print axioms get_table_size_spec

end keystore2.database.KeystoreDB

section GetStorageStat

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open database.perboot.PerbootDB renaming auth_tokens_len → authTokensLen
open android_security_metrics.aidl.android.security.metrics

recall get_storage_stat_spec (root : anyhow.Error → ErrRoot)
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
        | .Err e => storage_type.val ≠ storageAuthToken ∧ root e = ErrRoot.other) ⦄

/-- info: 'keystore2.database.KeystoreDB.get_storage_stat_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.mem.size_of,
 do_table_size_query,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 watchdog_helper.watchdog.watch_millis_with,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 Usize.Insts.RusqliteRowRowIndex.idx,
 anyhow.error.Error.msg,
 core.sync.atomic.Atomic,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.RandomState,
 std.sync.poison.PoisonError,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 std.sync.poison.rwlock.RwLockReadGuard,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 std.collections.hash.set.HashSet.len,
 std.sync.poison.rwlock.RwLock.read,
 std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt,
 Storage.Storage.DATABASE,
 std.sync.poison.rwlock.RwLockReadGuard.Insts.CoreOpsDerefDeref.deref,
 Storage.Storage.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms get_storage_stat_spec

end keystore2.database.KeystoreDB

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open database.perboot.PerbootDB renaming auth_tokens_len → authTokensLen
open android_security_metrics.aidl.android.security.metrics

recall get_storage_stat_database (self : database.KeystoreDB) (st : Storage.Storage)
    (h : st.val = storageDatabase) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 st = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w) :
    database.KeystoreDB.get_storage_stat self st = database.KeystoreDB.get_total_size self

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.get_storage_stat_database' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 rusqlite.Connection,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.mem.size_of,
 database.KeystoreDB.do_table_size_query,
 watchdog_helper.watchdog.watch_millis_with,
 anyhow.error.Error.msg,
 core.sync.atomic.Atomic,
 std.hash.random.RandomState,
 std.sync.poison.PoisonError,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 std.sync.poison.rwlock.RwLockReadGuard,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 std.collections.hash.set.HashSet.len,
 std.sync.poison.rwlock.RwLock.read,
 std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt,
 Storage.Storage.DATABASE,
 std.sync.poison.rwlock.RwLockReadGuard.Insts.CoreOpsDerefDeref.deref,
 Storage.Storage.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms get_storage_stat_database

recall get_storage_stat_table (self : database.KeystoreDB) (st : Storage.Storage) (t : Str)
    (h : storageTableName st.val = some t) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 st = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w) :
    database.KeystoreDB.get_storage_stat self st =
      database.KeystoreDB.get_table_size self st (toStr "persistent") t

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.get_storage_stat_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 rusqlite.Connection,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.mem.size_of,
 database.KeystoreDB.do_table_size_query,
 watchdog_helper.watchdog.watch_millis_with,
 anyhow.error.Error.msg,
 core.sync.atomic.Atomic,
 std.hash.random.RandomState,
 std.sync.poison.PoisonError,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 std.sync.poison.rwlock.RwLockReadGuard,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 std.collections.hash.set.HashSet.len,
 std.sync.poison.rwlock.RwLock.read,
 std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt,
 Storage.Storage.DATABASE,
 std.sync.poison.rwlock.RwLockReadGuard.Insts.CoreOpsDerefDeref.deref,
 Storage.Storage.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms get_storage_stat_table

example : get_storage_stat_auth_token_large_intent =
    (∀ (self : database.KeystoreDB) (st : Storage.Storage)
    (pd : database.perboot.PerbootDB) (n sz : Std.Usize)
    (_h : st.val = storageAuthToken) (w : Option watchdog_rs.WatchPoint)
    (_hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 st = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (_hwdrop : WatchDropReturns drops w)
    (_hderef : arcDeref alloc.alloc.Global self.perboot = ok pd)
    (_hlen : authTokensLen pd = ok n)
    (_hsz : core.mem.size_of database.AuthTokenEntry = ok sz)
    (_hsz0 : 0 < sz.val) (_hszmax : (sz.val : Int) ≤ Std.I32.max)
    (_hbig : Std.I32.max < ((n.val * sz.val : Nat) : Int))
    (_hfit : n.val * sz.val ≤ Std.Usize.max),
    ∀ (stats : StorageStats.StorageStats) (db' : database.KeystoreDB),
      database.KeystoreDB.get_storage_stat self st = ok (.Ok stats, db') →
      db' = self ∧ stats.storage_type = st ∧ stats.unused_size.val = 0 ∧
      (Std.I32.max / (sz.val : Int)) * (sz.val : Int) ≤ stats.size.val) := rfl

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.get_storage_stat_auth_token_large_intent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 rusqlite.Connection,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.mem.size_of,
 database.KeystoreDB.do_table_size_query,
 watchdog_helper.watchdog.watch_millis_with,
 anyhow.error.Error.msg,
 core.sync.atomic.Atomic,
 std.hash.random.RandomState,
 std.sync.poison.PoisonError,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 std.sync.poison.rwlock.RwLockReadGuard,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 std.collections.hash.set.HashSet.len,
 std.sync.poison.rwlock.RwLock.read,
 std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt,
 Storage.Storage.DATABASE,
 std.sync.poison.rwlock.RwLockReadGuard.Insts.CoreOpsDerefDeref.deref,
 Storage.Storage.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms get_storage_stat_auth_token_large_intent

end Keystore2Verify.DatabaseKeystoreDb

end GetStorageStat

section SetDeletedBlob

namespace keystore2.database.KeystoreDB.set_deleted_blob.closure.Insts
namespace CoreOpsFunctionFnTupleShared2TransactionResultPairBoolTupleError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb

recall call_spec (tx : rusqlite.transaction.Transaction)
    (blob : Slice Std.U8) (blob_metadata : database.BlobMetaData)
    (hset : database.KeystoreDB.set_blob_internal tx database.KeystoreDB.UNASSIGNED_KEY_ID
      database.SubComponentType.KEY_BLOB (some blob) (some blob_metadata) ⦃ fun _ => True ⦄) :
    call (blob, blob_metadata) tx ⦃ (result : core.result.Result (Bool × Unit) anyhow.Error) =>
      match result with
      | .Ok r =>
          database.KeystoreDB.set_blob_internal tx database.KeystoreDB.UNASSIGNED_KEY_ID
            database.SubComponentType.KEY_BLOB (some blob) (some blob_metadata) = ok (.Ok ()) ∧
          r = (true, ())
      | .Err e =>
          database.KeystoreDB.set_blob_internal tx database.KeystoreDB.UNASSIGNED_KEY_ID
            database.SubComponentType.KEY_BLOB (some blob) (some blob_metadata) =
            ok (.Err e) ⦄

/-- info: 'keystore2.database.KeystoreDB.set_deleted_blob.closure.Insts.CoreOpsFunctionFnTupleShared2TransactionResultPairBoolTupleError.call_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 set_blob_internal,
 rusqlite.transaction.Transaction,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap] -/
#guard_msgs (whitespace := lax) in
#print axioms call_spec

end CoreOpsFunctionFnTupleShared2TransactionResultPairBoolTupleError
end keystore2.database.KeystoreDB.set_deleted_blob.closure.Insts

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.KeystoreDB.set_deleted_blob.closure.Insts renaming
  CoreOpsFunctionFnTupleShared2TransactionResultPairBoolTupleError → deletedBlobFn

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
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Unit)
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction deletedBlobFn self
        (.Immediate (toStr "TX_set_deleted_blob")) (blob, blob_metadata) =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result Unit anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.set_deleted_blob self blob blob_metadata = ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.set_deleted_blob_transaction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.time.Duration,
 database.KeyMetaData.new,
 database.KeyMetaData.store_in_db,
 database.KeystoreDB.create_key_entry_internal,
 database.KeystoreDB.insert_keyparameter_internal,
 database.KeystoreDB.load_access_tuple,
 database.KeystoreDB.new,
 database.KeystoreDB.rebind_alias,
 database.KeystoreDB.remove_key_rows,
 database.KeystoreDB.set_blob_internal,
 database.KeystoreDB.with_transaction,
 gc.Gc.notify_gc,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 std.path.Path,
 std.time.SystemTime,
 std.time.SystemTimeError,
 watchdog_helper.watchdog.watch,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
 I64.Insts.CoreHashHash.hash,
 I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.as_millis,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.time.SystemTime.UNIX_EPOCH,
 std.time.SystemTime.duration_since,
 std.time.SystemTime.now,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 database.DateTimeError.Insts.CoreFmtDebug.fmt,
 database.DateTimeError.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 core.result.Result.Insts.AnyhowContext.context,
 core.result.ResultTError.Insts.RusqliteOptionalExtension.optional,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref,
 std.collections.hash.map.HashMap.insert,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms set_deleted_blob_transaction

end Keystore2Verify.DatabaseKeystoreDb

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open database.KeystoreDB.set_deleted_blob.closure.Insts renaming
  CoreOpsFunctionFnTupleShared2TransactionResultPairBoolTupleError → deletedBlobFn

recall set_deleted_blob_spec (root : anyhow.Error → ErrRoot)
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
    (htx : with_transaction deletedBlobFn self
      (.Immediate (toStr "TX_set_deleted_blob")) (blob, blob_metadata)
      ⦃ ((r : core.result.Result Unit anyhow.Error), (_db1 : database.KeystoreDB)) =>
        ∀ e, r = .Err e → walks e ⦄)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Unit) :
    set_deleted_blob self blob blob_metadata ⦃
        ((r1 : core.result.Result Unit anyhow.Error), (self1 : database.KeystoreDB)) =>
      ContextOutcome root r0 r1 ∧ DbFrame self self1 ⦄

/-- info: 'keystore2.database.KeystoreDB.set_deleted_blob_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.time.Duration,
 KeyMetaData.new,
 KeyMetaData.store_in_db,
 create_key_entry_internal,
 insert_keyparameter_internal,
 load_access_tuple,
 new,
 rebind_alias,
 remove_key_rows,
 set_blob_internal,
 with_transaction,
 gc.Gc.notify_gc,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 std.path.Path,
 std.time.SystemTime,
 std.time.SystemTimeError,
 watchdog_helper.watchdog.watch,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
 I64.Insts.CoreHashHash.hash,
 I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.as_millis,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.time.SystemTime.UNIX_EPOCH,
 std.time.SystemTime.duration_since,
 std.time.SystemTime.now,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 DateTimeError.Insts.CoreFmtDebug.fmt,
 DateTimeError.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 core.result.Result.Insts.AnyhowContext.context,
 core.result.ResultTError.Insts.RusqliteOptionalExtension.optional,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref,
 std.collections.hash.map.HashMap.insert,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms set_deleted_blob_spec

end keystore2.database.KeystoreDB

end SetDeletedBlob

section StoreNewKey

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
  renaming INVALID_ARGUMENT → invalidArgument

open database.KeystoreDB.store_new_key.closure.Insts renaming
  CoreOpsFunctionFnTupleShared10TransactionResultPairBoolKeyIdGuardError → newKeyFn

recall store_new_key_spec (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blob_info : database.BlobInfo) (cert_info : database.CertificateInfo)
    (metadata : database.KeyMetaData) (km_uuid : database.Uuid)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hrej : (key.alias = none ∨ (key.domain ≠ 0#i32 ∧ key.domain ≠ 2#i32) ∨
      key.blob ≠ none) → KsErrCtxSpec root database.KeyIdGuard)
    (hdistinct : ∀ a, key.alias = some a → (key.domain = 0#i32 ∨ key.domain = 2#i32) →
      key.blob = none → StoreNewKeyDistinctSupersededBlob blob_info)
    (hacc : ∀ a, key.alias = some a → (key.domain = 0#i32 ∨ key.domain = 2#i32) →
      key.blob = none → StoreNewKeyDistinctSupersededBlob blob_info →
      ∃ (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
        (begin : database.KeystoreDB → database.TransactionBehavior →
          core.result.Result rusqlite.transaction.Transaction anyhow.Error)
        (commit : TxCommit) (dropsTx : rusqlite.transaction.Transaction → Prop)
        (stock : rusqlite.Connection → Prop)
        (r0 : core.result.Result database.KeyIdGuard anyhow.Error),
        WithTransactionContract walks code begin commit drops dropsTx stock root ∧
        KeystoreConn stock self.conn ∧
        TxFirstAttempt walks code begin commit drops newKeyFn
          (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a)
          self (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")) r0 ∧
        database.KeystoreDB.with_transaction newKeyFn self
          (.Immediate (toStr "TX_store_new_key"))
          (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a)
          ⦃ ((r : core.result.Result database.KeyIdGuard anyhow.Error),
            (_db1 : database.KeystoreDB)) => ∀ e, r = .Err e → walks e ⦄ ∧
        ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard) :
    store_new_key self key key_type params blob_info cert_info metadata km_uuid ⦃
        ((res : core.result.Result database.KeyIdGuard anyhow.Error),
          (db1 : database.KeystoreDB)) =>
      ((key.alias = none ∨ (key.domain ≠ 0#i32 ∧ key.domain ≠ 2#i32) ∨ key.blob ≠ none) →
        db1 = self ∧
        match res with
        | .Ok _ => False
        | .Err e => root e = ErrRoot.ks (error.Error.Rc invalidArgument)) ∧
      (∀ a, key.alias = some a → (key.domain = 0#i32 ∨ key.domain = 2#i32) →
        key.blob = none →
        ∀ (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
          (begin : database.KeystoreDB → database.TransactionBehavior →
            core.result.Result rusqlite.transaction.Transaction anyhow.Error)
          (commit : TxCommit) (dropsTx : rusqlite.transaction.Transaction → Prop)
          (stock : rusqlite.Connection → Prop)
          (r0 : core.result.Result database.KeyIdGuard anyhow.Error),
          WithTransactionContract walks code begin commit drops dropsTx stock root →
          KeystoreConn stock self.conn →
          TxFirstAttempt walks code begin commit drops newKeyFn
            (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a)
            self (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")) r0 →
          (∀ (e : anyhow.Error) (db' : database.KeystoreDB),
            database.KeystoreDB.with_transaction newKeyFn self
              (.Immediate (toStr "TX_store_new_key"))
              (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a)
              = ok (.Err e, db') →
            walks e) →
          ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard →
          ContextOutcome root r0 res ∧ DbFrame self db1) ⦄

/-- info: 'keystore2.database.KeystoreDB.store_new_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.time.Duration,
 KeyMetaData.new,
 KeyMetaData.store_in_db,
 create_key_entry_internal,
 insert_keyparameter_internal,
 load_access_tuple,
 new,
 rebind_alias,
 remove_key_rows,
 set_blob_internal,
 with_transaction,
 gc.Gc.notify_gc,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 std.path.Path,
 std.time.SystemTime,
 std.time.SystemTimeError,
 watchdog_helper.watchdog.watch,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
 I64.Insts.CoreHashHash.hash,
 I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.as_millis,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.time.SystemTime.UNIX_EPOCH,
 std.time.SystemTime.duration_since,
 std.time.SystemTime.now,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 DateTimeError.Insts.CoreFmtDebug.fmt,
 DateTimeError.Insts.CoreFmtDisplay.fmt,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 core.result.Result.Insts.AnyhowContext.context,
 core.result.ResultTError.Insts.RusqliteOptionalExtension.optional,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref,
 std.collections.hash.map.HashMap.insert,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms store_new_key_spec

end keystore2.database.KeystoreDB

namespace keystore2.database.KeystoreDB.store_new_key.closure.Insts
namespace CoreOpsFunctionFnTupleShared10TransactionResultPairBoolKeyIdGuardError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb

recall call_spec (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String)
    (hdom : StoreNewKeyClosureDomain tx d ns kt u bi ci params md a) :
    call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃ (result :
        core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      StoreNewKeyClosurePost tx d ns kt u bi ci params md a result ⦄

/-- info: 'keystore2.database.KeystoreDB.store_new_key.closure.Insts.CoreOpsFunctionFnTupleShared10TransactionResultPairBoolKeyIdGuardError.call_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 KeyMetaData.store_in_db,
 create_key_entry_internal,
 insert_keyparameter_internal,
 rebind_alias,
 set_blob_internal,
 rusqlite.transaction.Transaction,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 std.hash.random.RandomState,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 std.collections.hash.map.HashMap,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.result.Result.Insts.AnyhowContext.context] -/
#guard_msgs (whitespace := lax) in
#print axioms call_spec

end CoreOpsFunctionFnTupleShared10TransactionResultPairBoolKeyIdGuardError
end keystore2.database.KeystoreDB.store_new_key.closure.Insts

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.Permission (KeyDesc)
open database.KeystoreDB.store_new_key.closure.Insts renaming
  CoreOpsFunctionFnTupleShared10TransactionResultPairBoolKeyIdGuardError → newKeyFn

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
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard)
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction newKeyFn self
        (.Immediate (toStr "TX_store_new_key"))
        (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a) =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result database.KeyIdGuard anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.store_new_key self key key_type params blob_info cert_info metadata
      km_uuid = ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.store_new_key_transaction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.time.Duration,
 database.KeyMetaData.new,
 database.KeyMetaData.store_in_db,
 database.KeystoreDB.create_key_entry_internal,
 database.KeystoreDB.insert_keyparameter_internal,
 database.KeystoreDB.load_access_tuple,
 database.KeystoreDB.new,
 database.KeystoreDB.rebind_alias,
 database.KeystoreDB.remove_key_rows,
 database.KeystoreDB.set_blob_internal,
 database.KeystoreDB.with_transaction,
 gc.Gc.notify_gc,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 std.path.Path,
 std.time.SystemTime,
 std.time.SystemTimeError,
 watchdog_helper.watchdog.watch,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
 I64.Insts.CoreHashHash.hash,
 I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.as_millis,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.time.SystemTime.UNIX_EPOCH,
 std.time.SystemTime.duration_since,
 std.time.SystemTime.now,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 database.DateTimeError.Insts.CoreFmtDebug.fmt,
 database.DateTimeError.Insts.CoreFmtDisplay.fmt,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 core.result.Result.Insts.AnyhowContext.context,
 core.result.ResultTError.Insts.RusqliteOptionalExtension.optional,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref,
 std.collections.hash.map.HashMap.insert,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms store_new_key_transaction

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

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.store_new_key_transaction_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.time.Duration,
 database.KeyMetaData.new,
 database.KeyMetaData.store_in_db,
 database.KeystoreDB.create_key_entry_internal,
 database.KeystoreDB.insert_keyparameter_internal,
 database.KeystoreDB.load_access_tuple,
 database.KeystoreDB.new,
 database.KeystoreDB.rebind_alias,
 database.KeystoreDB.remove_key_rows,
 database.KeystoreDB.set_blob_internal,
 database.KeystoreDB.with_transaction,
 gc.Gc.notify_gc,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 std.path.Path,
 std.time.SystemTime,
 std.time.SystemTimeError,
 watchdog_helper.watchdog.watch,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
 I64.Insts.CoreHashHash.hash,
 I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.as_millis,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.time.SystemTime.UNIX_EPOCH,
 std.time.SystemTime.duration_since,
 std.time.SystemTime.now,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 database.DateTimeError.Insts.CoreFmtDebug.fmt,
 database.DateTimeError.Insts.CoreFmtDisplay.fmt,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 core.result.Result.Insts.AnyhowContext.context,
 core.result.ResultTError.Insts.RusqliteOptionalExtension.optional,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref,
 std.collections.hash.map.HashMap.insert,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms store_new_key_transaction_fails

recall store_new_key_same_superseded_blob (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blob_info : database.BlobInfo) (cert_info : database.CertificateInfo)
    (metadata : database.KeyMetaData) (km_uuid : database.Uuid) (a : String)
    (w : Option watchdog_rs.WatchPoint) (tx : rusqlite.transaction.Transaction)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (halias : key.alias = some a) (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hblob : key.blob = none)
    (hsame : blob_info.superseded_blob = some (blob_info.blob, blob_info.metadata))
    (hbegin : begin self (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")) =
      .Ok tx)
    (htw : TxWatchReturns drops
      (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")))
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard)
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction newKeyFn self
        (.Immediate (toStr "TX_store_new_key"))
        (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a) =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result database.KeyIdGuard anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.store_new_key self key key_type params blob_info cert_info
      metadata km_uuid = ok (r1, self1)) :
    DbFrame self self1 ∧
    (∀ (g : database.KeyIdGuard) (e : anyhow.Error) (dropsGuard : database.KeyIdGuard → Prop),
      database.KeystoreDB.create_key_entry_internal tx key.domain key.nspace key_type
        km_uuid = ok (.Ok g) →
      dropsGuard g →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
        (some blob_info.blob) (some blob_info.metadata) = ok (.Err e) →
      ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard →
      ExternalsMore.AnyWalkedStrCtxSpec walks root Unit →
      FinalError walks code e →
      (∀ e1, newKeyFn.call (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info,
        params, metadata, a) tx = ok (.Err e1) → FinalError walks code e1) →
      ∃ e', r1 = .Err e' ∧ root e' = root e) ∧
    (∀ (g : database.KeyIdGuard) (sa : Str) (b : Bool)
      (updated : rusqlite.transaction.Transaction → database.KeyIdGuard → Str → Std.I32 →
        Std.I64 → database.KeyType → Nat),
      StoreNewKeyClosureOkGuard tx key.domain key.nspace key_type km_uuid blob_info cert_info
        params metadata a g sa b updated →
      commit newKeyFn (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params,
        metadata, a) tx = .Ok () →
      GcNotifyReturns self true →
      r1 = .Ok g)

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.store_new_key_same_superseded_blob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.time.Duration,
 database.KeyMetaData.new,
 database.KeyMetaData.store_in_db,
 database.KeystoreDB.create_key_entry_internal,
 database.KeystoreDB.insert_keyparameter_internal,
 database.KeystoreDB.load_access_tuple,
 database.KeystoreDB.new,
 database.KeystoreDB.rebind_alias,
 database.KeystoreDB.remove_key_rows,
 database.KeystoreDB.set_blob_internal,
 database.KeystoreDB.with_transaction,
 gc.Gc.notify_gc,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 std.path.Path,
 std.time.SystemTime,
 std.time.SystemTimeError,
 watchdog_helper.watchdog.watch,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
 I64.Insts.CoreHashHash.hash,
 I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.as_millis,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.time.SystemTime.UNIX_EPOCH,
 std.time.SystemTime.duration_since,
 std.time.SystemTime.now,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 database.DateTimeError.Insts.CoreFmtDebug.fmt,
 database.DateTimeError.Insts.CoreFmtDisplay.fmt,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 core.result.Result.Insts.AnyhowContext.context,
 core.result.ResultTError.Insts.RusqliteOptionalExtension.optional,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref,
 std.collections.hash.map.HashMap.insert,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms store_new_key_same_superseded_blob

end Keystore2Verify.DatabaseKeystoreDb

end StoreNewKey

section StoreNewCertificate

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
  renaming INVALID_ARGUMENT → invalidArgument

open database.KeystoreDB.store_new_certificate.closure.Insts renaming
  CoreOpsFunctionFnTupleShared6TransactionResultPairBoolKeyIdGuardError → newCertFn

recall store_new_certificate_spec (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (cert : Slice Std.U8) (km_uuid : database.Uuid)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hrej : (key.alias = none ∨ (key.domain ≠ 0#i32 ∧ key.domain ≠ 2#i32) ∨
      key.blob ≠ none) → KsErrCtxSpec root database.KeyIdGuard)
    (hacc : ∀ a, key.alias = some a → (key.domain = 0#i32 ∨ key.domain = 2#i32) →
      key.blob = none →
      ∃ (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
        (begin : database.KeystoreDB → database.TransactionBehavior →
          core.result.Result rusqlite.transaction.Transaction anyhow.Error)
        (commit : TxCommit) (dropsTx : rusqlite.transaction.Transaction → Prop)
        (stock : rusqlite.Connection → Prop)
        (r0 : core.result.Result database.KeyIdGuard anyhow.Error),
        WithTransactionContract walks code begin commit drops dropsTx stock root ∧
        KeystoreConn stock self.conn ∧
        TxFirstAttempt walks code begin commit drops newCertFn
          (key.domain, key.nspace, key_type, km_uuid, cert, a)
          self (database.TransactionBehavior.Immediate (toStr "TX_store_new_certificate")) r0 ∧
        database.KeystoreDB.with_transaction newCertFn self
          (.Immediate (toStr "TX_store_new_certificate"))
          (key.domain, key.nspace, key_type, km_uuid, cert, a)
          ⦃ ((r : core.result.Result database.KeyIdGuard anyhow.Error),
            (_db1 : database.KeystoreDB)) => ∀ e, r = .Err e → walks e ⦄ ∧
        ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard) :
    store_new_certificate self key key_type cert km_uuid ⦃
        ((res : core.result.Result database.KeyIdGuard anyhow.Error),
          (db1 : database.KeystoreDB)) =>
      ((key.alias = none ∨ (key.domain ≠ 0#i32 ∧ key.domain ≠ 2#i32) ∨ key.blob ≠ none) →
        db1 = self ∧
        match res with
        | .Ok _ => False
        | .Err e => root e = ErrRoot.ks (error.Error.Rc invalidArgument)) ∧
      (∀ a, key.alias = some a → (key.domain = 0#i32 ∨ key.domain = 2#i32) →
        key.blob = none →
        ∀ (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
          (begin : database.KeystoreDB → database.TransactionBehavior →
            core.result.Result rusqlite.transaction.Transaction anyhow.Error)
          (commit : TxCommit) (dropsTx : rusqlite.transaction.Transaction → Prop)
          (stock : rusqlite.Connection → Prop)
          (r0 : core.result.Result database.KeyIdGuard anyhow.Error),
          WithTransactionContract walks code begin commit drops dropsTx stock root →
          KeystoreConn stock self.conn →
          TxFirstAttempt walks code begin commit drops newCertFn
            (key.domain, key.nspace, key_type, km_uuid, cert, a)
            self (database.TransactionBehavior.Immediate (toStr "TX_store_new_certificate")) r0 →
          (∀ (e : anyhow.Error) (db' : database.KeystoreDB),
            database.KeystoreDB.with_transaction newCertFn self
              (.Immediate (toStr "TX_store_new_certificate"))
              (key.domain, key.nspace, key_type, km_uuid, cert, a) = ok (.Err e, db') →
            walks e) →
          ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard →
          ContextOutcome root r0 res ∧ DbFrame self db1) ⦄

/-- info: 'keystore2.database.KeystoreDB.store_new_certificate_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.time.Duration,
 KeyMetaData.new,
 KeyMetaData.store_in_db,
 create_key_entry_internal,
 insert_keyparameter_internal,
 load_access_tuple,
 new,
 rebind_alias,
 remove_key_rows,
 set_blob_internal,
 with_transaction,
 gc.Gc.notify_gc,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 std.path.Path,
 std.time.SystemTime,
 std.time.SystemTimeError,
 watchdog_helper.watchdog.watch,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
 I64.Insts.CoreHashHash.hash,
 I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.as_millis,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.time.SystemTime.UNIX_EPOCH,
 std.time.SystemTime.duration_since,
 std.time.SystemTime.now,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 DateTimeError.Insts.CoreFmtDebug.fmt,
 DateTimeError.Insts.CoreFmtDisplay.fmt,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 core.result.Result.Insts.AnyhowContext.context,
 core.result.ResultTError.Insts.RusqliteOptionalExtension.optional,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref,
 std.collections.hash.map.HashMap.insert,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms store_new_certificate_spec

end keystore2.database.KeystoreDB

namespace keystore2.database.KeystoreDB.store_new_certificate.closure.Insts
namespace CoreOpsFunctionFnTupleShared6TransactionResultPairBoolKeyIdGuardError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.SpecStyle

recall call_spec (root : anyhow.Error → ErrRoot)
    (rootDt : database.DateTimeError → ErrRoot)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8) (a : String)
    (ha : (ExternalsMore.utf8Bytes a).length ≤ Std.Usize.max)
    (dropsGuard : database.KeyIdGuard → Prop)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u ⦃ StrCtxKeeps root ⦄)
    (hdropg : ∀ g, database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) →
      CertificateGuardDropRequired tx d ns kt cert a g → dropsGuard g)
    (hset : ∀ g, database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
        (some cert) none ⦃ StrCtxKeeps root ⦄)
    (hnew : ∀ g, CertificateBlobStored tx d ns kt u cert g →
      database.KeyMetaData.new ⦃ fun _ => True ⦄ ∧
      database.DateTime.now ⦃ fun _ => True ⦄ ∧
      DateTimeStrCtxSpec rootDt root)
    (hadd : ∀ g m0 t, CertificateBlobStored tx d ns kt u cert g →
      database.KeyMetaData.new = ok m0 → database.DateTime.now = ok (.Ok t) →
      database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) ⦃ fun _ => True ⦄)
    (hmeta : ∀ g m0 t m1, CertificateMetadataPrepared tx d ns kt u cert g m0 t m1 →
      database.KeyMetaData.store_in_db m1 g tx ⦃ StrCtxKeeps root ⦄)
    (hrebind : ∀ g m0 t m1, CertificateMetadataStored tx d ns kt u cert g m0 t m1 →
      ExternalsMore.StringDerefSpec ∧ ∀ sa : Str, sa.val = ExternalsMore.utf8Bytes a →
        database.KeystoreDB.rebind_alias tx g sa d ns kt ⦃ StrCtxKeeps root ⦄)
    (updated : rusqlite.transaction.Transaction → database.KeyIdGuard → Str → Std.I32 →
      Std.I64 → database.KeyType → Nat)
    (hflag : ∀ g m0 t m1 (sa : Str) b, CertificateMetadataStored tx d ns kt u cert g m0 t m1 →
      sa.val = ExternalsMore.utf8Bytes a →
      database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Ok b) →
      RebindAliasFlagContract updated) :
    call (d, ns, kt, u, cert, a) tx ⦃ (result :
        core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      match result with
      | .Ok (b, g) =>
          ∃ (m0 : database.KeyMetaData) (t : database.DateTime) (m1 : database.KeyMetaData)
            (sa : Str), CertificateMetadataStored tx d ns kt u cert g m0 t m1 ∧
            sa.val = ExternalsMore.utf8Bytes a ∧
            database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Ok b) ∧
            b = decide (0 < updated tx g sa d ns kt)
      | .Err e =>
          (∃ x, database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Err x) ∧
            WithStrContext database.KeyIdGuard x e ∧ root e = root x) ∨
          (∃ g x, database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) ∧
            database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
              (some cert) none = ok (.Err x) ∧
            WithStrContext Unit x e ∧ root e = root x) ∨
          (∃ g m0 x, CertificateBlobStored tx d ns kt u cert g ∧
            database.KeyMetaData.new = ok m0 ∧ database.DateTime.now = ok (.Err x) ∧
            root e = rootDt x) ∨
          (∃ g m0 t m1 x, CertificateMetadataPrepared tx d ns kt u cert g m0 t m1 ∧
            database.KeyMetaData.store_in_db m1 g tx = ok (.Err x) ∧
            WithStrContext Unit x e ∧ root e = root x) ∨
          (∃ (g : database.KeyIdGuard) (m0 : database.KeyMetaData) (t : database.DateTime)
              (m1 : database.KeyMetaData) (sa : Str) (x : anyhow.Error),
            CertificateMetadataStored tx d ns kt u cert g m0 t m1 ∧
            sa.val = ExternalsMore.utf8Bytes a ∧
            database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Err x) ∧
            WithStrContext Bool x e ∧ root e = root x) ⦄

/-- info: 'keystore2.database.KeystoreDB.store_new_certificate.closure.Insts.CoreOpsFunctionFnTupleShared6TransactionResultPairBoolKeyIdGuardError.call_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 core.time.Duration,
 KeyMetaData.new,
 KeyMetaData.store_in_db,
 create_key_entry_internal,
 rebind_alias,
 set_blob_internal,
 rusqlite.transaction.Transaction,
 std.time.SystemTime,
 std.time.SystemTimeError,
 I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
 I64.Insts.CoreHashHash.hash,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 core.time.Duration.as_millis,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.time.SystemTime.UNIX_EPOCH,
 std.time.SystemTime.duration_since,
 std.time.SystemTime.now,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 DateTimeError.Insts.CoreFmtDebug.fmt,
 DateTimeError.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 std.collections.hash.map.HashMap.insert,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms call_spec

end CoreOpsFunctionFnTupleShared6TransactionResultPairBoolKeyIdGuardError
end keystore2.database.KeystoreDB.store_new_certificate.closure.Insts

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.Permission (KeyDesc)
open database.KeystoreDB.store_new_certificate.closure.Insts renaming
  CoreOpsFunctionFnTupleShared6TransactionResultPairBoolKeyIdGuardError → newCertFn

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
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard)
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction newCertFn self
        (.Immediate (toStr "TX_store_new_certificate"))
        (key.domain, key.nspace, key_type, km_uuid, cert, a) =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result database.KeyIdGuard anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.store_new_certificate self key key_type cert km_uuid =
      ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.store_new_certificate_transaction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.time.Duration,
 database.KeyMetaData.new,
 database.KeyMetaData.store_in_db,
 database.KeystoreDB.create_key_entry_internal,
 database.KeystoreDB.insert_keyparameter_internal,
 database.KeystoreDB.load_access_tuple,
 database.KeystoreDB.new,
 database.KeystoreDB.rebind_alias,
 database.KeystoreDB.remove_key_rows,
 database.KeystoreDB.set_blob_internal,
 database.KeystoreDB.with_transaction,
 gc.Gc.notify_gc,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 std.path.Path,
 std.time.SystemTime,
 std.time.SystemTimeError,
 watchdog_helper.watchdog.watch,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
 I64.Insts.CoreHashHash.hash,
 I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.as_millis,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.time.SystemTime.UNIX_EPOCH,
 std.time.SystemTime.duration_since,
 std.time.SystemTime.now,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 database.DateTimeError.Insts.CoreFmtDebug.fmt,
 database.DateTimeError.Insts.CoreFmtDisplay.fmt,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 core.result.Result.Insts.AnyhowContext.context,
 core.result.ResultTError.Insts.RusqliteOptionalExtension.optional,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref,
 std.collections.hash.map.HashMap.insert,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms store_new_certificate_transaction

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

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.store_new_certificate_transaction_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.time.Duration,
 database.KeyMetaData.new,
 database.KeyMetaData.store_in_db,
 database.KeystoreDB.create_key_entry_internal,
 database.KeystoreDB.insert_keyparameter_internal,
 database.KeystoreDB.load_access_tuple,
 database.KeystoreDB.new,
 database.KeystoreDB.rebind_alias,
 database.KeystoreDB.remove_key_rows,
 database.KeystoreDB.set_blob_internal,
 database.KeystoreDB.with_transaction,
 gc.Gc.notify_gc,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 std.path.Path,
 std.time.SystemTime,
 std.time.SystemTimeError,
 watchdog_helper.watchdog.watch,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
 I64.Insts.CoreHashHash.hash,
 I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.as_millis,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.time.SystemTime.UNIX_EPOCH,
 std.time.SystemTime.duration_since,
 std.time.SystemTime.now,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 database.DateTimeError.Insts.CoreFmtDebug.fmt,
 database.DateTimeError.Insts.CoreFmtDisplay.fmt,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 core.result.Result.Insts.AnyhowContext.context,
 core.result.ResultTError.Insts.RusqliteOptionalExtension.optional,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref,
 std.collections.hash.map.HashMap.insert,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms store_new_certificate_transaction_fails

end Keystore2Verify.DatabaseKeystoreDb

end StoreNewCertificate

section LoadKeyEntry

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open core.ops.function renaming Fn → FnTrait
open Keystore2Verify.Permission (KeyDesc)

recall load_key_entry_spec (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : LoadEntryAccess)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (w : Option watchdog_rs.WatchPoint)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_entry") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hint : load_key_entry_internal inst self key key_type load_bits caller_uid
      check_permission ⦃ fun _ => True ⦄)
    (herr : ∀ e self1, load_key_entry_internal inst self key key_type load_bits caller_uid
        check_permission = ok (.Err e, self1) →
      IsLockedErrorContract walks code ∧ FinalError walks code e ∧ AllocFmtFormatSpec ∧
      CoreFmtArgumentsFromStrNonconstSpec ∧
      ExternalsMore.AnyWalkedCtxSpec walks root (database.KeyIdGuard × database.KeyEntry)) :
    load_key_entry inst self key key_type load_bits caller_uid check_permission ⦃
        ((res : core.result.Result (database.KeyIdGuard × database.KeyEntry) anyhow.Error),
          (db1 : database.KeystoreDB)) =>
      DbFrame self db1 ∧
      match res with
      | .Ok x =>
          load_key_entry_internal inst self key key_type load_bits caller_uid check_permission =
            ok (.Ok x, db1) ∧
          LoadedEntryOf inst access post commitTx self key key_type load_bits caller_uid
            check_permission x
      | .Err e => ∃ e0,
          load_key_entry_internal inst self key key_type load_bits caller_uid check_permission =
            ok (.Err e0, db1) ∧
          root e = root e0 ∧
          LoadEntryErrorFrom inst access post commitTx root self key key_type load_bits caller_uid
            check_permission e0 ⦄

/-- info: 'keystore2.database.KeystoreDB.load_key_entry_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 utils.check_key_permission,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.time.Duration,
 KeyMetaData.load_from_db,
 is_locked_error,
 load_access_tuple,
 load_blob_components,
 load_key_entry_internal,
 load_key_parameters,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 watchdog_helper.watchdog.watch,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.from_micros,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.RandomState,
 std.thread.functions.sleep,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 Uuid.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms load_key_entry_spec

recall load_key_entry_loop_spec (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : LoadEntryAccess)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hint : load_key_entry_internal inst self key key_type load_bits caller_uid
      check_permission ⦃ fun _ => True ⦄)
    (herr : ∀ e self1, load_key_entry_internal inst self key key_type load_bits caller_uid
        check_permission = ok (.Err e, self1) →
      IsLockedErrorContract walks code ∧ FinalError walks code e ∧ AllocFmtFormatSpec ∧
      CoreFmtArgumentsFromStrNonconstSpec ∧
      ExternalsMore.AnyWalkedCtxSpec walks root (database.KeyIdGuard × database.KeyEntry)) :
    load_key_entry_loop inst check_permission self key key_type load_bits caller_uid
        ⦃ ((res : core.result.Result (database.KeyIdGuard × database.KeyEntry) anyhow.Error),
          (db1 : database.KeystoreDB)) =>
      DbFrame self db1 ∧
      match res with
      | .Ok x =>
          load_key_entry_internal inst self key key_type load_bits caller_uid check_permission =
            ok (.Ok x, db1) ∧
          LoadedEntryOf inst access post commitTx self key key_type load_bits caller_uid
            check_permission x
      | .Err e => ∃ e0,
          load_key_entry_internal inst self key key_type load_bits caller_uid check_permission =
            ok (.Err e0, db1) ∧
          root e = root e0 ∧
          LoadEntryErrorFrom inst access post commitTx root self key key_type load_bits caller_uid
            check_permission e0 ⦄

/-- info: 'keystore2.database.KeystoreDB.load_key_entry_loop_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 utils.check_key_permission,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.time.Duration,
 KeyMetaData.load_from_db,
 is_locked_error,
 load_access_tuple,
 load_blob_components,
 load_key_entry_internal,
 load_key_parameters,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.from_micros,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.RandomState,
 std.thread.functions.sleep,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 Uuid.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms load_key_entry_loop_spec

end keystore2.database.KeystoreDB

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open core.ops.function renaming Fn → FnTrait
open std.thread.functions renaming sleep → threadSleep
open Keystore2Verify.Permission (KeyDesc)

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

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.load_key_entry_locked_retry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 utils.check_key_permission,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.time.Duration,
 database.KeyMetaData.load_from_db,
 database.KeystoreDB.is_locked_error,
 database.KeystoreDB.load_access_tuple,
 database.KeystoreDB.load_blob_components,
 database.KeystoreDB.load_key_entry_internal,
 database.KeystoreDB.load_key_parameters,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 watchdog_helper.watchdog.watch,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.from_micros,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.RandomState,
 std.thread.functions.sleep,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms load_key_entry_locked_retry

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

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.load_key_entry_loop_locked_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 utils.check_key_permission,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.time.Duration,
 database.KeyMetaData.load_from_db,
 database.KeystoreDB.is_locked_error,
 database.KeystoreDB.load_access_tuple,
 database.KeystoreDB.load_blob_components,
 database.KeystoreDB.load_key_entry_internal,
 database.KeystoreDB.load_key_parameters,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.from_micros,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.RandomState,
 std.thread.functions.sleep,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms load_key_entry_loop_locked_step

end Keystore2Verify.DatabaseKeystoreDb

end LoadKeyEntry

section DeleteReceivedGrants

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb

recall delete_received_grants_spec (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (user : utils.AndroidUserId)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection) (sv : Str)
    (hderef : ExternalsMore.TxDerefSpec conn) (hoff : ExternalsMore.AidUserOffsetSpec)
    (hto : StrToOwnedSpec) (hstr : ExternalsMore.ToStringSpec) (hpush : StringPushStrSpec)
    (hsd : ExternalsMore.StringDerefSpec) (hfmt : AllocFmtFormatSpec)
    (hsv : sv.val = ExternalsMore.utf8Bytes deleteGrantsSql)
    (walksSql : rusqlite.error.Error → Prop)
    (hexec : executeDeleteReceivedGrants (conn tx) sv user ⦃
        (r : core.result.Result Std.Usize rusqlite.error.Error) => ∀ x, r = .Err x → walksSql x ⦄)
    (hctx : RusqliteCtxSpec walksSql rootSql root Std.Usize) :
    delete_received_grants tx user ⦃ (result : core.result.Result Bool anyhow.Error) =>
      match result with
      | .Ok b => ∃ n, executeDeleteReceivedGrants (conn tx) sv user = ok (.Ok n) ∧
          (b = true ↔ n.val ≠ 0)
      | .Err e => ∃ x, executeDeleteReceivedGrants (conn tx) sv user = ok (.Err x) ∧
          root e = rootSql x ⦄

/-- info: 'keystore2.database.KeystoreDB.delete_received_grants_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 alloc.fmt.format,
 rusqlite.Connection.execute,
 rusqlite.error.Error,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 I32.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.push_str,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 rustutils.android.users.AID_USER_OFFSET,
 alloc.string.ToString.Blanket.to_string,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms delete_received_grants_spec

end keystore2.database.KeystoreDB

end DeleteReceivedGrants

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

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
    (h1 : ExternalsMore.AnyWalkedStrCtxSpec walks root database.KeyAccessInfo)
    (h2 : ExternalsMore.AnyWalkedStrCtxSpec walks root Unit)
    (h3 : ExternalsMore.AnyWalkedStrCtxSpec walks root (Bool × Unit)) :
    (unbindFn inst).call (key, key_type, caller_uid, check_permission) tx = ok (.Ok (g, ())) ∧
      g = decide (0 < deleted tx acc.key_id)

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.unbind_key_closure_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 database.KeystoreDB.load_access_tuple,
 database.KeystoreDB.remove_key_rows,
 rusqlite.transaction.Transaction,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.result.Result.Insts.AnyhowContext.context] -/
#guard_msgs (whitespace := lax) in
#print axioms unbind_key_closure_ok

recall unbind_key_closure_denied (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    {T0 : Type}
    (inst : FnTrait T0 (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (tx : rusqlite.transaction.Transaction) (key : KeyDesc) (key_type : database.KeyType)
    (caller_uid : utils.AppUid) (check_permission : T0) (acc : database.KeyAccessInfo)
    (e : anyhow.Error) (hw : walks e)
    (hacc : database.KeystoreDB.load_access_tuple tx key key_type caller_uid = ok (.Ok acc))
    (hperm : inst.call check_permission (acc.descriptor, acc.vector) = ok (.Err e))
    (h1 : ExternalsMore.AnyWalkedStrCtxSpec walks root database.KeyAccessInfo)
    (h2 : ExternalsMore.AnyWalkedStrCtxSpec walks root Unit) :
    ∃ e', (unbindFn inst).call (key, key_type, caller_uid, check_permission) tx = ok (.Err e') ∧
      root e' = root e

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.unbind_key_closure_denied' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 database.KeystoreDB.load_access_tuple,
 database.KeystoreDB.remove_key_rows,
 rusqlite.transaction.Transaction,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.result.Result.Insts.AnyhowContext.context] -/
#guard_msgs (whitespace := lax) in
#print axioms unbind_key_closure_denied

recall unbind_key_closure_access_error (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    {T0 : Type}
    (inst : FnTrait T0 (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (tx : rusqlite.transaction.Transaction) (key : KeyDesc) (key_type : database.KeyType)
    (caller_uid : utils.AppUid) (check_permission : T0) (e : anyhow.Error) (hw : walks e)
    (hacc : database.KeystoreDB.load_access_tuple tx key key_type caller_uid = ok (.Err e))
    (h1 : ExternalsMore.AnyWalkedStrCtxSpec walks root database.KeyAccessInfo) :
    ∃ e', (unbindFn inst).call (key, key_type, caller_uid, check_permission) tx = ok (.Err e') ∧
      root e' = root e

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.unbind_key_closure_access_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 database.KeystoreDB.load_access_tuple,
 database.KeystoreDB.remove_key_rows,
 rusqlite.transaction.Transaction,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.result.Result.Insts.AnyhowContext.context] -/
#guard_msgs (whitespace := lax) in
#print axioms unbind_key_closure_access_error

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
    (h1 : ExternalsMore.AnyWalkedStrCtxSpec walks root database.KeyAccessInfo)
    (h2 : ExternalsMore.AnyWalkedStrCtxSpec walks root Unit)
    (h3 : ExternalsMore.AnyWalkedStrCtxSpec walks root (Bool × Unit)) :
    ∃ e', (unbindFn inst).call (key, key_type, caller_uid, check_permission) tx = ok (.Err e') ∧
      root e' = root e

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.unbind_key_closure_remove_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 database.KeystoreDB.load_access_tuple,
 database.KeystoreDB.remove_key_rows,
 rusqlite.transaction.Transaction,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.result.Result.Insts.AnyhowContext.context] -/
#guard_msgs (whitespace := lax) in
#print axioms unbind_key_closure_remove_error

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
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Unit)
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction (unbindFn inst) self
        (.Immediate (toStr "TX_unbind_key")) (key, key_type, caller_uid, check_permission) =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result Unit anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.unbind_key inst self key key_type caller_uid check_permission =
      ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.unbind_key_transaction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.time.Duration,
 database.KeyMetaData.new,
 database.KeyMetaData.store_in_db,
 database.KeystoreDB.create_key_entry_internal,
 database.KeystoreDB.insert_keyparameter_internal,
 database.KeystoreDB.load_access_tuple,
 database.KeystoreDB.new,
 database.KeystoreDB.rebind_alias,
 database.KeystoreDB.remove_key_rows,
 database.KeystoreDB.set_blob_internal,
 database.KeystoreDB.with_transaction,
 gc.Gc.notify_gc,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 std.path.Path,
 std.time.SystemTime,
 std.time.SystemTimeError,
 watchdog_helper.watchdog.watch,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
 I64.Insts.CoreHashHash.hash,
 I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.as_millis,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.time.SystemTime.UNIX_EPOCH,
 std.time.SystemTime.duration_since,
 std.time.SystemTime.now,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 database.DateTimeError.Insts.CoreFmtDebug.fmt,
 database.DateTimeError.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 core.result.Result.Insts.AnyhowContext.context,
 core.result.ResultTError.Insts.RusqliteOptionalExtension.optional,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref,
 std.collections.hash.map.HashMap.insert,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms unbind_key_transaction

end UnbindKey

end Keystore2Verify.DatabaseKeystoreDb

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open core.ops.function renaming Fn → FnTrait
open Keystore2Verify.Permission (KeyDesc)
open database.KeystoreDB.unbind_key.closure.Insts renaming
  CoreOpsFunctionFnTupleShared4TransactionResultPairBoolTupleError → unbindFn

recall unbind_key_spec (root : anyhow.Error → ErrRoot)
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
    (htx : with_transaction (unbindFn inst) self
      (.Immediate (toStr "TX_unbind_key")) (key, key_type, caller_uid, check_permission)
      ⦃ ((r : core.result.Result Unit anyhow.Error), (_db1 : database.KeystoreDB)) =>
        ∀ e, r = .Err e → walks e ⦄)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Unit) :
    unbind_key inst self key key_type caller_uid check_permission ⦃
        ((r1 : core.result.Result Unit anyhow.Error), (self1 : database.KeystoreDB)) =>
      ContextOutcome root r0 r1 ∧ DbFrame self self1 ⦄

/-- info: 'keystore2.database.KeystoreDB.unbind_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.time.Duration,
 KeyMetaData.new,
 KeyMetaData.store_in_db,
 create_key_entry_internal,
 insert_keyparameter_internal,
 load_access_tuple,
 new,
 rebind_alias,
 remove_key_rows,
 set_blob_internal,
 with_transaction,
 gc.Gc.notify_gc,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 std.path.Path,
 std.time.SystemTime,
 std.time.SystemTimeError,
 watchdog_helper.watchdog.watch,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
 I64.Insts.CoreHashHash.hash,
 I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.as_millis,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.time.SystemTime.UNIX_EPOCH,
 std.time.SystemTime.duration_since,
 std.time.SystemTime.now,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 DateTimeError.Insts.CoreFmtDebug.fmt,
 DateTimeError.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 core.result.Result.Insts.AnyhowContext.context,
 core.result.ResultTError.Insts.RusqliteOptionalExtension.optional,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref,
 std.collections.hash.map.HashMap.insert,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms unbind_key_spec

end keystore2.database.KeystoreDB

section GetKeyKmUuid

namespace keystore2.database.KeystoreDB.get_key_km_uuid.closure.Insts
namespace CoreOpsFunctionFnOnceTupleShared0RowResultUuidError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb

recall call_once_spec (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (hu : Database.UuidFromSqlContract vref fsk)
    (hname : ∀ v, cell row 0#usize = some v → (¬ ∃ bs, vref v = .blob bs) →
      ExternalsMore.Utf8Ok (colName row 0#usize)) :
    call_once () row ⦃ (result : core.result.Result database.Uuid rusqlite.error.Error) =>
      match result with
      | .Ok u => ∃ v bs, cell row 0#usize = some v ∧ vref v = .blob bs ∧ bs.length = 16 ∧
          u.val = bs
      | .Err x =>
          (∀ v, cell row 0#usize = some v → ∀ bs, vref v = .blob bs → bs.length ≠ 16) ∧
          rootSql x = ErrRoot.other ⦄

/-- info: 'keystore2.database.KeystoreDB.get_key_km_uuid.closure.Insts.CoreOpsFunctionFnOnceTupleShared0RowResultUuidError.call_once_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 Usize.Insts.RusqliteRowRowIndex.idx,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value_ref.ValueRef,
 DateTime.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 Uuid.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result] -/
#guard_msgs (whitespace := lax) in
#print axioms call_once_spec

end CoreOpsFunctionFnOnceTupleShared0RowResultUuidError
end keystore2.database.KeystoreDB.get_key_km_uuid.closure.Insts

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb

recall get_key_km_uuid_spec (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (walksSql : rusqlite.error.Error → Prop)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : RusqliteCtxSpec walksSql rootSql root database.Uuid)
    (hfound : foundS (conn tx) kmUuidSql (i64Params key_id) ≠ none)
    (hrow : ∀ row, foundS (conn tx) kmUuidSql (i64Params key_id) = some (.row row) →
      ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql ∧
      Database.UuidFromSqlContract vref fsk ∧
      ∀ v, cell row 0#usize = some v → (¬ ∃ bs, vref v = .blob bs) →
        ExternalsMore.Utf8Ok (colName row 0#usize))
    (hnorow : foundS (conn tx) kmUuidSql (i64Params key_id) = some .noRow → walksSql noRows)
    (hfail : ∀ x, foundS (conn tx) kmUuidSql (i64Params key_id) = some (.failed x) →
      walksSql x) :
    get_key_km_uuid tx key_id ⦃ (result : core.result.Result database.Uuid anyhow.Error) =>
      match result with
      | .Ok u => ∃ row v bs, foundS (conn tx) kmUuidSql (i64Params key_id) = some (.row row) ∧
          cell row 0#usize = some v ∧ vref v = .blob bs ∧ bs.length = 16 ∧ u.val = bs
      | .Err e =>
          (foundS (conn tx) kmUuidSql (i64Params key_id) = some .noRow ∧
            root e = ErrRoot.other) ∨
          (∃ x, foundS (conn tx) kmUuidSql (i64Params key_id) = some (.failed x) ∧
            root e = rootSql x) ∨
          (∃ row, foundS (conn tx) kmUuidSql (i64Params key_id) = some (.row row) ∧
            (∀ v, cell row 0#usize = some v → ∀ bs, vref v = .blob bs → bs.length ≠ 16) ∧
            root e = ErrRoot.other) ⦄

/-- info: 'keystore2.database.KeystoreDB.get_key_km_uuid_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 alloc.fmt.format,
 alloc.sync.Arc,
 new,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 std.path.Path,
 std.path.PathBuf,
 std.time.SystemTime,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Tuple.Insts.RusqliteParamsParams.__bind_in,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 DateTime.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 Uuid.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 core.result.Result.Insts.AnyhowContext.context,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms get_key_km_uuid_spec

end keystore2.database.KeystoreDB

end GetKeyKmUuid

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

section LoadKeyComponents
open Keystore2Verify.SpecStyle

recall keystore2.database.KeystoreDB.load_key_components_spec (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (load_bits : database.KeyEntryLoadBits)
    (key_id : Std.I64)
    (hm : database.KeyMetaData.load_from_db key_id tx ⦃ StrCtxKeeps root ⦄)
    (hb : ∀ m, database.KeyMetaData.load_from_db key_id tx = ok (.Ok m) →
      database.KeystoreDB.load_blob_components key_id load_bits tx ⦃ StrCtxKeeps root ⦄)
    (hp : ∀ b, KeyBlobsLoaded tx load_bits key_id b →
      database.KeystoreDB.load_key_parameters key_id tx ⦃ StrCtxKeeps root ⦄)
    (hu : ∀ ps, KeyParametersLoaded tx load_bits key_id ps →
      database.KeystoreDB.get_key_km_uuid tx key_id ⦃ StrCtxKeeps root ⦄) :
    database.KeystoreDB.load_key_components tx load_bits key_id ⦃ (result :
        core.result.Result database.KeyEntry anyhow.Error) =>
      match result with
      | .Ok ent => KeyComponentsLoaded tx load_bits key_id ent
      | .Err e =>
          (∃ x, database.KeyMetaData.load_from_db key_id tx = ok (.Err x) ∧
            WithStrContext database.KeyMetaData x e ∧ root e = root x) ∨
          (∃ m x, database.KeyMetaData.load_from_db key_id tx = ok (.Ok m) ∧
            database.KeystoreDB.load_blob_components key_id load_bits tx = ok (.Err x) ∧
            WithStrContext BlobComponents x e ∧ root e = root x) ∨
          (∃ b x, KeyBlobsLoaded tx load_bits key_id b ∧
            database.KeystoreDB.load_key_parameters key_id tx = ok (.Err x) ∧
            WithStrContext (alloc.vec.Vec key_parameter.KeyParameter) x e ∧ root e = root x) ∨
          (∃ ps x, KeyParametersLoaded tx load_bits key_id ps ∧
            database.KeystoreDB.get_key_km_uuid tx key_id = ok (.Err x) ∧
            WithStrContext database.Uuid x e ∧ root e = root x) ⦄

/-- info: 'keystore2.database.KeystoreDB.load_key_components_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 alloc.fmt.format,
 database.KeyMetaData.load_from_db,
 database.KeystoreDB.load_blob_components,
 database.KeystoreDB.load_key_parameters,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.RandomState,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 std.collections.hash.map.HashMap,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms keystore2.database.KeystoreDB.load_key_components_spec

recall keystore2.database.KeystoreDB.load_key_components_unknown_subcomponent
    (root : anyhow.Error → ErrRoot)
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
    (h1 : Keystore2Verify.ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : Keystore2Verify.ExternalsMore.AnyWalkedStrCtxSpec walks root BlobComponents)
    (hwalk : ∀ x, r = .Err x → walks x) :
    database.KeystoreDB.load_key_components tx load_bits key_id ⦃ (result :
        core.result.Result database.KeyEntry anyhow.Error) =>
      ∃ e, result = .Err e ∧
        (scanOk tx key_id → decodes tx key_id → LoadedBlobsPresent (rows tx key_id) km pub →
          root e = ErrRoot.ks Keystore2Verify.Permission.sysError) ⦄

/-- info: 'keystore2.database.KeystoreDB.load_key_components_unknown_subcomponent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 alloc.fmt.format,
 alloc.sync.Arc,
 database.BlobMetaData.load_from_db,
 database.KeyMetaData.load_from_db,
 database.KeystoreDB.load_blob_components,
 database.KeystoreDB.load_key_parameters,
 database.KeystoreDB.new,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 std.path.Path,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.RandomState,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 database.SubComponentType.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms keystore2.database.KeystoreDB.load_key_components_unknown_subcomponent

recall keystore2.database.KeystoreDB.load_key_components_blob_missing
    (root : anyhow.Error → ErrRoot)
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
    (h1 : Keystore2Verify.ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : Keystore2Verify.ExternalsMore.AnyWalkedStrCtxSpec walks root BlobComponents)
    (hwalk : ∀ x, r = .Err x → walks x) :
    database.KeystoreDB.load_key_components tx load_bits key_id ⦃ (result :
        core.result.Result database.KeyEntry anyhow.Error) =>
      ∃ e, result = .Err e ∧ (scanOk tx key_id → root e = ErrRoot.other) ⦄

/-- info: 'keystore2.database.KeystoreDB.load_key_components_blob_missing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 alloc.fmt.format,
 alloc.sync.Arc,
 database.BlobMetaData.load_from_db,
 database.KeyMetaData.load_from_db,
 database.KeystoreDB.load_blob_components,
 database.KeystoreDB.load_key_parameters,
 database.KeystoreDB.new,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 std.path.Path,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.RandomState,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 database.SubComponentType.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms keystore2.database.KeystoreDB.load_key_components_blob_missing

end LoadKeyComponents

end Keystore2Verify.DatabaseKeystoreDb

section InsertAuthToken

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open database.perboot.PerbootDB renaming insert_auth_token_entry → insertAuthTokenEntry
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open HardwareAuthToken.HardwareAuthToken.Insts.CoreCloneClone renaming clone → hatClone

recall insert_auth_token_spec (self : database.KeystoreDB)
    (auth_token : HardwareAuthToken.HardwareAuthToken)
    (pd : database.perboot.PerbootDB) (hat : HardwareAuthToken.HardwareAuthToken)
    (bt : database.BootTime) (ate : database.AuthTokenEntry)
    (hderef : arcDeref alloc.alloc.Global self.perboot = ok pd)
    (hclone : hatClone auth_token = ok hat)
    (hnow : database.BootTime.now = ok bt)
    (hnew : database.AuthTokenEntry.new hat bt = ok ate)
    (hins : insertAuthTokenEntry pd ate = ok ()) :
    insert_auth_token self auth_token ⦃ (result : database.KeystoreDB) =>
      result = self ⦄

/-- info: 'keystore2.database.KeystoreDB.insert_auth_token_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 async_task.AsyncTaskState,
 rusqlite.Connection,
 utils.get_current_time_in_milliseconds,
 alloc.sync.Arc,
 AuthTokenEntry.new,
 I64.Insts.CoreHashHash.hash,
 core.sync.atomic.Atomic,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.sync.poison.PoisonError,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 std.sync.poison.rwlock.RwLockWriteGuard,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 std.collections.hash.set.HashSet.replace,
 std.sync.poison.rwlock.RwLock.write,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher,
 std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt,
 std.sync.poison.rwlock.RwLockWriteGuard.Insts.CoreOpsDerefDerefMut.deref_mut,
 HardwareAuthToken.HardwareAuthToken.Insts.CoreCloneClone.clone,
 HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpPartialEqHardwareAuthenticatorType.eq,
 HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreHashHash.hash] -/
#guard_msgs (whitespace := lax) in
#print axioms insert_auth_token_spec

end keystore2.database.KeystoreDB

end InsertAuthToken

section FindAuthTokenEntry

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open core.ops.function renaming Fn → FnTrait

recall find_auth_token_entry_spec {F : Type}
    (inst : FnTrait F database.AuthTokenEntry Bool)
    (self : database.KeystoreDB) (p : F) (pd : database.perboot.PerbootDB)
    (tokens : database.perboot.PerbootDB → List database.AuthTokenEntry)
    (hp : AuthTokenPredicate inst)
    (hderef : arcDeref alloc.alloc.Global self.perboot = ok pd)
    (hfind : FindAuthTokenEntryContract tokens)
    (htot : ∀ x ∈ tokens pd, ∃ b, inst.call p x = ok b) :
    find_auth_token_entry inst self p ⦃ (result : Option database.AuthTokenEntry) =>
      (result = none ↔ ∀ x ∈ tokens pd, inst.call p x = ok false) ∧
      ∀ x, result = some x → x ∈ tokens pd ∧ inst.call p x = ok true ∧
        ∀ y ∈ tokens pd, inst.call p y = ok true →
          y.time_received.val ≤ x.time_received.val ⦄

/-- info: 'keystore2.database.KeystoreDB.find_auth_token_entry_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 async_task.AsyncTaskState,
 rusqlite.Connection,
 alloc.sync.Arc,
 core.sync.atomic.Atomic,
 perboot.PerbootDB.find_auth_token_entry,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms find_auth_token_entry_spec

end keystore2.database.KeystoreDB

end FindAuthTokenEntry

section LoadKeyDescriptor

namespace keystore2.database.KeystoreDB.load_key_descriptor.closure.closure.Insts
namespace CoreOpsFunctionFnOnceTupleShared0RowResultKeyDescriptorError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)

-- The extracted name repeats `closure`: the row reader is a closure inside the transaction closure.
set_option linter.dupNamespace false in
recall call_once_spec (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row) (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (h32 : ExternalsMore.I32FromSqlSpec vref fsk)
    (hcols : KeyDescriptorRowContract cell colName fsk vref row) :
    call_once () row ⦃ (result : core.result.Result KeyDesc rusqlite.error.Error) =>
      match result with
      | .Ok k => ∃ i v2, DescriptorDomainRead cell vref row i ∧
          DescriptorNamespaceRead cell vref row k.nspace ∧ cell row 2#usize = some v2 ∧
          (vref v2 = .null ∨ ∃ s, vref v2 = .text (ExternalsMore.utf8Bytes s)) ∧
          (vref v2 = .null → k.alias = none) ∧
          (∀ s, vref v2 = .text (ExternalsMore.utf8Bytes s) → k.alias = some s) ∧
          k.domain.val = i.val ∧ k.blob = none
      | .Err x => (∀ noRows, DescriptorRowGetSpec noRows → x ≠ noRows) ∧
          (((∀ v0, cell row 0#usize = some v0 → ∀ i : Std.I64, vref v0 = .integer i →
              ¬ (Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max)) ∧
            rootSql x = ErrRoot.other) ∨
          (∃ i, DescriptorDomainRead cell vref row i ∧
            (∀ v1, cell row 1#usize = some v1 → ∀ n : Std.I64, vref v1 ≠ .integer n) ∧
            rootSql x = ErrRoot.other) ∨
          (∃ i n, DescriptorDomainRead cell vref row i ∧ DescriptorNamespaceRead cell vref row n ∧
            (∀ v2, cell row 2#usize = some v2 → vref v2 ≠ .null ∧
              ∀ s, vref v2 ≠ .text (ExternalsMore.utf8Bytes s)) ∧
            ((¬ ∃ v bs, cell row 2#usize = some v ∧ vref v = .text bs) →
              rootSql x = ErrRoot.other))) ⦄

/-- info: 'keystore2.database.KeystoreDB.load_key_descriptor.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared0RowResultKeyDescriptorError.call_once_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 Usize.Insts.RusqliteRowRowIndex.idx,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value_ref.ValueRef,
 DateTime.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 Uuid.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result] -/
#guard_msgs (whitespace := lax) in
#print axioms call_once_spec

end CoreOpsFunctionFnOnceTupleShared0RowResultKeyDescriptorError
end keystore2.database.KeystoreDB.load_key_descriptor.closure.closure.Insts

namespace keystore2.database.KeystoreDB.load_key_descriptor.closure.Insts
namespace CoreOpsFunctionFnTupleShared1TransactionResultPairBoolOptionKeyDescriptorError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)
open database.KeystoreDB.load_key_descriptor.closure.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultKeyDescriptorError → descriptorRow

recall call_spec (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (hopt : OptionalSpec noRows)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteStrCtxSpec walksSql rootSql root (Option KeyDesc))
    (hfound : foundS (conn tx) descriptorSql (i64Params key_id) ≠ none)
    (hrow : ∀ row, foundS (conn tx) descriptorSql (i64Params key_id) = some (.row row) →
      descriptorRow.call_once () row ⦃ (r : core.result.Result KeyDesc rusqlite.error.Error) =>
        ∀ x, r = .Err x → walksSql x ⦄)
    (hnr : ∀ row x, foundS (conn tx) descriptorSql (i64Params key_id) = some (.row row) →
      descriptorRow.call_once () row = ok (.Err x) → DescriptorRowGetSpec noRows)
    (hfail : ∀ x, foundS (conn tx) descriptorSql (i64Params key_id) = some (.failed x) →
      x ≠ noRows ∧ walksSql x) :
    call key_id tx ⦃ (result : core.result.Result (Bool × Option KeyDesc) anyhow.Error) =>
      match result with
      | .Ok (gc, d) => gc = false ∧
          ((∃ row k, foundS (conn tx) descriptorSql (i64Params key_id) = some (.row row) ∧
            descriptorRow.call_once () row = ok (.Ok k) ∧ d = some k) ∨
          (foundS (conn tx) descriptorSql (i64Params key_id) = some .noRow ∧ d = none))
      | .Err e =>
          (∃ row x, foundS (conn tx) descriptorSql (i64Params key_id) = some (.row row) ∧
            descriptorRow.call_once () row = ok (.Err x) ∧ root e = rootSql x) ∨
          (∃ x, foundS (conn tx) descriptorSql (i64Params key_id) = some (.failed x) ∧
            root e = rootSql x) ⦄

/-- info: 'keystore2.database.KeystoreDB.load_key_descriptor.closure.Insts.CoreOpsFunctionFnTupleShared1TransactionResultPairBoolOptionKeyDescriptorError.call_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 alloc.sync.Arc,
 new,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 std.path.Path,
 std.path.PathBuf,
 std.time.SystemTime,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Tuple.Insts.RusqliteParamsParams.__bind_in,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.sync.atomic.Atomic,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 Uuid.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 core.result.Result.Insts.AnyhowContext.context,
 core.result.ResultTError.Insts.RusqliteOptionalExtension.optional,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms call_spec

end CoreOpsFunctionFnTupleShared1TransactionResultPairBoolOptionKeyDescriptorError
end keystore2.database.KeystoreDB.load_key_descriptor.closure.Insts

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.Permission (KeyDesc)
open I64.Insts renaming RusqliteTypesTo_sqlToSql → i64ToSql
open database.KeystoreDB.load_key_descriptor.closure.Insts renaming
  CoreOpsFunctionFnTupleShared1TransactionResultPairBoolOptionKeyDescriptorError → descriptorFn
open database.KeystoreDB.load_key_descriptor.closure.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultKeyDescriptorError → descriptorRow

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
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root (Option KeyDesc))
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction descriptorFn self .Deferred key_id =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result (Option KeyDesc) anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.load_key_descriptor self key_id = ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.load_key_descriptor_transaction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.time.Duration,
 database.KeyMetaData.new,
 database.KeyMetaData.store_in_db,
 database.KeystoreDB.create_key_entry_internal,
 database.KeystoreDB.insert_keyparameter_internal,
 database.KeystoreDB.load_access_tuple,
 database.KeystoreDB.new,
 database.KeystoreDB.rebind_alias,
 database.KeystoreDB.remove_key_rows,
 database.KeystoreDB.set_blob_internal,
 database.KeystoreDB.with_transaction,
 gc.Gc.notify_gc,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 std.path.Path,
 std.time.SystemTime,
 std.time.SystemTimeError,
 watchdog_helper.watchdog.watch,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
 I64.Insts.CoreHashHash.hash,
 I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.as_millis,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.time.SystemTime.UNIX_EPOCH,
 std.time.SystemTime.duration_since,
 std.time.SystemTime.now,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 database.DateTimeError.Insts.CoreFmtDebug.fmt,
 database.DateTimeError.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 core.result.Result.Insts.AnyhowContext.context,
 core.result.ResultTError.Insts.RusqliteOptionalExtension.optional,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref,
 std.collections.hash.map.HashMap.insert,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms load_key_descriptor_transaction

end Keystore2Verify.DatabaseKeystoreDb

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)
open database.KeystoreDB.load_key_descriptor.closure.Insts renaming
  CoreOpsFunctionFnTupleShared1TransactionResultPairBoolOptionKeyDescriptorError → descriptorFn

recall load_key_descriptor_spec (root : anyhow.Error → ErrRoot)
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
    (htx : with_transaction descriptorFn self .Deferred key_id
      ⦃ ((r : core.result.Result (Option KeyDesc) anyhow.Error),
          (_db1 : database.KeystoreDB)) =>
        ∀ e, r = .Err e → walks e ⦄)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root (Option KeyDesc)) :
    load_key_descriptor self key_id ⦃
        ((r1 : core.result.Result (Option KeyDesc) anyhow.Error),
          (self1 : database.KeystoreDB)) =>
      ContextOutcome root r0 r1 ∧ DbFrame self self1 ⦄

/-- info: 'keystore2.database.KeystoreDB.load_key_descriptor_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 watchdog_rs.WatchPoint,
 alloc.fmt.format,
 alloc.sync.Arc,
 core.time.Duration,
 KeyMetaData.new,
 KeyMetaData.store_in_db,
 create_key_entry_internal,
 insert_keyparameter_internal,
 load_access_tuple,
 new,
 rebind_alias,
 remove_key_rows,
 set_blob_internal,
 with_transaction,
 gc.Gc.notify_gc,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 std.path.Path,
 std.time.SystemTime,
 std.time.SystemTimeError,
 watchdog_helper.watchdog.watch,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
 I64.Insts.CoreHashHash.hash,
 I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 Usize.Insts.RusqliteRowRowIndex.idx,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.as_millis,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.time.SystemTime.UNIX_EPOCH,
 std.time.SystemTime.duration_since,
 std.time.SystemTime.now,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 DateTimeError.Insts.CoreFmtDebug.fmt,
 DateTimeError.Insts.CoreFmtDisplay.fmt,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 core.result.Result.Insts.AnyhowContext.context,
 core.result.ResultTError.Insts.RusqliteOptionalExtension.optional,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref,
 std.collections.hash.map.HashMap.insert,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms load_key_descriptor_spec

end keystore2.database.KeystoreDB

end LoadKeyDescriptor

section Pragma

namespace keystore2.database.KeystoreDB.pragma.closure.Insts
namespace CoreOpsFunctionFnOnceTupleShared0RowResultTError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open rusqlite.types.from_sql renaming FromSql → FromSqlTrait

recall call_once_spec {T : Type} (inst : FromSqlTrait T)
    (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot) (row : rusqlite.row.Row)
    (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql inst.column_result
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex inst))
    (hcr : ∀ v, cell row 0#usize = some v → inst.column_result v ⦃
      (r : core.result.Result T rusqlite.types.from_sql.FromSqlError) =>
        ∀ fe, r = .Err fe → fsk fe = .invalidType →
          ExternalsMore.Utf8Ok (colName row 0#usize) ⦄) :
    call_once inst () row ⦃ (result : core.result.Result T rusqlite.error.Error) =>
      match result with
      | .Ok x => ∃ v, cell row 0#usize = some v ∧ inst.column_result v = ok (.Ok x)
      | .Err x =>
          (cell row 0#usize = none ∧ rootSql x = ErrRoot.other) ∨
          (∃ v fe, cell row 0#usize = some v ∧ inst.column_result v = ok (.Err fe) ∧
            (fsk fe ≠ .other → rootSql x = ErrRoot.other)) ⦄

/-- info: 'keystore2.database.KeystoreDB.pragma.closure.Insts.CoreOpsFunctionFnOnceTupleShared0RowResultTError.call_once_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 Usize.Insts.RusqliteRowRowIndex.idx,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value_ref.ValueRef] -/
#guard_msgs (whitespace := lax) in
#print axioms call_once_spec

end CoreOpsFunctionFnOnceTupleShared0RowResultTError
end keystore2.database.KeystoreDB.pragma.closure.Insts

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open rusqlite.types.from_sql renaming FromSql → FromSqlTrait

recall pragma_spec (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) {T : Type} (inst : FromSqlTrait T)
    (self : database.KeystoreDB) («name» : Str) (pname : String) (sv : Str)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec) (hsd : ExternalsMore.StringDerefSpec)
    (hfmt : AllocFmtFormatSpec)
    (hnm : ExternalsMore.utf8Bytes pname = «name».val)
    (hsv : sv.val = ExternalsMore.utf8Bytes (pragmaSql pname))
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock self.conn)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteCtxSpec walksSql rootSql root T)
    (hfound : foundU self.conn sv ≠ none)
    (hrow : ∀ row, foundU self.conn sv = some (.row row) →
      pragma.closure.Insts.CoreOpsFunctionFnOnceTupleShared0RowResultTError.call_once inst ()
        row ⦃ (r : core.result.Result T rusqlite.error.Error) =>
          ∀ x, r = .Err x → walksSql x ⦄)
    (hnorow : foundU self.conn sv = some .noRow → walksSql noRows)
    (hfail : ∀ x, foundU self.conn sv = some (.failed x) → walksSql x) :
    pragma inst self «name» ⦃
        ((res : core.result.Result T anyhow.Error), (db1 : database.KeystoreDB)) =>
      db1 = self ∧
      match res with
      | .Ok v => ∃ row, foundU self.conn sv = some (.row row) ∧
          pragma.closure.Insts.CoreOpsFunctionFnOnceTupleShared0RowResultTError.call_once inst ()
            row = ok (.Ok v)
      | .Err e =>
          (∃ row x, foundU self.conn sv = some (.row row) ∧
            pragma.closure.Insts.CoreOpsFunctionFnOnceTupleShared0RowResultTError.call_once inst ()
              row = ok (.Err x) ∧
            root e = rootSql x) ∨
          (foundU self.conn sv = some .noRow ∧ root e = ErrRoot.other) ∨
          (∃ x, foundU self.conn sv = some (.failed x) ∧ root e = rootSql x) ⦄

/-- info: 'keystore2.database.KeystoreDB.pragma_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 alloc.fmt.format,
 alloc.sync.Arc,
 new,
 rusqlite.Connection.query_row,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 std.path.Path,
 std.path.PathBuf,
 std.time.SystemTime,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 I64.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreFmtDisplay.fmt,
 Tuple.Insts.RusqliteParamsParams.__bind_in,
 Usize.Insts.RusqliteRowRowIndex.idx,
 alloc.string.String.push_str,
 core.sync.atomic.Atomic,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 Uuid.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 core.result.Result.Insts.AnyhowContext.context,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms pragma_spec

end keystore2.database.KeystoreDB

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open rusqlite.types.from_sql renaming FromSql → FromSqlTrait
open database.KeystoreDB.pragma.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultTError → pragmaRow

recall pragma_row_reads_column_zero {T : Type _} (inst : FromSqlTrait T)
    (row : rusqlite.row.Row) :
    (pragmaRow inst).call_once () row =
      rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex inst row 0#usize

/-- info: 'Keystore2Verify.DatabaseKeystoreDb.pragma_row_reads_column_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 Usize.Insts.RusqliteRowRowIndex.idx,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value_ref.ValueRef] -/
#guard_msgs (whitespace := lax) in
#print axioms pragma_row_reads_column_zero

end Keystore2Verify.DatabaseKeystoreDb

end Pragma
