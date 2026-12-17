/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.RawDevice.KeyMintDevice

/-!
# Exported statements for `RawDevice`

The statements of `Proofs/RawDevice/`, restated with `recall`.
-/

namespace keystore2.raw_device.KeyMintDevice.lookup_from_desc.closure.Insts
namespace CoreOpsFunctionFnOncePairShared0KeyDescriptorOptionKeyPermSetResultTupleError
open Aeneas Aeneas.Std Result
open android_system_keystore2.aidl.android.system.keystore2

recall call_once_spec (c : raw_device.KeyMintDevice.lookup_from_desc.closure)
    (key : KeyDescriptor.KeyDescriptor) (grants : Option permission.KeyPermSet) :
    call_once c (key, grants) ⦃ (result : core.result.Result Unit anyhow.Error) =>
      result = .Ok () ⦄

/-- info: 'keystore2.raw_device.KeyMintDevice.lookup_from_desc.closure.Insts.CoreOpsFunctionFnOncePairShared0KeyDescriptorOptionKeyPermSetResultTupleError.call_once_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error] -/
#guard_msgs (whitespace := lax) in
#print axioms call_once_spec

end CoreOpsFunctionFnOncePairShared0KeyDescriptorOptionKeyPermSetResultTupleError
end keystore2.raw_device.KeyMintDevice.lookup_from_desc.closure.Insts

namespace keystore2.raw_device.KeyMintDevice
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.SpecStyle
open android_system_keystore2.aidl.android.system.keystore2
open lookup_from_desc.closure.Insts
  renaming CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError → lookupCheck
open database.KeystoreDB renaming load_key_entry → loadKeyEntry

recall internal_descriptor_spec (h : ExternalsMore.DomainAppAidKeystoreSpec) («alias» : String) :
    internal_descriptor «alias» ⦃ (result : KeyDescriptor.KeyDescriptor) =>
      result =
        { domain := 0#i32, nspace := 1017#i64, «alias» := some «alias», blob := none } ⦄

/-- info: 'keystore2.raw_device.KeyMintDevice.internal_descriptor_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rustutils.android.users.AID_KEYSTORE,
 Domain.Domain.APP] -/
#guard_msgs (whitespace := lax) in
#print axioms internal_descriptor_spec

recall lookup_from_desc_spec (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (db : database.KeystoreDB) (key_desc : KeyDescriptor.KeyDescriptor)
    (key_type : database.KeyType) (k : Std.U32)
    (hk : rustutils.android.users.AID_KEYSTORE = ok k)
    (hload : loadKeyEntry lookupCheck db key_desc key_type database.KeyEntryLoadBits.KM
      (UScalar.hcast .I64 k) () ⦃ (r, _) => StringCtxKeeps root r ⦄) :
    lookup_from_desc db key_desc key_type ⦃
        ((res : core.result.Result (database.KeyIdGuard × database.KeyEntry) anyhow.Error),
         (db1 : database.KeystoreDB)) =>
      match res with
      | .Ok v =>
          loadKeyEntry lookupCheck db key_desc key_type database.KeyEntryLoadBits.KM
            (UScalar.hcast .I64 k) () = ok (.Ok v, db1)
      | .Err e => ∃ x,
          loadKeyEntry lookupCheck db key_desc key_type database.KeyEntryLoadBits.KM
            (UScalar.hcast .I64 k) () = ok (.Err x, db1) ∧
          WithStringContext (database.KeyIdGuard × database.KeyEntry) x e ∧
          root e = root x ⦄

/-- info: 'keystore2.raw_device.KeyMintDevice.lookup_from_desc_spec' depends on axioms: [propext,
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
 database.KeystoreDB.is_locked_error,
 database.KeystoreDB.load_key_entry_internal,
 watchdog_helper.watchdog.watch,
 core.fmt.Arguments.from_str_nonconst,
 core.sync.atomic.Atomic,
 core.time.Duration.from_micros,
 rustutils.android.users.AID_KEYSTORE,
 std.hash.random.RandomState,
 std.thread.functions.sleep,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.sync.atomic.private.Align1,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.result.Result.Insts.AnyhowContext.context] -/
#guard_msgs (whitespace := lax) in
#print axioms lookup_from_desc_spec

end keystore2.raw_device.KeyMintDevice
