/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Globals.DevByUuid
import Keystore2Verify.Proofs.Globals.DevBySecLevel
import Keystore2Verify.Proofs.Globals.Devices
import Keystore2Verify.Proofs.Globals.Insert
import Keystore2Verify.Proofs.Globals.Default
import Keystore2Verify.Proofs.Globals.GetRemotelyProvisionedComponentName
import Keystore2Verify.Proofs.Globals.BootCompleted
import Keystore2Verify.Proofs.Globals.WatchForBootCompleted

/-!
# Exported statements for `Globals`

The statements of `Proofs/Globals/`, restated with `recall`.
-/

namespace keystore2.globals.DevicesMap
open Aeneas Aeneas.Std Result
open Keystore2Verify.Globals
open keystore2.database.Uuid.Insts

recall dev_by_uuid_spec {T : Type _} {β : Type} (inst : binder.FromIBinder T)
    (ents : Entries database.Uuid (Device T)) (hget : DevicesGetSpec ents)
    (issued : binder.Strong T → Prop) (ident : binder.Strong T → β)
    (weak : binder.Strong T → Nat)
    (self : DevicesMap T) (uuid : database.Uuid)
    (h_clone : ∀ dev hw, (uuid, (dev, hw)) ∈ ents self.devices_by_uuid →
      StrongCloneSpec inst issued ident weak ∧ KmHwInfoCloneSpec ∧ issued dev ∧
        weak dev ≤ 0xfffff) :
    dev_by_uuid inst self uuid ⦃ (result :
        Option (binder.Strong T × KmHwInfo × database.Uuid)) =>
      (∀ dev hw, (uuid, (dev, hw)) ∈ ents self.devices_by_uuid →
        ∃ dev', result = some (dev', hw, uuid) ∧ issued dev' ∧ ident dev' = ident dev) ∧
      ((∀ v, (uuid, v) ∉ ents self.devices_by_uuid) → result = none) ⦄

/-- info: 'keystore2.globals.DevicesMap.dev_by_uuid_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.SpIBinder,
 binder.StatusCode,
 binder.Strong,
 Array.Insts.CoreHashHash.hash,
 U8.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 binder.Strong.Insts.CoreCloneClone.clone,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyMintHardwareInfo.KeyMintHardwareInfo.Insts.CoreCloneClone.clone] -/
#guard_msgs (whitespace := lax) in
#print axioms dev_by_uuid_spec

recall dev_by_sec_level_spec {T : Type _} {β : Type} (inst : binder.FromIBinder T)
    (entsS : Entries SecLevel database.Uuid) (entsD : Entries database.Uuid (Device T))
    (hS : SecLevelGetSpec entsS) (hand : DevBySecLevelAndThenSpec inst)
    (issued : binder.Strong T → Prop) (ident : binder.Strong T → β)
    (weak : binder.Strong T → Nat)
    (self : DevicesMap T) (sec_level : SecLevel)
    (hD : ∀ uuid, (sec_level, uuid) ∈ entsS self.uuid_by_sec_level → DevicesGetSpec entsD)
    (h_clone : ∀ uuid dev hw, (sec_level, uuid) ∈ entsS self.uuid_by_sec_level →
      (uuid, (dev, hw)) ∈ entsD self.devices_by_uuid →
      StrongCloneSpec inst issued ident weak ∧ KmHwInfoCloneSpec ∧ issued dev ∧
        weak dev ≤ 0xfffff) :
    dev_by_sec_level inst self sec_level ⦃ (result :
        Option (binder.Strong T × KmHwInfo × database.Uuid)) =>
      (∀ uuid dev hw, (sec_level, uuid) ∈ entsS self.uuid_by_sec_level →
        (uuid, (dev, hw)) ∈ entsD self.devices_by_uuid →
        ∃ dev', result = some (dev', hw, uuid) ∧ issued dev' ∧ ident dev' = ident dev) ∧
      ((∀ uuid, (sec_level, uuid) ∉ entsS self.uuid_by_sec_level) → result = none) ∧
      (∀ uuid, (sec_level, uuid) ∈ entsS self.uuid_by_sec_level →
        (∀ v, (uuid, v) ∉ entsD self.devices_by_uuid) → result = none) ⦄

/-- info: 'keystore2.globals.DevicesMap.dev_by_sec_level_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.SpIBinder,
 binder.StatusCode,
 binder.Strong,
 std.path.PathBuf,
 std.time.SystemTime,
 Array.Insts.CoreHashHash.hash,
 U8.Insts.CoreHashHash.hash,
 core.option.Option.and_then,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 binder.Strong.Insts.CoreCloneClone.clone,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyMintHardwareInfo.KeyMintHardwareInfo.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpEq.assert_fields_are_eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpPartialEqSecurityLevel.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreHashHash.hash] -/
#guard_msgs (whitespace := lax) in
#print axioms dev_by_sec_level_spec

recall devices_spec {T : Type _} {β : Type} (inst : binder.FromIBinder T)
    (ents : Entries database.Uuid (Device T))
    (elems : Vals database.Uuid (Device T) → List (Device T))
    (hvals : DevicesValuesSpec ents elems) (hnext : DevicesValuesNextSpec elems)
    (hmap : DevicesMapSpec inst) (hmapnext : DevicesMapNextSpec inst)
    (issued : binder.Strong T → Prop) (ident : binder.Strong T → β)
    (weak : binder.Strong T → Nat)
    (self : DevicesMap T) (hlen : (ents self.devices_by_uuid).length ≤ Std.Usize.max)
    (hdev : ents self.devices_by_uuid ≠ [] → StrongCloneSpec inst issued ident weak)
    (hp : ∀ e ∈ ents self.devices_by_uuid, issued e.2.1)
    (hweak : ∀ e ∈ ents self.devices_by_uuid, weak e.2.1 ≤ 0xfffff) :
    devices inst self ⦃ (result : alloc.vec.Vec (binder.Strong T × SecLevel)) =>
      (∀ x ∈ result.val, issued x.1) ∧
      (result.val.map fun x => (ident x.1, x.2)).Perm
        ((ents self.devices_by_uuid).map fun e => (ident e.2.1, e.2.2.securityLevel)) ⦄

/-- info: 'keystore2.globals.DevicesMap.devices_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.SpIBinder,
 binder.StatusCode,
 binder.Strong,
 std.hash.random.RandomState,
 binder.Strong.Insts.CoreCloneClone.clone,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.Values,
 std.collections.hash.map.HashMap.values,
 core.iter.traits.iterator.Iterator.map.default,
 core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
 std.collections.hash.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next] -/
#guard_msgs (whitespace := lax) in
#print axioms devices_spec

recall insert_spec {T : Type _} (inst : binder.FromIBinder T)
    (entsD : Entries database.Uuid (Device T)) (entsS : Entries SecLevel database.Uuid)
    (hD : DevicesInsertSpec entsD) (hS : SecLevelInsertSpec entsS)
    (self : DevicesMap T) (sec_level : SecLevel) (dev : binder.Strong T) (hw_info : KmHwInfo)
    (drops : Device T → Prop)
    (hdrop : ∀ uuid old, CoreConvertFromSecurityLevel.from sec_level = ok uuid →
      (uuid, old) ∈ entsD self.devices_by_uuid → drops old) :
    insert inst self sec_level dev hw_info ⦃ (result : DevicesMap T) =>
      ∃ uuid m m', CoreConvertFromSecurityLevel.from sec_level = ok uuid ∧
        result = { devices_by_uuid := m, uuid_by_sec_level := m' } ∧
        MapUpdate entsD self.devices_by_uuid m uuid (dev, hw_info) ∧
        MapUpdate entsS self.uuid_by_sec_level m' sec_level uuid ⦄

/-- info: 'keystore2.globals.DevicesMap.insert_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.SpIBinder,
 binder.StatusCode,
 binder.Strong,
 Array.Insts.CoreHashHash.hash,
 U8.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.insert,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpEq.assert_fields_are_eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpPartialEqSecurityLevel.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreHashHash.hash] -/
#guard_msgs (whitespace := lax) in
#print axioms insert_spec

end keystore2.globals.DevicesMap

namespace keystore2.globals.DevicesMap.devices.closure.Insts
namespace CoreOpsFunctionFnMutTupleShared0PairStrongKeyMintHardwareInfoPairStrongSecurityLevel
open Aeneas Aeneas.Std Result
open Keystore2Verify.Globals

recall call_mut_spec {T : Type _} {β : Type} (inst : binder.FromIBinder T)
    (issued : binder.Strong T → Prop) (ident : binder.Strong T → β)
    (weak : binder.Strong T → Nat) (hdev : StrongCloneSpec inst issued ident weak)
    (dev : binder.Strong T) (hw_info : KmHwInfo) (hp : issued dev)
    (hweak : weak dev ≤ 0xfffff) :
    call_mut inst () (dev, hw_info) ⦃ (result :
        (binder.Strong T × SecLevel) × DevicesMap.devices.closure T) =>
      ∃ dev', result = ((dev', hw_info.securityLevel), ()) ∧
        issued dev' ∧ ident dev' = ident dev ⦄

/-- info: 'keystore2.globals.DevicesMap.devices.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStrongKeyMintHardwareInfoPairStrongSecurityLevel.call_mut_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.SpIBinder,
 binder.StatusCode,
 binder.Strong,
 binder.Strong.Insts.CoreCloneClone.clone] -/
#guard_msgs (whitespace := lax) in
#print axioms call_mut_spec

end CoreOpsFunctionFnMutTupleShared0PairStrongKeyMintHardwareInfoPairStrongSecurityLevel
end keystore2.globals.DevicesMap.devices.closure.Insts

namespace keystore2.globals.DevicesMap.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Globals

recall default_spec {T : Type _} (inst : binder.FromIBinder T)
    (entsD : Entries database.Uuid (Device T)) (entsS : Entries SecLevel database.Uuid)
    (hD : HashMapNewEmptySpec database.Uuid (Device T) entsD)
    (hS : HashMapDefaultEmptySpec SecLevel database.Uuid entsS)
    (hseed : ExternalsMore.HasherSeeded) :
    default inst ⦃ (result : DevicesMap T) =>
      entsD result.devices_by_uuid = [] ∧ entsS result.uuid_by_sec_level = [] ⦄

/-- info: 'keystore2.globals.DevicesMap.Insts.CoreDefaultDefault.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.SpIBinder,
 binder.StatusCode,
 binder.Strong,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMapKVRandomStateGlobal.new,
 std.hash.random.RandomState.Insts.CoreDefaultDefault.default,
 std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] -/
#guard_msgs (whitespace := lax) in
#print axioms default_spec

end keystore2.globals.DevicesMap.Insts.CoreDefaultDefault

namespace keystore2.globals
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Globals
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open keystore2.rustutils.android.system_properties
open core.sync.atomic
open core.sync.atomic.private

recall get_remotely_provisioned_component_name_spec (root : anyhow.Error → ErrRoot)
    (security_level : SecLevel)
    (h_name : ∀ n, rpcInstanceName security_level = some n →
      ExternalsMore.StrToOwnedSpec ∧ ExternalsMore.StringPushStrSpec ∧
        ExternalsMore.StringDerefSpec)
    (h_decl : ∀ n, rpcInstanceName security_level = some n →
      ∀ s1 : Str, s1.val = ExternalsMore.utf8Bytes n → binder.is_declared s1 ⦃ fun _ => True ⦄)
    (h_found : ∀ n, rpcInstanceName security_level = some n →
      ∀ (s1 : Str) b, s1.val = ExternalsMore.utf8Bytes n → binder.is_declared s1 = ok (.Ok b) →
      ErrorCode.ErrorCode.HARDWARE_TYPE_UNAVAILABLE ⦃ fun _ => True ⦄ ∧ AllocFmtFormatSpec ∧
        KsCtxSpec root String)
    (h_status : ∀ n, rpcInstanceName security_level = some n →
      ∀ (s1 : Str) st, s1.val = ExternalsMore.utf8Bytes n →
      binder.is_declared s1 = ok (.Err st) → StatusCodeFromSpec root)
    (h_other : rpcInstanceName security_level = none →
      ErrorCode.ErrorCode.HARDWARE_TYPE_UNAVAILABLE ⦃ fun _ => True ⦄ ∧ AllocFmtFormatSpec ∧
        KsCtxSpec root String) :
    get_remotely_provisioned_component_name security_level ⦃ (result :
        core.result.Result String anyhow.Error) =>
      match result with
      | .Ok n => ∃ s1 : Str, rpcInstanceName security_level = some n ∧
          s1.val = ExternalsMore.utf8Bytes n ∧ binder.is_declared s1 = ok (.Ok true)
      | .Err e =>
          ((rpcInstanceName security_level = none ∨
            ∃ (n : String) (s1 : Str), rpcInstanceName security_level = some n ∧
              s1.val = ExternalsMore.utf8Bytes n ∧ binder.is_declared s1 = ok (.Ok false)) ∧
            ∃ ec, ErrorCode.ErrorCode.HARDWARE_TYPE_UNAVAILABLE = ok ec ∧ KmRoot root ec e) ∨
          (∃ (n : String) (s1 : Str) (st : binder.StatusCode),
            rpcInstanceName security_level = some n ∧ s1.val = ExternalsMore.utf8Bytes n ∧
            binder.is_declared s1 = ok (.Err st) ∧ root e = ErrRoot.other) ⦄

/-- info: 'keystore2.globals.get_remotely_provisioned_component_name_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 binder.is_declared,
 alloc.fmt.format,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.string.String.push_str,
 anyhow.Error.Insts.CoreConvertFrom.from,
 binder.StatusCode.Insts.CoreFmtDebug.fmt,
 binder.StatusCode.Insts.CoreFmtDisplay.fmt,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_hardware_security_rkp.aidl.android.hardware.security.keymint.IRemotelyProvisionedComponent.BpRemotelyProvisionedComponent,
 ErrorCode.ErrorCode.HARDWARE_TYPE_UNAVAILABLE,
 SecurityLevel.SecurityLevel.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms get_remotely_provisioned_component_name_spec

recall boot_completed_spec (obs : BootFlagObs) (s : BootFlagState)
    (hflag : BootFlagContract obs s)
    (a : Atomic Bool (Align1 Std.U8))
    (b : Bool) (hstatic : BOOT_COMPLETED = ok a)
    (hload : AtomicBoolAlign1U8.load a Ordering.Acquire = ok b) :
    boot_completed ⦃ (result : Bool) =>
      result = b ∧ b = obs.loadVal s Ordering.Acquire ∧ b = s.value ⦄

/-- info: 'keystore2.globals.boot_completed_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 await_boot_completed,
 Atomic,
 AtomicBoolAlign1U8.load,
 AtomicBoolAlign1U8.new,
 Align1] -/
#guard_msgs (whitespace := lax) in
#print axioms boot_completed_spec

recall watch_for_boot_completed_spec (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx1 : WatcherCtxSpec root PropertyWatcher)
    (h_new : PropertyWatcher.new (toStr "sys.boot_completed") ⦃ fun _ => True ⦄)
    (h_wait : ∀ w, PropertyWatcher.new (toStr "sys.boot_completed") = ok (.Ok w) →
      PropertyWatcher.wait_for_value w (toStr "1") none ⦃ fun _ => True ⦄ ∧
        WatcherCtxSpec root Unit) :
    watch_for_boot_completed ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok _ => ∃ w w', PropertyWatcher.new (toStr "sys.boot_completed") = ok (.Ok w) ∧
          PropertyWatcher.wait_for_value w (toStr "1") none = ok (.Ok (), w')
      | .Err e => root e = ErrRoot.other ∧
          ((∃ x, PropertyWatcher.new (toStr "sys.boot_completed") = ok (.Err x)) ∨
            ∃ w w' x, PropertyWatcher.new (toStr "sys.boot_completed") = ok (.Ok w) ∧
              PropertyWatcher.wait_for_value w (toStr "1") none = ok (.Err x, w')) ⦄

/-- info: 'keystore2.globals.watch_for_boot_completed_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 alloc.fmt.format,
 core.time.Duration,
 core.fmt.Arguments.from_str_nonconst,
 PropertyWatcher,
 PropertyWatcher.new,
 PropertyWatcher.wait_for_value,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 PropertyWatcherError.Insts.CoreFmtDebug.fmt,
 PropertyWatcherError.Insts.CoreFmtDisplay.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms watch_for_boot_completed_spec

end keystore2.globals

namespace Keystore2Verify.Globals
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals

open globals.DevicesMap.dev_by_sec_level.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0UuidOptionTupleStrongKeyMintHardwareInfoUuid → bySecLevelFnOnce
in
recall DevicesMap_dev_by_sec_level_closure {T : Type _} (inst : binder.FromIBinder T)
    (self : globals.DevicesMap T) (uuid : database.Uuid) :
    (bySecLevelFnOnce inst).call_once self uuid = globals.DevicesMap.dev_by_uuid inst self uuid

/-- info: 'Keystore2Verify.Globals.DevicesMap_dev_by_sec_level_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.SpIBinder,
 binder.StatusCode,
 binder.Strong,
 Array.Insts.CoreHashHash.hash,
 U8.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 binder.Strong.Insts.CoreCloneClone.clone,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyMintHardwareInfo.KeyMintHardwareInfo.Insts.CoreCloneClone.clone] -/
#guard_msgs (whitespace := lax) in
#print axioms DevicesMap_dev_by_sec_level_closure

end Keystore2Verify.Globals
