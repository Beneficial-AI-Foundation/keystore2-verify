/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Apc.Error
import Keystore2Verify.Proofs.Apc.GetRemainingBackOff
import Keystore2Verify.Proofs.Apc.ApcStateNew
import Keystore2Verify.Proofs.Apc.IsSupported

/-!
# Exported statements for `Apc`

The statements of `Proofs/Apc/`, restated with `recall`.
-/

namespace keystore2.apc.Error
open Aeneas Aeneas.Std Result
open Keystore2Verify

recall sys_spec (h : ExternalsMore.ApcResponseCodesSpec) :
    sys ⦃ (result : apc.Error) => result = apc.Error.Rc 5#i32 ⦄

/-- info: 'keystore2.apc.Error.sys_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 android_security_apc.aidl.android.security.apc.ResponseCode.ResponseCode.IGNORED,
 android_security_apc.aidl.android.security.apc.ResponseCode.ResponseCode.OPERATION_PENDING,
 android_security_apc.aidl.android.security.apc.ResponseCode.ResponseCode.SYSTEM_ERROR,
 android_security_apc.aidl.android.security.apc.ResponseCode.ResponseCode.UNIMPLEMENTED] -/
#guard_msgs (whitespace := lax) in
#print axioms sys_spec

recall pending_spec (h : ExternalsMore.ApcResponseCodesSpec) :
    pending ⦃ (result : apc.Error) => result = apc.Error.Rc 3#i32 ⦄

/-- info: 'keystore2.apc.Error.pending_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 android_security_apc.aidl.android.security.apc.ResponseCode.ResponseCode.IGNORED,
 android_security_apc.aidl.android.security.apc.ResponseCode.ResponseCode.OPERATION_PENDING,
 android_security_apc.aidl.android.security.apc.ResponseCode.ResponseCode.SYSTEM_ERROR,
 android_security_apc.aidl.android.security.apc.ResponseCode.ResponseCode.UNIMPLEMENTED] -/
#guard_msgs (whitespace := lax) in
#print axioms pending_spec

recall ignored_spec (h : ExternalsMore.ApcResponseCodesSpec) :
    ignored ⦃ (result : apc.Error) => result = apc.Error.Rc 4#i32 ⦄

/-- info: 'keystore2.apc.Error.ignored_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 android_security_apc.aidl.android.security.apc.ResponseCode.ResponseCode.IGNORED,
 android_security_apc.aidl.android.security.apc.ResponseCode.ResponseCode.OPERATION_PENDING,
 android_security_apc.aidl.android.security.apc.ResponseCode.ResponseCode.SYSTEM_ERROR,
 android_security_apc.aidl.android.security.apc.ResponseCode.ResponseCode.UNIMPLEMENTED] -/
#guard_msgs (whitespace := lax) in
#print axioms ignored_spec

recall unimplemented_spec (h : ExternalsMore.ApcResponseCodesSpec) :
    unimplemented ⦃ (result : apc.Error) => result = apc.Error.Rc 6#i32 ⦄

/-- info: 'keystore2.apc.Error.unimplemented_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 android_security_apc.aidl.android.security.apc.ResponseCode.ResponseCode.IGNORED,
 android_security_apc.aidl.android.security.apc.ResponseCode.ResponseCode.OPERATION_PENDING,
 android_security_apc.aidl.android.security.apc.ResponseCode.ResponseCode.SYSTEM_ERROR,
 android_security_apc.aidl.android.security.apc.ResponseCode.ResponseCode.UNIMPLEMENTED] -/
#guard_msgs (whitespace := lax) in
#print axioms unimplemented_spec

end keystore2.apc.Error

namespace keystore2.apc.RateInfo
open Aeneas Aeneas.Std Result
open Keystore2Verify

recall get_remaining_back_off_spec (dnanos : core.time.Duration → Nat) (self : RateInfo)
    (hfs : 3 ≤ self.counter.val → ExternalsMore.DurationFromSecsSpec dnanos)
    (hcm : 6 ≤ self.counter.val → self.counter.val ≤ 16 →
      ExternalsMore.DurationCheckedMulSpec dnanos)
    (hcs : 3 ≤ self.counter.val → Database.DurationCheckedSubSpec dnanos)
    (he : 3 ≤ self.counter.val → std.time.Instant.elapsed self.timestamp ⦃ fun _ => True ⦄) :
    get_remaining_back_off self ⦃ (result : Option core.time.Duration) =>
      (self.counter.val ≤ 2 → result = none) ∧
      (3 ≤ self.counter.val → ∃ elapsed,
        std.time.Instant.elapsed self.timestamp = ok elapsed ∧
        let back_off :=
          if self.counter.val ≤ 5 then 30
          else if self.counter.val ≤ 16 then 60 * 2 ^ (self.counter.val - 6)
          else 86400
        (dnanos elapsed ≤ back_off * 1000000000 →
          ∃ d, result = some d ∧ dnanos d + dnanos elapsed = back_off * 1000000000) ∧
        (back_off * 1000000000 < dnanos elapsed → result = none)) ⦄

/-- info: 'keystore2.apc.RateInfo.get_remaining_back_off_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.time.Duration,
 std.time.Instant,
 core.time.Duration.checked_mul,
 core.time.Duration.checked_sub,
 core.time.Duration.from_secs,
 std.time.Instant.elapsed] -/
#guard_msgs (whitespace := lax) in
#print axioms get_remaining_back_off_spec

end keystore2.apc.RateInfo

namespace keystore2.apc.ApcState
open Aeneas Aeneas.Std Result
open Keystore2Verify

recall new_spec
    (confirmation_token_sender : std.sync.mpsc.Sender (alloc.vec.Vec Std.U8))
    (ents : std.collections.hash.map.HashMap utils.AppUid RateInfo std.hash.random.RandomState
      alloc.alloc.Global → List (utils.AppUid × RateInfo))
    (hdef : Globals.HashMapDefaultEmptySpec utils.AppUid RateInfo ents)
    (hseed : ExternalsMore.HasherSeeded) :
    new confirmation_token_sender ⦃ (result : ApcState) =>
      ∃ hm,
        result = { session := none, rate_limiting := hm,
                   confirmation_token_sender := confirmation_token_sender } ∧
        ents hm = [] ⦄

/-- info: 'keystore2.apc.ApcState.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.SpIBinder,
 keystore2_apc_compat.ApcHal,
 alloc.sync.Arc,
 std.time.Instant,
 std.hash.random.RandomState,
 std.sync.mpsc.Sender,
 std.collections.hash.map.HashMap,
 std.hash.random.RandomState.Insts.CoreDefaultDefault.default,
 std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] -/
#guard_msgs (whitespace := lax) in
#print axioms new_spec

end keystore2.apc.ApcState

namespace keystore2.apc.ApcManager
open Aeneas Aeneas.Std Result

recall is_supported_spec (o : Option keystore2_apc_compat.ApcHal)
    (h : keystore2_apc_compat.ApcHal.try_get_service = ok o) :
    is_supported ⦃ (result : core.result.Result Bool anyhow.Error) =>
      ∃ b, result = .Ok b ∧ (b = true ↔ o ≠ none) ⦄

/-- info: 'keystore2.apc.ApcManager.is_supported_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 keystore2_apc_compat.ApcHal,
 keystore2_apc_compat.ApcHal.try_get_service] -/
#guard_msgs (whitespace := lax) in
#print axioms is_supported_spec

end keystore2.apc.ApcManager

namespace Keystore2Verify.Apc
open Aeneas Aeneas.Std Result keystore2
open keystore2.android_security_apc.aidl.android.security.apc
open keystore2.std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault
  renaming default → hashMapDefault
open keystore2.core.time.Duration
  renaming from_secs → durationFromSecs, checked_sub → durationCheckedSub,
    checked_mul → durationCheckedMul
open keystore2.std.time.Instant renaming elapsed → instantElapsed
open Aeneas.Std.core.option.Option renaming unwrap_or → optionUnwrapOr
open keystore2.std.sync.mpsc (Sender)
open keystore2.std.collections.hash.map (HashMap)
open keystore2.std.hash.random (RandomState)
open keystore2.std.hash.random.RandomState.Insts renaming CoreDefaultDefault → randomStateDefault

recall rate_info_one_day_eq :
    apc.RateInfo.ONE_DAY = durationFromSecs 86400#u64

/-- info: 'Keystore2Verify.Apc.rate_info_one_day_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.time.Duration,
 core.time.Duration.from_secs] -/
#guard_msgs (whitespace := lax) in
#print axioms rate_info_one_day_eq

end Keystore2Verify.Apc
