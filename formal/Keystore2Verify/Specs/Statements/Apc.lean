import Keystore2Verify.Proofs.Apc.Error
import Keystore2Verify.Proofs.Apc.GetRemainingBackOff
import Keystore2Verify.Proofs.Apc.ApcStateNew
import Keystore2Verify.Proofs.Apc.IsSupported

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

recall apc_error_sys_ok (h : ExternalsMore.ApcResponseCodesSpec) :
    apc.Error.sys = ok (apc.Error.Rc 5#i32)

recall apc_error_pending_ok (h : ExternalsMore.ApcResponseCodesSpec) :
    apc.Error.pending = ok (apc.Error.Rc 3#i32)

recall apc_error_ignored_ok (h : ExternalsMore.ApcResponseCodesSpec) :
    apc.Error.ignored = ok (apc.Error.Rc 4#i32)

recall apc_error_unimplemented_ok (h : ExternalsMore.ApcResponseCodesSpec) :
    apc.Error.unimplemented = ok (apc.Error.Rc 6#i32)

recall rate_info_one_day_eq :
    apc.RateInfo.ONE_DAY = durationFromSecs 86400#u64

recall rate_info_get_remaining_back_off_none (self : apc.RateInfo)
    (h : self.counter.val ≤ 2) :
    apc.RateInfo.get_remaining_back_off self = ok none

recall rate_info_get_remaining_back_off_3_to_5 (dnanos : core.time.Duration → Nat)
    (hfs : ExternalsMore.DurationFromSecsSpec dnanos) (hcs : Database.DurationCheckedSubSpec dnanos)
    (self : apc.RateInfo) (hlo : 3 ≤ self.counter.val) (hhi : self.counter.val ≤ 5)
    (elapsed : core.time.Duration) (he : instantElapsed self.timestamp = ok elapsed) :
    (dnanos elapsed ≤ 30 * 1000000000 →
      ∃ d, apc.RateInfo.get_remaining_back_off self = ok (some d) ∧
        dnanos d + dnanos elapsed = 30 * 1000000000) ∧
    (30 * 1000000000 < dnanos elapsed → apc.RateInfo.get_remaining_back_off self = ok none)

recall rate_info_get_remaining_back_off_6_to_16 (dnanos : core.time.Duration → Nat)
    (hfs : ExternalsMore.DurationFromSecsSpec dnanos)
    (hcm : ExternalsMore.DurationCheckedMulSpec dnanos)
    (hcs : Database.DurationCheckedSubSpec dnanos)
    (self : apc.RateInfo) (hlo : 6 ≤ self.counter.val) (hhi : self.counter.val ≤ 16)
    (elapsed : core.time.Duration) (he : instantElapsed self.timestamp = ok elapsed) :
    (dnanos elapsed ≤ 60 * 2 ^ (self.counter.val - 6) * 1000000000 →
      ∃ d, apc.RateInfo.get_remaining_back_off self = ok (some d) ∧
        dnanos d + dnanos elapsed = 60 * 2 ^ (self.counter.val - 6) * 1000000000) ∧
    (60 * 2 ^ (self.counter.val - 6) * 1000000000 < dnanos elapsed →
      apc.RateInfo.get_remaining_back_off self = ok none)

recall rate_info_get_remaining_back_off_17_up (dnanos : core.time.Duration → Nat)
    (hfs : ExternalsMore.DurationFromSecsSpec dnanos) (hcs : Database.DurationCheckedSubSpec dnanos)
    (self : apc.RateInfo) (hlo : 17 ≤ self.counter.val)
    (elapsed : core.time.Duration) (he : instantElapsed self.timestamp = ok elapsed) :
    (dnanos elapsed ≤ 86400 * 1000000000 →
      ∃ d, apc.RateInfo.get_remaining_back_off self = ok (some d) ∧
        dnanos d + dnanos elapsed = 86400 * 1000000000) ∧
    (86400 * 1000000000 < dnanos elapsed → apc.RateInfo.get_remaining_back_off self = ok none)

recall apc_state_new_ok
    (sender : Sender (alloc.vec.Vec Std.U8))
    (ents : HashMap utils.AppUid apc.RateInfo RandomState alloc.alloc.Global →
      List (utils.AppUid × apc.RateInfo))
    (hdef : Globals.HashMapDefaultEmptySpec utils.AppUid apc.RateInfo ents)
    (hseed : ExternalsMore.HasherSeeded) :
    ∃ hm, apc.ApcState.new sender =
      ok { session := none, rate_limiting := hm, confirmation_token_sender := sender } ∧
      ents hm = []

recall apc_state_new_fail
    (sender : Sender (alloc.vec.Vec Std.U8)) (x : Error)
    (h : hashMapDefault utils.AppUid apc.RateInfo
      randomStateDefault = fail x) :
    apc.ApcState.new sender = fail x

recall apc_manager_is_supported_ok (o : Option keystore2_apc_compat.ApcHal)
    (h : keystore2_apc_compat.ApcHal.try_get_service = ok o) :
    ∃ b, apc.ApcManager.is_supported = ok (.Ok b) ∧ (b = true ↔ o ≠ none)

recall apc_manager_is_supported_fail (x : Error)
    (h : keystore2_apc_compat.ApcHal.try_get_service = fail x) :
    apc.ApcManager.is_supported = fail x

end Keystore2Verify.Apc
