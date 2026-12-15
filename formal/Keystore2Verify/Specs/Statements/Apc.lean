import Keystore2Verify.Proofs.Apc.Error
import Keystore2Verify.Proofs.Apc.GetRemainingBackOff
import Keystore2Verify.Proofs.Apc.ApcStateNew
import Keystore2Verify.Proofs.Apc.IsSupported

namespace keystore2.apc.Error
open Aeneas Aeneas.Std Result
open Keystore2Verify

recall sys_spec (h : ExternalsMore.ApcResponseCodesSpec) :
    sys ⦃ (result : apc.Error) => result = apc.Error.Rc 5#i32 ⦄

recall pending_spec (h : ExternalsMore.ApcResponseCodesSpec) :
    pending ⦃ (result : apc.Error) => result = apc.Error.Rc 3#i32 ⦄

recall ignored_spec (h : ExternalsMore.ApcResponseCodesSpec) :
    ignored ⦃ (result : apc.Error) => result = apc.Error.Rc 4#i32 ⦄

recall unimplemented_spec (h : ExternalsMore.ApcResponseCodesSpec) :
    unimplemented ⦃ (result : apc.Error) => result = apc.Error.Rc 6#i32 ⦄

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

end keystore2.apc.ApcState

namespace keystore2.apc.ApcManager
open Aeneas Aeneas.Std Result

recall is_supported_spec (o : Option keystore2_apc_compat.ApcHal)
    (h : keystore2_apc_compat.ApcHal.try_get_service = ok o) :
    is_supported ⦃ (result : core.result.Result Bool anyhow.Error) =>
      ∃ b, result = .Ok b ∧ (b = true ↔ o ≠ none) ⦄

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

recall apc_state_new_fail
    (sender : Sender (alloc.vec.Vec Std.U8)) (x : Error)
    (h : hashMapDefault utils.AppUid apc.RateInfo
      randomStateDefault = fail x) :
    apc.ApcState.new sender = fail x

end Keystore2Verify.Apc
