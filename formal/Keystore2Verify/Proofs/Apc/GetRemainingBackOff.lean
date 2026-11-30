import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.Database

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

/-- exact: `ONE_DAY` is the duration of `60 * 60 * 24 = 86400` seconds: the products do not
overflow, and the value is `Duration::from_secs 86400`. -/
theorem rate_info_one_day_eq :
    apc.RateInfo.ONE_DAY = durationFromSecs 86400#u64 := by
  sorry

/-- exact: with at most 2 failed attempts there is no back-off: the result is `None`. In the Rust
source this path returns before the clock is read. -/
theorem rate_info_get_remaining_back_off_none (self : apc.RateInfo)
    (h : self.counter.val ≤ 2) :
    apc.RateInfo.get_remaining_back_off self = ok none := by
  sorry

/-- boundary(std::time::Instant::elapsed): the statement pins the start `self.timestamp` and the
outcome `elapsed` of the clock read (one read per statement, idealisation I3); the clock is ambient
state.
conditional: with 3 to 5 failed attempts the back-off is 30 seconds. While at most 30 seconds
have elapsed since `self.timestamp`, the result is `Some d` with `d` the remaining time
(`d + elapsed` is 30 seconds; `d` is zero when exactly 30 seconds have elapsed); once more than 30
seconds have elapsed, it is `None`.
Hypotheses: the counter range; the assumptions about `Duration::from_secs` and
`Duration::checked_sub`, with the observation `dnanos` of a duration in nanoseconds; the outcome
`elapsed` of `Instant::elapsed`.
Intent: the doc comment of `RateInfo` (apc.rs:96-103: 30 seconds after the third failed attempt,
then doubling with every attempt from the sixth, saturating at 24 hours) and the comment
apc.rs:129-132 (`back_off.checked_sub(elapsed)` is the remaining back-off, or `None` once `elapsed`
exceeds it). -/
theorem rate_info_get_remaining_back_off_3_to_5 (dnanos : core.time.Duration → Nat)
    (hfs : ExternalsMore.DurationFromSecsSpec dnanos) (hcs : Database.DurationCheckedSubSpec dnanos)
    (self : apc.RateInfo) (hlo : 3 ≤ self.counter.val) (hhi : self.counter.val ≤ 5)
    (elapsed : core.time.Duration) (he : instantElapsed self.timestamp = ok elapsed) :
    (dnanos elapsed ≤ 30 * 1000000000 →
      ∃ d, apc.RateInfo.get_remaining_back_off self = ok (some d) ∧
        dnanos d + dnanos elapsed = 30 * 1000000000) ∧
    (30 * 1000000000 < dnanos elapsed → apc.RateInfo.get_remaining_back_off self = ok none) := by
  sorry

/-- boundary(std::time::Instant::elapsed): the statement pins the start `self.timestamp` and the
outcome `elapsed` of the clock read (one read per statement, idealisation I3); the clock is ambient
state.
conditional: with 6 to 16 failed attempts the back-off is 60 seconds times `2 ^ (counter - 6)`
(from 60 seconds up to 1024 minutes; the product never overflows, so the fallback to `ONE_DAY` in
the Rust source is not taken). While at most the back-off has elapsed since `self.timestamp`, the
result is `Some d` with `d` the remaining time; once more has elapsed, it is `None`.
Hypotheses: the counter range; the assumptions about `Duration::from_secs`,
`Duration::checked_mul` and `Duration::checked_sub`, with the observation `dnanos` of a duration in
nanoseconds; the outcome `elapsed` of `Instant::elapsed`.
Intent: the doc comment of `RateInfo` (apc.rs:96-103: 30 seconds after the third failed attempt,
then doubling with every attempt from the sixth, saturating at 24 hours) and the comment
apc.rs:129-132 (`back_off.checked_sub(elapsed)` is the remaining back-off, or `None` once `elapsed`
exceeds it). -/
theorem rate_info_get_remaining_back_off_6_to_16 (dnanos : core.time.Duration → Nat)
    (hfs : ExternalsMore.DurationFromSecsSpec dnanos)
    (hcm : ExternalsMore.DurationCheckedMulSpec dnanos)
    (hcs : Database.DurationCheckedSubSpec dnanos)
    (self : apc.RateInfo) (hlo : 6 ≤ self.counter.val) (hhi : self.counter.val ≤ 16)
    (elapsed : core.time.Duration) (he : instantElapsed self.timestamp = ok elapsed) :
    (dnanos elapsed ≤ 60 * 2 ^ (self.counter.val - 6) * 1000000000 →
      ∃ d, apc.RateInfo.get_remaining_back_off self = ok (some d) ∧
        dnanos d + dnanos elapsed = 60 * 2 ^ (self.counter.val - 6) * 1000000000) ∧
    (60 * 2 ^ (self.counter.val - 6) * 1000000000 < dnanos elapsed →
      apc.RateInfo.get_remaining_back_off self = ok none) := by
  sorry

/-- boundary(std::time::Instant::elapsed): the statement pins the start `self.timestamp` and the
outcome `elapsed` of the clock read (one read per statement, idealisation I3); the clock is ambient
state.
conditional: with 17 or more failed attempts the back-off is `ONE_DAY`, 86400 seconds. While at
most one day has elapsed since `self.timestamp`, the result is `Some d` with `d` the remaining
time; once more has elapsed, it is `None`.
Hypotheses: the counter range; the assumptions about `Duration::from_secs` and
`Duration::checked_sub`, with the observation `dnanos` of a duration in nanoseconds; the outcome
`elapsed` of `Instant::elapsed`.
Intent: the doc comment of `RateInfo` (apc.rs:96-103: 30 seconds after the third failed attempt,
then doubling with every attempt from the sixth, saturating at 24 hours) and the comment
apc.rs:129-132 (`back_off.checked_sub(elapsed)` is the remaining back-off, or `None` once `elapsed`
exceeds it). -/
theorem rate_info_get_remaining_back_off_17_up (dnanos : core.time.Duration → Nat)
    (hfs : ExternalsMore.DurationFromSecsSpec dnanos) (hcs : Database.DurationCheckedSubSpec dnanos)
    (self : apc.RateInfo) (hlo : 17 ≤ self.counter.val)
    (elapsed : core.time.Duration) (he : instantElapsed self.timestamp = ok elapsed) :
    (dnanos elapsed ≤ 86400 * 1000000000 →
      ∃ d, apc.RateInfo.get_remaining_back_off self = ok (some d) ∧
        dnanos d + dnanos elapsed = 86400 * 1000000000) ∧
    (86400 * 1000000000 < dnanos elapsed → apc.RateInfo.get_remaining_back_off self = ok none) := by
  sorry

end Keystore2Verify.Apc
