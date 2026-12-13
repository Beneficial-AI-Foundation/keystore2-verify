import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.Database

/-!
# Spec theorems for `keystore2::apc::{keystore2::apc::RateInfo}`

`RateInfo::ONE_DAY` is 86400 seconds. `RateInfo::get_remaining_back_off` returns `None` with at
most 2 failed attempts, and otherwise the time left of a back-off of 30 seconds (3 to 5 failed
attempts), 60 seconds times `2 ^ (counter - 6)` (6 to 16) or one day (17 or more), or `None` when
elapsed time exceeds the back-off.

Source: "keystore2/src/apc.rs"
-/

namespace keystore2.apc.RateInfo
open Aeneas Aeneas.Std Result
open Keystore2Verify

/-- **Spec theorem for
`keystore2::apc::{keystore2::apc::RateInfo}::get_remaining_back_off`**

boundary(std::time::Instant::elapsed): the statement pins the start `self.timestamp` and the
outcome `elapsed` of the clock read (one read per statement, idealisation I3); the clock is ambient
state.
conditional: with at most 2 failed attempts there is no back-off: the result is `None`. In the Rust
source this path returns before the clock is read. With 3 or more failed attempts the back-off
`back_off`, in seconds, is 30 (3 to 5 failed attempts), 60 times `2 ^ (counter - 6)` (6 to 16: from
60 seconds up to 1024 minutes; the product never overflows, so the fallback to `ONE_DAY` in the
Rust source is not taken) or `ONE_DAY`, 86400 (17 or more). While at most the back-off has elapsed
since `self.timestamp`, the result is `Some d` with `d` the remaining time (`d + elapsed` is the
back-off; `d` is zero when exactly the back-off has elapsed); once more has elapsed, it is `None`.
Hypotheses, only on the path with 3 or more failed attempts: the assumptions about
`Duration::from_secs` and `Duration::checked_sub`, with the observation `dnanos` of a duration in
nanoseconds, and that the clock read `Instant::elapsed` returns; only with 6 to 16 failed attempts:
the assumption about `Duration::checked_mul`. The path with at most 2 failed attempts calls none of
them.
Intent: the doc comment of `RateInfo` (apc.rs:96-103: 30 seconds after the third failed attempt,
then doubling with every attempt from the sixth, saturating at 24 hours) and the comment
apc.rs:129-132 (`back_off.checked_sub(elapsed)` is the remaining back-off, or `None` once `elapsed`
exceeds it). -/
@[step]
theorem get_remaining_back_off_spec (dnanos : core.time.Duration → Nat) (self : RateInfo)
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
        (back_off * 1000000000 < dnanos elapsed → result = none)) ⦄ := by
  sorry

end keystore2.apc.RateInfo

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

end Keystore2Verify.Apc
