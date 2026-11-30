import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Specs.Defs.Database

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open std.time
open core.time

/-! The given time is a date in milliseconds since the epoch, a signed `i64` (`dateTime` of
`KeyParameterValue`, KeyParameterValue.aidl:51): a date before 1970 is negative. The statements
compare the clock reading with the given time as a signed integer (`given_time.val`). -/

/-- boundary(SystemTime::now): the statement pins the clock reading `st` (one read, idealisation
I3).
conditional: if the clock reads a time at or after the epoch and the flag is set,
`is_given_time_passed` returns whether the whole milliseconds since the epoch
(`nanos st / 1000000`) are at least the given time, a signed number of milliseconds (a date before
1970 has passed). Hypotheses: the clock returns `st`, with `0 ≤ nanos st`; the assumptions about
`SystemTime::UNIX_EPOCH`, `duration_since` and `Duration::as_millis` (`Database.UnixEpochSpec`,
`Database.DurationSinceSpec`, `Database.DurationAsMillisSpec`) for the views `nanos` and `dnanos`.
open: verification of this intended behaviour is incomplete
Intent: the doc comment enforcements.rs:664-665 (whether the time now since the epoch is greater
than, or equal to when the flag is set, the given time in milliseconds) and the callers
enforcements.rs:508-527 (`ACTIVE_DATETIME`, inclusive: a key is not yet valid before its signed
activation date). -/
theorem is_given_time_passed_inclusive (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos) (hms : Database.DurationAsMillisSpec dnanos)
    (given_time : Std.I64) (st : SystemTime) (hnow : SystemTime.now = ok st) (h0 : 0 ≤ nanos st) :
    enforcements.Enforcements.is_given_time_passed given_time true
      = ok (decide (nanos st / 1000000 ≥ given_time.val)) := by
  sorry

/-- boundary(SystemTime::now): the statement pins the clock reading `st` (one read, idealisation
I3).
conditional: if the clock reads a time at or after the epoch and the flag is clear,
`is_given_time_passed` returns whether the whole milliseconds since the epoch
(`nanos st / 1000000`) are greater than the given time, a signed number of milliseconds (a date
before 1970 has passed). Hypotheses: those of `is_given_time_passed_inclusive`.
open: verification of this intended behaviour is incomplete
Intent: the doc comment enforcements.rs:664-665 and the callers enforcements.rs:508-527
(`ORIGINATION_EXPIRE_DATETIME` and `USAGE_EXPIRE_DATETIME`, exclusive: a key whose signed expiry
date has passed is expired). -/
theorem is_given_time_passed_exclusive (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos) (hms : Database.DurationAsMillisSpec dnanos)
    (given_time : Std.I64) (st : SystemTime) (hnow : SystemTime.now = ok st) (h0 : 0 ≤ nanos st) :
    enforcements.Enforcements.is_given_time_passed given_time false
      = ok (decide (nanos st / 1000000 > given_time.val)) := by
  sorry

/-- conditional: if the clock is before the epoch, `is_given_time_passed` returns `false`, for both
values of the flag. In the Rust source this path returns before `as_millis` is called. Hypotheses:
the outcomes of `SystemTime::now` (it returns `st`), of `SystemTime::UNIX_EPOCH` (it returns `ep`)
and of `duration_since` on them (it returns `Err e`). -/
theorem is_given_time_passed_before_epoch (given_time : Std.I64) (inclusive : Bool)
    (st ep : SystemTime) (e : SystemTimeError)
    (hnow : SystemTime.now = ok st) (hep : SystemTime.UNIX_EPOCH = ok ep)
    (hdur : SystemTime.duration_since st ep = ok (.Err e)) :
    enforcements.Enforcements.is_given_time_passed given_time inclusive = ok false := by
  sorry
