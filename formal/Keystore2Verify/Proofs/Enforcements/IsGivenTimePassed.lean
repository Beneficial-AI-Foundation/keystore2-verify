import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Specs.Defs.Database

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open std.time
open core.time

/-! The cast `IScalar.hcast .U128 given_time` is Rust's `given_time as u128`: a negative time
becomes `2^128` plus the time, so it is larger than every clock reading. -/

/-- boundary(SystemTime::now): the statement pins the clock reading `st` (one read, idealisation
I3).
conditional: if the clock reads a time at or after the epoch and the flag is set,
`is_given_time_passed` returns whether the whole milliseconds since the epoch
(`nanos st / 1000000`) are at least the given time read as a `u128`. Hypotheses: the clock returns
`st`, with `0 ≤ nanos st`; the assumptions about `SystemTime::UNIX_EPOCH`, `duration_since` and
`Duration::as_millis` (`Database.UnixEpochSpec`, `Database.DurationSinceSpec`,
`Database.DurationAsMillisSpec`) for the views `nanos` and `dnanos`.
Intent: the doc comment enforcements.rs:664-665 (whether the time now since the epoch is greater
than, or equal to when the flag is set, the given time in milliseconds) and the caller
enforcements.rs:509 (`ACTIVE_DATETIME`, inclusive). -/
theorem is_given_time_passed_inclusive (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos) (hms : Database.DurationAsMillisSpec dnanos)
    (given_time : Std.I64) (st : SystemTime) (hnow : SystemTime.now = ok st) (h0 : 0 ≤ nanos st) :
    enforcements.Enforcements.is_given_time_passed given_time true
      = ok (decide (nanos st / 1000000 ≥ ((IScalar.hcast .U128 given_time).val : Int))) := by
  sorry

/-- boundary(SystemTime::now): the statement pins the clock reading `st` (one read, idealisation
I3).
conditional: if the clock reads a time at or after the epoch and the flag is clear,
`is_given_time_passed` returns whether the whole milliseconds since the epoch
(`nanos st / 1000000`) are greater than the given time read as a `u128`. Hypotheses: those of
`is_given_time_passed_inclusive`.
Intent: the doc comment enforcements.rs:664-665 and the callers enforcements.rs:516, 523 (the
expiry dates, exclusive). -/
theorem is_given_time_passed_exclusive (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos) (hms : Database.DurationAsMillisSpec dnanos)
    (given_time : Std.I64) (st : SystemTime) (hnow : SystemTime.now = ok st) (h0 : 0 ≤ nanos st) :
    enforcements.Enforcements.is_given_time_passed given_time false
      = ok (decide (nanos st / 1000000 > ((IScalar.hcast .U128 given_time).val : Int))) := by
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
