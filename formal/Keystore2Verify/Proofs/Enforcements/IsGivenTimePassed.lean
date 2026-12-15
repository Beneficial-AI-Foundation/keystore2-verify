import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Specs.Defs.Database

/-!
# Spec theorems for `Enforcements::is_given_time_passed`

`is_given_time_passed` tells whether a date, in milliseconds since the epoch, has passed.
The flag selects whether a date equal to the time now counts as passed. The statements
cover a clock reading at or after the epoch and a clock reading before it.

Source: "keystore2/src/enforcements.rs"
-/

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open std.time
open core.time

/-! The given time is a date in milliseconds since the epoch, a signed `i64` (`dateTime` of
`KeyParameterValue`, KeyParameterValue.aidl:51): a date before 1970 is negative. The statements
compare the clock reading with the given time as a signed integer (`given_time.val`). -/

/-- **Spec theorem for `keystore2::enforcements::{keystore2::enforcements::Enforcements}::is_given_time_passed`**

boundary(SystemTime::now): the statement pins the clock reading `st` (one read, idealisation
I3).
conditional: if the clock reads a time at or after the epoch and the flag is set,
`is_given_time_passed` returns whether the whole milliseconds since the epoch
(`nanos st / 1000000`) are at least the given time, a signed number of milliseconds (a date before
1970 has passed). Hypotheses: the clock returns `st`, with `0 ≤ nanos st` and a millisecond count
that fits in a `u128`, the result type of `as_millis` (every Unix `SystemTime` has fewer than
`2^73` milliseconds); the assumptions about `SystemTime::UNIX_EPOCH`, `duration_since` and
`Duration::as_millis` (`Database.UnixEpochSpec`, `Database.DurationSinceSpec`,
`Database.DurationAsMillisSpec`) for the views `nanos` and `dnanos`.
open: verification of this intended behaviour is incomplete
Intent: the doc comment enforcements.rs:664-665 (whether the time now since the epoch is greater
than, or equal to when the flag is set, the given time in milliseconds) and the callers
enforcements.rs:508-527 (`ACTIVE_DATETIME`, inclusive: a key is not yet valid before its signed
activation date). -/
theorem is_given_time_passed_inclusive (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos) (hms : Database.DurationAsMillisSpec dnanos)
    (given_time : Std.I64) (st : SystemTime) (hnow : SystemTime.now = ok st) (h0 : 0 ≤ nanos st)
    (hmsfit : nanos st / 1000000 ≤ Std.U128.max) :
    enforcements.Enforcements.is_given_time_passed given_time true ⦃ (result : Bool) =>
      result = decide (nanos st / 1000000 ≥ given_time.val) ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::enforcements::{keystore2::enforcements::Enforcements}::is_given_time_passed`**

boundary(SystemTime::now): the statement pins the clock reading `st` (one read, idealisation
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
    (given_time : Std.I64) (st : SystemTime) (hnow : SystemTime.now = ok st) (h0 : 0 ≤ nanos st)
    (hmsfit : nanos st / 1000000 ≤ Std.U128.max) :
    enforcements.Enforcements.is_given_time_passed given_time false ⦃ (result : Bool) =>
      result = decide (nanos st / 1000000 > given_time.val) ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::enforcements::{keystore2::enforcements::Enforcements}::is_given_time_passed`**

boundary(SystemTime::now): the statement pins the clock reading `st` (one read, idealisation
I3).
conditional: if the clock reads a time before the epoch and the given time is earlier than the
time now (or equal to it when the flag is set), `is_given_time_passed` returns `true`: the given
time, a date before 1970, has passed. The time now is the clock reading in milliseconds, rounded
down (`nanos st / 1000000`, a negative number). Hypotheses: the common clock assumptions (the
clock returns `st`, with `nanos st < 0`; `Database.UnixEpochSpec` and `Database.DurationSinceSpec`
for the views `nanos` and `dnanos`), and this statement's guard `hearly` (the given time is
earlier than the time now, or equal to it when the flag is set). The guard `hlate` of
`keystore2.enforcements.Enforcements.is_given_time_passed_spec` is the opposite inequality.
open: verification of this intended behaviour is incomplete
Intent: the doc comment enforcements.rs:664-665 (whether the time now since the epoch is greater
than, or equal to when the flag is set, the given time in milliseconds). -/
theorem is_given_time_passed_before_epoch_earlier (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos)
    (given_time : Std.I64) (inclusive : Bool) (st : SystemTime) (hnow : SystemTime.now = ok st)
    (hneg : nanos st < 0)
    (hearly : if inclusive then given_time.val ≤ nanos st / 1000000
      else given_time.val < nanos st / 1000000) :
    enforcements.Enforcements.is_given_time_passed given_time inclusive ⦃ (result : Bool) =>
      result = true ⦄ := by
  sorry

end Keystore2Verify.Enforcements

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open std.time
open core.time

/-- **Spec theorem for `keystore2::enforcements::{keystore2::enforcements::Enforcements}::is_given_time_passed`**

boundary(SystemTime::now): the statement pins the clock reading `st` (one read, idealisation
I3).
conditional: if the clock reads a time before the epoch and the given time is later than the time
now (or equal to it when the flag `is_given_time_inclusive` is clear), `is_given_time_passed`
returns `false`: the given time has not passed. The time now is the clock reading in
milliseconds, rounded down (`nanos st / 1000000`, a negative number). In the Rust source this
path returns before `as_millis` is called. Hypotheses: the clock returns `st`, with
`nanos st < 0`; the assumptions about `SystemTime::UNIX_EPOCH` and `duration_since`
(`Database.UnixEpochSpec`, `Database.DurationSinceSpec`) for the views `nanos` and `dnanos`.
The clock readings at or after the epoch, and before the epoch with an earlier given time, are
the statements `is_given_time_passed_inclusive`, `is_given_time_passed_exclusive` and
`is_given_time_passed_before_epoch_earlier`, which stay separate (open).
Intent: the doc comment enforcements.rs:664-665 (whether the time now since the epoch is greater
than, or equal to when the flag is set, the given time in milliseconds). -/
@[step]
theorem is_given_time_passed_spec (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos)
    (given_time : Std.I64) (is_given_time_inclusive : Bool) (st : SystemTime)
    (hnow : SystemTime.now = ok st) (hneg : nanos st < 0)
    (hlate : if is_given_time_inclusive then nanos st / 1000000 < given_time.val
      else nanos st / 1000000 ≤ given_time.val) :
    is_given_time_passed given_time is_given_time_inclusive ⦃ (result : Bool) =>
      result = false ⦄ := by
  have _ := hlate
  obtain ⟨ep, hep_ok, hep0⟩ := hep
  obtain ⟨e, hds_err⟩ := (hds st ep).2 (by omega)
  simp [is_given_time_passed, hnow, hep_ok, hds_err]

end keystore2.enforcements.Enforcements
