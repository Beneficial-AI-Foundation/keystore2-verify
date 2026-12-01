import Keystore2Verify.Specs.Defs.Database

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open std.time
open core.time.Duration renaming checked_sub → durationCheckedSub
open database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleDurationOptionSystemTime → fnOnceSub
open database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure_1.Insts
  renaming CoreOpsFunctionFnOnceTupleDurationOptionSystemTime → fnOnceAdd
open database.DateTime.Insts
open CoreCloneClone renaming clone → dateTimeClone
open CoreCmpPartialEqDateTime renaming eq → dateTimeEq
open CoreCmpOrd renaming cmp → dateTimeCmp
open CoreCmpPartialOrdDateTime renaming partial_cmp → dateTimePartialCmp
open CoreDefaultDefault renaming default → dateTimeDefault
open CoreConvertTryFromSystemTimeDateTimeError renaming try_from → dateTimeTryFrom
open CoreConvertTryIntoSystemTimeDateTimeError renaming try_into → dateTimeTryInto
open database.DateTime renaming now → dateTimeNow
open database.DateTime renaming from_millis_epoch → dateTimeFromMillis
open database.DateTime renaming to_millis_epoch → dateTimeToMillis

/-- exact: `clone` never fails and returns its argument. -/
theorem date_time_clone (x : database.DateTime) : dateTimeClone x = ok x := by
  sorry

/-- exact: `default` never fails and returns the time 0 (the Unix epoch). -/
theorem date_time_default : dateTimeDefault = ok 0#i64 := by
  sorry

/-- exact: `eq` never fails. It returns `true` exactly when the two millisecond counts are
equal. -/
theorem date_time_eq (a b : database.DateTime) :
    ∃ r, dateTimeEq a b = ok r ∧ (r = true ↔ a = b) := by
  sorry

/-- exact: `cmp` never fails. It compares the two millisecond counts as signed numbers. -/
theorem date_time_cmp (a b : database.DateTime) :
    dateTimeCmp a b = ok (compare a.val b.val) := by
  sorry

/-- exact: `partial_cmp` never fails and returns `Some` of the result of `cmp`. -/
theorem date_time_partial_cmp (a b : database.DateTime) :
    dateTimePartialCmp a b = ok (some (compare a.val b.val)) := by
  sorry

/-- exact: `from_millis_epoch` never fails and stores the number as it is. -/
theorem date_time_from_millis_epoch (m : Std.I64) : dateTimeFromMillis m = ok m := by
  sorry

/-- exact: `to_millis_epoch` never fails and returns the stored number. -/
theorem date_time_to_millis_epoch (d : database.DateTime) : dateTimeToMillis d = ok d := by
  sorry

/-- conditional: `DateTime::try_from(SystemTime)` for a time `t` before the Unix epoch returns the
error `SystemTimeError e`, where `e` is the error that `t.duration_since(UNIX_EPOCH)` returns.
Observations: `nanos` and `dnanos` (see the assumptions). Hypotheses: `UnixEpochSpec`,
`DurationSinceSpec`.
Intent: database.rs:479 (`duration_since(...)?`) and the derived conversion database.rs:404
(`#[from]`, which stores the `SystemTimeError` unchanged). -/
theorem date_time_try_from_before_epoch (nanos : SystemTime → Int)
    (dnanos : core.time.Duration → Nat) (hep : UnixEpochSpec nanos)
    (hds : DurationSinceSpec nanos dnanos) (t : SystemTime)
    (hneg : nanos t < 0) :
    ∃ ep e, SystemTime.UNIX_EPOCH = ok ep ∧ SystemTime.duration_since t ep = ok (.Err e) ∧
      dateTimeTryFrom t = ok (.Err (.SystemTimeError e)) := by
  sorry

/-- conditional: `DateTime::try_from(SystemTime)` for a time `t` at or after the Unix epoch whose
millisecond count fits in an `i64` returns that count, rounded down. Hypotheses:
`UnixEpochSpec`, `DurationSinceSpec`, `DurationAsMillisSpec`,
`I64TryFromU128Spec`. -/
theorem date_time_try_from_ok (nanos : SystemTime → Int)
    (dnanos : core.time.Duration → Nat) (hep : UnixEpochSpec nanos)
    (hds : DurationSinceSpec nanos dnanos) (hms : DurationAsMillisSpec dnanos)
    (hc : I64TryFromU128Spec) (t : SystemTime)
    (h0 : 0 ≤ nanos t) (hfit : nanos t / 1000000 ≤ Std.I64.max) :
    ∃ v, dateTimeTryFrom t = ok (.Ok v) ∧ v.val = nanos t / 1000000 := by
  sorry

/-- conditional: `DateTime::try_from(SystemTime)` for a time at or after the Unix epoch whose
millisecond count does not fit in an `i64` returns the error `TypeConversion`. Hypotheses: the
same as for `date_time_try_from_ok`, and the millisecond count fits in a `u128`, the result type of
`as_millis` (every Unix `SystemTime` has fewer than `2^73` milliseconds).
Intent: database.rs:479 (`as_millis().try_into()?`: a count above `i64::MAX` does not convert) and
the derived conversion database.rs:407-408 (`#[from] TryFromIntError`). -/
theorem date_time_try_from_overflow (nanos : SystemTime → Int)
    (dnanos : core.time.Duration → Nat) (hep : UnixEpochSpec nanos)
    (hds : DurationSinceSpec nanos dnanos) (hms : DurationAsMillisSpec dnanos)
    (hc : I64TryFromU128Spec) (t : SystemTime)
    (h0 : 0 ≤ nanos t) (hbig : Std.I64.max < nanos t / 1000000)
    (hmsfit : nanos t / 1000000 ≤ Std.U128.max) :
    ∃ e, dateTimeTryFrom t = ok (.Err (.TypeConversion e)) := by
  sorry

/-- boundary(SystemTime::now): conditional: `DateTime::now`, when `SystemTime::now` returned `t`
before the Unix epoch, returns the error `SystemTimeError e`, where `e` is the error that
`t.duration_since(UNIX_EPOCH)` returns. One clock read (idealisation I3). Hypotheses: `SystemTime::now` returned `t`, `UnixEpochSpec`,
`DurationSinceSpec`.
Intent: doc comment database.rs:416-417 (`now` may fail in the conversion to Unix epoch time) and
the derived conversion database.rs:404 (`#[from]`). -/
theorem date_time_now_before_epoch (nanos : SystemTime → Int)
    (dnanos : core.time.Duration → Nat) (hep : UnixEpochSpec nanos)
    (hds : DurationSinceSpec nanos dnanos) (t : SystemTime)
    (hnow : SystemTime.now = ok t) (hneg : nanos t < 0) :
    ∃ ep e, SystemTime.UNIX_EPOCH = ok ep ∧ SystemTime.duration_since t ep = ok (.Err e) ∧
      dateTimeNow = ok (.Err (.SystemTimeError e)) := by
  sorry

/-- boundary(SystemTime::now): conditional: `DateTime::now`, when `SystemTime::now` returned `t` at
or after the Unix epoch with a millisecond count that fits in an `i64`, returns that count, rounded
down. One clock read (idealisation I3). Hypotheses: `SystemTime::now` returned `t`, and the four
assumptions of `date_time_try_from_ok`.
Intent: doc comment database.rs:416-417 (`now` denotes the current time) and the code
database.rs:419 (the milliseconds since the Unix epoch, `as_millis().try_into()`), as the doc
comment database.rs:393-394 describes a `DateTime`. -/
theorem date_time_now_ok (nanos : SystemTime → Int)
    (dnanos : core.time.Duration → Nat) (hep : UnixEpochSpec nanos)
    (hds : DurationSinceSpec nanos dnanos) (hms : DurationAsMillisSpec dnanos)
    (hc : I64TryFromU128Spec) (t : SystemTime)
    (hnow : SystemTime.now = ok t) (h0 : 0 ≤ nanos t)
    (hfit : nanos t / 1000000 ≤ Std.I64.max) :
    ∃ v, dateTimeNow = ok (.Ok v) ∧ v.val = nanos t / 1000000 := by
  sorry

/-- boundary(SystemTime::now): the statement pins the outcome `t` of the clock read (one read,
idealisation I3).
conditional: `DateTime::now`, when `SystemTime::now` returned `t` at or after the Unix epoch
with a millisecond count that does not fit in an `i64`, returns the error `TypeConversion`.
Hypotheses: as for `date_time_now_ok`, and the millisecond count fits in a `u128`, the result type
of `as_millis` (every Unix `SystemTime` has fewer than `2^73` milliseconds).
Intent: doc comment database.rs:416-417 (`now` may fail during the conversion to the internal `i64`
representation) and the derived conversion database.rs:407-408 (`#[from] TryFromIntError`). -/
theorem date_time_now_overflow (nanos : SystemTime → Int)
    (dnanos : core.time.Duration → Nat) (hep : UnixEpochSpec nanos)
    (hds : DurationSinceSpec nanos dnanos) (hms : DurationAsMillisSpec dnanos)
    (hc : I64TryFromU128Spec) (t : SystemTime)
    (hnow : SystemTime.now = ok t) (h0 : 0 ≤ nanos t)
    (hbig : Std.I64.max < nanos t / 1000000) (hmsfit : nanos t / 1000000 ≤ Std.U128.max) :
    ∃ e, dateTimeNow = ok (.Err (.TypeConversion e)) := by
  sorry

/-- conditional: if the clock read `SystemTime::now` fails with `e`, `DateTime::now` fails with `e`,
before any conversion. One clock read (idealisation I3). Rust input: the Unix `SystemTime::now`
panics when `clock_gettime(CLOCK_REALTIME)` fails (`std/src/sys/pal/unix/time.rs`, `Timespec::now`,
which unwraps the result). Hypothesis: `SystemTime::now` returns `fail e`.
Intent: database.rs:419 (`now` reads `SystemTime::now()` first); no caller catches the panic. -/
theorem date_time_now_clock_fails (e : Error) (hnow : SystemTime.now = fail e) :
    dateTimeNow = fail e := by
  sorry

/-- boundary(SystemTime::now): conditional: `TryInto<SystemTime> for DateTime`, when
`SystemTime::now` returned `t` before the Unix epoch, returns the error `SystemTimeError e` for every
`DateTime`, where `e` is the error that
`t.duration_since(UNIX_EPOCH)` returns. One clock read (idealisation I3). Hypotheses:
`SystemTime::now` returned `t`, `UnixEpochSpec`, `DurationSinceSpec`.
Intent: database.rs:457 (`now.duration_since(SystemTime::UNIX_EPOCH)?`) and the derived conversion
database.rs:404 (`#[from]`). -/
theorem date_time_try_into_before_epoch (nanos : SystemTime → Int)
    (dnanos : core.time.Duration → Nat) (hep : UnixEpochSpec nanos)
    (hds : DurationSinceSpec nanos dnanos) (t : SystemTime)
    (hnow : SystemTime.now = ok t) (hneg : nanos t < 0) (d : database.DateTime) :
    ∃ ep e, SystemTime.UNIX_EPOCH = ok ep ∧ SystemTime.duration_since t ep = ok (.Err e) ∧
      dateTimeTryInto d = ok (.Err (.SystemTimeError e)) := by
  sorry

/-- boundary(SystemTime::now): the statement pins the outcome `t` of the clock read (one read,
idealisation I3).
conditional: `TryInto<SystemTime> for DateTime` of a negative time, when `SystemTime::now`
returned `t` at or after the Unix epoch, returns the error `TypeConversion`. Hypotheses:
`SystemTime::now` returned `t`, `UnixEpochSpec`, `DurationSinceSpec`,
`U64TryFromI64Spec`.
Intent: database.rs:458 (`Duration::from_millis(self.0.try_into()?)`: a negative time does not
convert to a `u64`) and the derived conversion database.rs:407-408 (`#[from] TryFromIntError`). -/
theorem date_time_try_into_negative (nanos : SystemTime → Int)
    (dnanos : core.time.Duration → Nat) (hep : UnixEpochSpec nanos)
    (hds : DurationSinceSpec nanos dnanos) (hu : U64TryFromI64Spec)
    (t : SystemTime) (hnow : SystemTime.now = ok t) (h0 : 0 ≤ nanos t)
    (d : database.DateTime) (hd : d.val < 0) :
    ∃ e, dateTimeTryInto d = ok (.Err (.TypeConversion e)) := by
  sorry

/-- boundary(SystemTime::now): the statement pins the outcome `t` of the clock read (one read,
idealisation I3).
conditional: `TryInto<SystemTime> for DateTime`, when the stored time `d` is not negative,
the clock `t` is at or after the Unix epoch and `d` is earlier than `t` (the branch `now_epoch >
then_epoch`), returns the time `now - (now_epoch - then_epoch)`, that is the time of `d` itself,
`d` milliseconds after the epoch. Hypotheses: `SystemTime::now` returned `t`; the assumptions
`UnixEpochSpec`, `DurationSinceSpec`, `U64TryFromI64Spec`, `DurationFromMillisSpec`,
`DurationPartialCmpSpec`, `DurationCheckedSubSpec`, `OptionAndThenSpec` for the closure,
`SystemTimeCheckedSubSpec`. The result of `checked_sub` is not a hypothesis: the target time, `d`
milliseconds after the epoch, is in the range of a Unix `SystemTime`, so the assumption about the
call gives `Some`.
Intent: doc comment database.rs:393-394 (a `DateTime` is a Unix epoch time in milliseconds), the
test `datetime` (database/tests.rs) that stores and loads times, and the comment
database.rs:446-455 (`then = now ± (now_epoch - then_epoch)`). -/
theorem date_time_try_into_earlier
    (nanos : SystemTime → Int) (dnanos : core.time.Duration → Nat)
    (hep : UnixEpochSpec nanos) (hds : DurationSinceSpec nanos dnanos)
    (hu : U64TryFromI64Spec) (hfm : DurationFromMillisSpec dnanos)
    (hpc : DurationPartialCmpSpec dnanos)
    (hcs : DurationCheckedSubSpec dnanos) (hand : OptionAndThenSpec fnOnceSub)
    (hsub : SystemTimeCheckedSubSpec nanos dnanos)
    (t : SystemTime) (hnow : SystemTime.now = ok t) (h0 : 0 ≤ nanos t)
    (d : database.DateTime) (hd : 0 ≤ d.val) (hlt : d.val * 1000000 < nanos t) :
    ∃ t', dateTimeTryInto d = ok (.Ok t') ∧ nanos t' = d.val * 1000000 := by
  sorry

/-- boundary(SystemTime::now): the statement pins the outcome `t` of the clock read (one read,
idealisation I3).
conditional: as `date_time_try_into_earlier`, but the stored time `d` is not earlier than the
clock (`then_epoch >= now_epoch`, including equality, which takes this branch). The result is
`now + (then_epoch - now_epoch)`, that is the time of `d` itself. Hypotheses: as for
`date_time_try_into_earlier`, with `DurationCheckedSubSpec`, `OptionAndThenSpec` for the second
closure and `SystemTimeCheckedAddSpec`. The result of `checked_add` is not a hypothesis: the
target time, `d` milliseconds after the epoch, is in the range of a Unix `SystemTime`, so the
assumption about the call gives `Some`.
Intent: doc comment database.rs:393-394 (a `DateTime` is a Unix epoch time in milliseconds), the
test `datetime` (database/tests.rs) that stores and loads times, and the comment
database.rs:446-455 (`then = now ± (now_epoch - then_epoch)`). -/
theorem date_time_try_into_not_earlier
    (nanos : SystemTime → Int) (dnanos : core.time.Duration → Nat)
    (hep : UnixEpochSpec nanos) (hds : DurationSinceSpec nanos dnanos)
    (hu : U64TryFromI64Spec) (hfm : DurationFromMillisSpec dnanos)
    (hpc : DurationPartialCmpSpec dnanos)
    (hcs : DurationCheckedSubSpec dnanos) (hand : OptionAndThenSpec fnOnceAdd)
    (hadd : SystemTimeCheckedAddSpec nanos dnanos)
    (t : SystemTime) (hnow : SystemTime.now = ok t) (h0 : 0 ≤ nanos t)
    (d : database.DateTime) (hd : 0 ≤ d.val) (hge : nanos t ≤ d.val * 1000000) :
    ∃ t', dateTimeTryInto d = ok (.Ok t') ∧ nanos t' = d.val * 1000000 := by
  sorry

/-- conditional: the closure `|d| now.checked_sub(d)` that `try_into` passes to `Option::and_then`
on the earlier branch (database.rs:463), called at its translated `call_once` with the captured
clock reading `c` and any duration `d`, returns `Some` of the time `d` before `c` when that time is
in the range of a Unix `SystemTime`, and `None` otherwise. The closure goes to the opaque
`and_then`, so it has its own statement; `OptionAndThenSpec` (a hypothesis of
`date_time_try_into_earlier`) is the assumption about that call. Hypothesis: the assumption about
`SystemTime::checked_sub` (`SystemTimeCheckedSubSpec`).
Intent: the comment database.rs:460 (`then = now - (now_epoch - then_epoch)`) and the error
`TimeArithmetic` (database.rs:410-412: checked time arithmetic failed), which `ok_or` returns for
`None` (database.rs:464). -/
theorem date_time_try_into_sub_closure (nanos : SystemTime → Int)
    (dnanos : core.time.Duration → Nat) (hsub : SystemTimeCheckedSubSpec nanos dnanos)
    (c : SystemTime) (d : core.time.Duration) :
    (unixNanosMin ≤ nanos c - dnanos d ∧ nanos c - dnanos d ≤ unixNanosMax →
      ∃ t', fnOnceSub.call_once c d = ok (some t') ∧ nanos t' = nanos c - dnanos d) ∧
    (nanos c - dnanos d < unixNanosMin ∨ unixNanosMax < nanos c - dnanos d →
      fnOnceSub.call_once c d = ok none) := by
  sorry

/-- conditional: the closure `|d| now.checked_add(d)` that `try_into` passes to `Option::and_then`
on the branch where the stored time is not earlier than the clock (database.rs:469), called at its
translated `call_once` with the captured clock reading `c` and any duration `d`, returns `Some` of
the time `d` after `c` when that time is in the range of a Unix `SystemTime`, and `None` otherwise.
The closure goes to the opaque `and_then`, so it has its own statement; `OptionAndThenSpec` (a
hypothesis of `date_time_try_into_not_earlier`) is the assumption about that call. Hypothesis: the
assumption about `SystemTime::checked_add` (`SystemTimeCheckedAddSpec`).
Intent: the comment database.rs:466 (`then = now + (then_epoch - now_epoch)`) and the error
`TimeArithmetic` (database.rs:410-412: checked time arithmetic failed), which `ok_or` returns for
`None` (database.rs:470). -/
theorem date_time_try_into_add_closure (nanos : SystemTime → Int)
    (dnanos : core.time.Duration → Nat) (hadd : SystemTimeCheckedAddSpec nanos dnanos)
    (c : SystemTime) (d : core.time.Duration) :
    (unixNanosMin ≤ nanos c + dnanos d ∧ nanos c + dnanos d ≤ unixNanosMax →
      ∃ t', fnOnceAdd.call_once c d = ok (some t') ∧ nanos t' = nanos c + dnanos d) ∧
    (nanos c + dnanos d < unixNanosMin ∨ unixNanosMax < nanos c + dnanos d →
      fnOnceAdd.call_once c d = ok none) := by
  sorry

/-- conditional: if the clock read `SystemTime::now` fails with `e`,
`TryInto<SystemTime> for DateTime` fails with `e` for every `DateTime`, before reading the stored
time. One clock read (idealisation I3). Rust input: as for `date_time_now_clock_fails`. Hypothesis:
`SystemTime::now` returns `fail e`.
Intent: database.rs:456 (`try_into` reads `SystemTime::now()` first); no caller catches the
panic. -/
theorem date_time_try_into_clock_fails (e : Error) (hnow : SystemTime.now = fail e)
    (d : database.DateTime) :
    dateTimeTryInto d = fail e := by
  sorry

