import Keystore2Verify.Specs.Defs.Database

/-!
# Spec theorems for `DateTime`

`DateTime` is a time in milliseconds since the Unix epoch. The statements cover the derived
`clone`, `default`, `eq`, `cmp` and `partial_cmp`, the constructors `from_millis_epoch` and
`now`, the accessor `to_millis_epoch`, and the conversions `TryFrom<SystemTime>` and
`TryInto<SystemTime>`, with the two closures that `try_into` passes to `Option::and_then`. The
spec theorems of `now` and `try_into` cover the runs where the clock read returns.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.DateTime.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::clone::Clone for keystore2::database::DateTime}::clone`**

exact: `clone` never fails and returns its argument. -/
@[step]
theorem clone_spec (self : database.DateTime) :
    clone self ⦃ (result : database.DateTime) =>
      result = self ⦄ := by
  sorry

end keystore2.database.DateTime.Insts.CoreCloneClone

namespace keystore2.database.DateTime.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::default::Default for keystore2::database::DateTime}::default`**

exact: `default` never fails and returns the time 0 (the Unix epoch). -/
@[step]
theorem default_spec :
    default ⦃ (result : database.DateTime) =>
      result = 0#i64 ⦄ := by
  sorry

end keystore2.database.DateTime.Insts.CoreDefaultDefault

namespace keystore2.database.DateTime.Insts.CoreCmpPartialEqDateTime
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialEq<keystore2::database::DateTime> for keystore2::database::DateTime}::eq`**

exact: `eq` never fails. It returns `true` exactly when the two millisecond counts are
equal. -/
@[step]
theorem eq_spec (self other : database.DateTime) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  sorry

end keystore2.database.DateTime.Insts.CoreCmpPartialEqDateTime

namespace keystore2.database.DateTime.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::cmp::Ord for keystore2::database::DateTime}::cmp`**

exact: `cmp` never fails. It compares the two millisecond counts as signed numbers. -/
@[step]
theorem cmp_spec (self other : database.DateTime) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄ := by
  sorry

end keystore2.database.DateTime.Insts.CoreCmpOrd

namespace keystore2.database.DateTime.Insts.CoreCmpPartialOrdDateTime
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialOrd<keystore2::database::DateTime> for keystore2::database::DateTime}::partial_cmp`**

exact: `partial_cmp` never fails and returns `Some` of the result of `cmp`. -/
@[step]
theorem partial_cmp_spec (self other : database.DateTime) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄ := by
  sorry

end keystore2.database.DateTime.Insts.CoreCmpPartialOrdDateTime

namespace keystore2.database.DateTime
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open std.time

/-- **Spec theorem for `keystore2::database::{keystore2::database::DateTime}::from_millis_epoch`**

exact: `from_millis_epoch` never fails and stores the number as it is. -/
@[step]
theorem from_millis_epoch_spec (millis : Std.I64) :
    from_millis_epoch millis ⦃ (result : database.DateTime) =>
      result = millis ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::database::{keystore2::database::DateTime}::to_millis_epoch`**

exact: `to_millis_epoch` never fails and returns the stored number. -/
@[step]
theorem to_millis_epoch_spec (self : database.DateTime) :
    to_millis_epoch self ⦃ (result : Std.I64) =>
      result = self ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::database::{keystore2::database::DateTime}::now`**

boundary(SystemTime::now): the statement pins the outcome `t` of the clock read (one read,
idealisation I3).
conditional: `DateTime::now`, when `SystemTime::now` returned `t`, reads the Unix epoch and
`t.duration_since(UNIX_EPOCH)`. For `t` before the Unix epoch it returns the error
`SystemTimeError e`, where `e` is the error that `t.duration_since(UNIX_EPOCH)` returns. For `t` at
or after the Unix epoch it returns the millisecond count of `t`, rounded down, when that count
fits in an `i64`, and otherwise the error `TypeConversion`. Hypotheses: `SystemTime::now`
returned `t`, `UnixEpochSpec`, `DurationSinceSpec`; for `t` at or after the epoch,
`DurationAsMillisSpec` and `I64TryFromU128Spec`; for a count that does not fit in an `i64`, the
count fits in a `u128`, the result type of `as_millis` (every Unix `SystemTime` has fewer than
`2^73` milliseconds).
Intent: doc comment database.rs:416-417 (`now` denotes the current time, and may fail in the
conversion to Unix epoch time or to the internal `i64` representation), the code database.rs:419
(the milliseconds since the Unix epoch, `as_millis().try_into()`), as the doc comment
database.rs:393-394 describes a `DateTime`, and the derived conversions database.rs:404 (`#[from]`,
which stores the `SystemTimeError` unchanged) and database.rs:407-408
(`#[from] TryFromIntError`). -/
@[step]
theorem now_spec (nanos : SystemTime → Int) (dnanos : core.time.Duration → Nat)
    (t : SystemTime) (hnow : SystemTime.now = ok t)
    (hep : UnixEpochSpec nanos) (hds : DurationSinceSpec nanos dnanos)
    (hms : 0 ≤ nanos t → DurationAsMillisSpec dnanos)
    (hc : 0 ≤ nanos t → I64TryFromU128Spec)
    (hmsfit : 0 ≤ nanos t → Std.I64.max < nanos t / 1000000 →
      nanos t / 1000000 ≤ Std.U128.max) :
    now ⦃ (result : core.result.Result database.DateTime database.DateTimeError) =>
      match result with
      | .Ok v => 0 ≤ nanos t ∧ nanos t / 1000000 ≤ Std.I64.max ∧ v.val = nanos t / 1000000
      | .Err e =>
          (nanos t < 0 ∧ ∃ ep e', SystemTime.UNIX_EPOCH = ok ep ∧
            SystemTime.duration_since t ep = ok (.Err e') ∧ e = .SystemTimeError e') ∨
          (0 ≤ nanos t ∧ Std.I64.max < nanos t / 1000000 ∧
            ∃ e', e = .TypeConversion e') ⦄ := by
  sorry

end keystore2.database.DateTime

namespace keystore2.database.DateTime.Insts.CoreConvertTryFromSystemTimeDateTimeError
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open std.time

/-- **Spec theorem for `keystore2::database::{impl core::convert::TryFrom<std::time::SystemTime, keystore2::database::DateTimeError> for keystore2::database::DateTime}::try_from`**

conditional: `DateTime::try_from(SystemTime)` reads the Unix epoch and
`t.duration_since(UNIX_EPOCH)`. For a time `t` before the Unix epoch it returns the error
`SystemTimeError e`, where `e` is the error that `t.duration_since(UNIX_EPOCH)` returns. For `t` at
or after the Unix epoch it returns the millisecond count of `t`, rounded down, when that count
fits in an `i64`, and otherwise the error `TypeConversion`. Observations: `nanos` and `dnanos`
(see the assumptions). Hypotheses: `UnixEpochSpec`, `DurationSinceSpec`; for `t` at or after the
epoch, `DurationAsMillisSpec` and `I64TryFromU128Spec`; for a count that does not fit in an
`i64`, the count fits in a `u128`, the result type of `as_millis` (every Unix `SystemTime` has
fewer than `2^73` milliseconds).
Intent: database.rs:479 (`duration_since(...)?` and `as_millis().try_into()?`: a count above
`i64::MAX` does not convert) and the derived conversions database.rs:404 (`#[from]`, which stores
the `SystemTimeError` unchanged) and database.rs:407-408 (`#[from] TryFromIntError`). -/
@[step]
theorem try_from_spec (t : SystemTime) (nanos : SystemTime → Int)
    (dnanos : core.time.Duration → Nat) (hep : UnixEpochSpec nanos)
    (hds : DurationSinceSpec nanos dnanos)
    (hms : 0 ≤ nanos t → DurationAsMillisSpec dnanos)
    (hc : 0 ≤ nanos t → I64TryFromU128Spec)
    (hmsfit : 0 ≤ nanos t → Std.I64.max < nanos t / 1000000 →
      nanos t / 1000000 ≤ Std.U128.max) :
    try_from t ⦃ (result : core.result.Result database.DateTime database.DateTimeError) =>
      match result with
      | .Ok v => 0 ≤ nanos t ∧ nanos t / 1000000 ≤ Std.I64.max ∧ v.val = nanos t / 1000000
      | .Err e =>
          (nanos t < 0 ∧ ∃ ep e', SystemTime.UNIX_EPOCH = ok ep ∧
            SystemTime.duration_since t ep = ok (.Err e') ∧ e = .SystemTimeError e') ∨
          (0 ≤ nanos t ∧ Std.I64.max < nanos t / 1000000 ∧
            ∃ e', e = .TypeConversion e') ⦄ := by
  sorry

end keystore2.database.DateTime.Insts.CoreConvertTryFromSystemTimeDateTimeError

namespace keystore2.database.DateTime.Insts.CoreConvertTryIntoSystemTimeDateTimeError
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open std.time
open database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleDurationOptionSystemTime → fnOnceSub
open database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure_1.Insts
  renaming CoreOpsFunctionFnOnceTupleDurationOptionSystemTime → fnOnceAdd

/-- **Spec theorem for `keystore2::database::{impl core::convert::TryInto<std::time::SystemTime, keystore2::database::DateTimeError> for keystore2::database::DateTime}::try_into`**

boundary(SystemTime::now): the statement pins the outcome `t` of the clock read (one read,
idealisation I3).
conditional: `TryInto<SystemTime> for DateTime`, when `SystemTime::now` returned `t`, reads the
Unix epoch and `t.duration_since(UNIX_EPOCH)`. For `t` before the Unix epoch it returns the error
`SystemTimeError e` for every `DateTime`, where `e` is the error that
`t.duration_since(UNIX_EPOCH)` returns. For `t` at or after the Unix epoch and a negative stored
time it returns the error `TypeConversion`. For `t` at or after the epoch and a stored time `self`
that is not negative it returns the time of `self` itself, `self` milliseconds after the epoch:
when `self` is earlier than `t` (the branch `now_epoch > then_epoch`) as
`now - (now_epoch - then_epoch)`, and otherwise (`then_epoch >= now_epoch`, including equality)
as `now + (then_epoch - now_epoch)`. The result of `checked_sub` or `checked_add` is not a
hypothesis: the target time is in the range of a Unix `SystemTime`, so the assumption about the
call gives `Some`. Hypotheses: `SystemTime::now` returned `t`, `UnixEpochSpec`,
`DurationSinceSpec`; for `t` at or after the epoch, `U64TryFromI64Spec`; when `self` is also not
negative, `DurationFromMillisSpec`, `DurationPartialCmpSpec` and `DurationCheckedSubSpec`; on the
earlier branch `OptionAndThenSpec` for the first closure and `SystemTimeCheckedSubSpec`, and on
the other branch `OptionAndThenSpec` for the second closure and `SystemTimeCheckedAddSpec`.
Intent: database.rs:457 (`now.duration_since(SystemTime::UNIX_EPOCH)?`), database.rs:458
(`Duration::from_millis(self.0.try_into()?)`: a negative time does not convert to a `u64`), the
derived conversions database.rs:404 (`#[from]`) and database.rs:407-408 (`#[from]
TryFromIntError`), the doc comment database.rs:393-394 (a `DateTime` is a Unix epoch time in
milliseconds), the test `datetime` (database/tests.rs) that stores and loads times, and the comment
database.rs:446-455 (`then = now ± (now_epoch - then_epoch)`). -/
@[step]
theorem try_into_spec (self : database.DateTime) (nanos : SystemTime → Int)
    (dnanos : core.time.Duration → Nat)
    (t : SystemTime) (hnow : SystemTime.now = ok t)
    (hep : UnixEpochSpec nanos) (hds : DurationSinceSpec nanos dnanos)
    (hu : 0 ≤ nanos t → U64TryFromI64Spec)
    (hfm : 0 ≤ nanos t → 0 ≤ self.val → DurationFromMillisSpec dnanos)
    (hpc : 0 ≤ nanos t → 0 ≤ self.val → DurationPartialCmpSpec dnanos)
    (hcs : 0 ≤ nanos t → 0 ≤ self.val → DurationCheckedSubSpec dnanos)
    (hand : 0 ≤ nanos t → 0 ≤ self.val → self.val * 1000000 < nanos t →
      OptionAndThenSpec fnOnceSub)
    (hsub : 0 ≤ nanos t → 0 ≤ self.val → self.val * 1000000 < nanos t →
      SystemTimeCheckedSubSpec nanos dnanos)
    (hand1 : 0 ≤ nanos t → 0 ≤ self.val → nanos t ≤ self.val * 1000000 →
      OptionAndThenSpec fnOnceAdd)
    (hadd : 0 ≤ nanos t → 0 ≤ self.val → nanos t ≤ self.val * 1000000 →
      SystemTimeCheckedAddSpec nanos dnanos) :
    try_into self ⦃ (result : core.result.Result SystemTime database.DateTimeError) =>
      match result with
      | .Ok t' => 0 ≤ nanos t ∧ 0 ≤ self.val ∧ nanos t' = self.val * 1000000
      | .Err e =>
          (nanos t < 0 ∧ ∃ ep e', SystemTime.UNIX_EPOCH = ok ep ∧
            SystemTime.duration_since t ep = ok (.Err e') ∧ e = .SystemTimeError e') ∨
          (0 ≤ nanos t ∧ self.val < 0 ∧ ∃ e', e = .TypeConversion e') ⦄ := by
  sorry

end keystore2.database.DateTime.Insts.CoreConvertTryIntoSystemTimeDateTimeError

namespace keystore2.database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure.Insts.CoreOpsFunctionFnOnceTupleDurationOptionSystemTime
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open std.time

/-- **Spec theorem for `keystore2::database::{impl core::convert::TryInto<std::time::SystemTime, keystore2::database::DateTimeError> for keystore2::database::DateTime}::try_into::{impl core::ops::function::FnOnce<(core::time::Duration,), core::option::Option<std::time::SystemTime>> for keystore2::database::{impl core::convert::TryInto<std::time::SystemTime, keystore2::database::DateTimeError> for keystore2::database::DateTime}::try_into::{closure}<'_0>}::call_once`**

conditional: the closure `|d| now.checked_sub(d)` that `try_into` passes to `Option::and_then`
on the earlier branch (database.rs:463), called at its translated `call_once` with the captured
clock reading `c` and any duration `tupled_args`, returns `Some` of the time `tupled_args` before
`c` when that time is in the range of a Unix `SystemTime`, and `None` otherwise. The closure goes
to the opaque `and_then`, so it has its own statement; `OptionAndThenSpec` (a hypothesis of
`try_into_spec` on that branch) is the assumption about that call. Hypothesis: the assumption
about `SystemTime::checked_sub` (`SystemTimeCheckedSubSpec`).
Intent: the comment database.rs:460 (`then = now - (now_epoch - then_epoch)`) and the error
`TimeArithmetic` (database.rs:410-412: checked time arithmetic failed), which `ok_or` returns for
`None` (database.rs:464). -/
@[step]
theorem call_once_spec (c : SystemTime) (tupled_args : core.time.Duration)
    (nanos : SystemTime → Int) (dnanos : core.time.Duration → Nat)
    (hsub : SystemTimeCheckedSubSpec nanos dnanos) :
    call_once c tupled_args ⦃ (result : Option SystemTime) =>
      (unixNanosMin ≤ nanos c - dnanos tupled_args ∧
          nanos c - dnanos tupled_args ≤ unixNanosMax →
        ∃ t', result = some t' ∧ nanos t' = nanos c - dnanos tupled_args) ∧
      (nanos c - dnanos tupled_args < unixNanosMin ∨
          unixNanosMax < nanos c - dnanos tupled_args →
        result = none) ⦄ := by
  sorry

end keystore2.database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure.Insts.CoreOpsFunctionFnOnceTupleDurationOptionSystemTime

namespace keystore2.database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure_1.Insts.CoreOpsFunctionFnOnceTupleDurationOptionSystemTime
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open std.time

/-- **Spec theorem for `keystore2::database::{impl core::convert::TryInto<std::time::SystemTime, keystore2::database::DateTimeError> for keystore2::database::DateTime}::try_into::{impl core::ops::function::FnOnce<(core::time::Duration,), core::option::Option<std::time::SystemTime>> for keystore2::database::{impl core::convert::TryInto<std::time::SystemTime, keystore2::database::DateTimeError> for keystore2::database::DateTime}::try_into::{closure#1}<'_0>}::call_once`**

conditional: the closure `|d| now.checked_add(d)` that `try_into` passes to `Option::and_then`
on the branch where the stored time is not earlier than the clock (database.rs:469), called at its
translated `call_once` with the captured clock reading `c` and any duration `tupled_args`, returns
`Some` of the time `tupled_args` after `c` when that time is in the range of a Unix `SystemTime`,
and `None` otherwise. The closure goes to the opaque `and_then`, so it has its own statement;
`OptionAndThenSpec` (a hypothesis of `try_into_spec` on that branch) is the assumption about that
call. Hypothesis: the assumption about `SystemTime::checked_add` (`SystemTimeCheckedAddSpec`).
Intent: the comment database.rs:466 (`then = now + (then_epoch - now_epoch)`) and the error
`TimeArithmetic` (database.rs:410-412: checked time arithmetic failed), which `ok_or` returns for
`None` (database.rs:470). -/
@[step]
theorem call_once_spec (c : SystemTime) (tupled_args : core.time.Duration)
    (nanos : SystemTime → Int) (dnanos : core.time.Duration → Nat)
    (hadd : SystemTimeCheckedAddSpec nanos dnanos) :
    call_once c tupled_args ⦃ (result : Option SystemTime) =>
      (unixNanosMin ≤ nanos c + dnanos tupled_args ∧
          nanos c + dnanos tupled_args ≤ unixNanosMax →
        ∃ t', result = some t' ∧ nanos t' = nanos c + dnanos tupled_args) ∧
      (nanos c + dnanos tupled_args < unixNanosMin ∨
          unixNanosMax < nanos c + dnanos tupled_args →
        result = none) ⦄ := by
  sorry

end keystore2.database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure_1.Insts.CoreOpsFunctionFnOnceTupleDurationOptionSystemTime
