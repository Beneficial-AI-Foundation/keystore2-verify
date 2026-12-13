import Keystore2Verify.Specs.Defs.Database

/-!
# Spec theorems for `BootTime`

`BootTime` is a time in milliseconds on the boot clock. The statements cover the derived
`clone`, `default`, `eq`, `cmp` and `partial_cmp`, the clock read `now`, the conversions
`milliseconds` and `seconds`, and `checked_sub`. The spec theorem of `now` covers the runs
where the clock read returns, and `boot_time_now_clock` relates the returned time to the clock
observation.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.BootTime.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::clone::Clone for keystore2::database::BootTime}::clone`**

exact: `clone` never fails and returns its argument. -/
@[step]
theorem clone_spec (self : database.BootTime) :
    clone self ⦃ (result : database.BootTime) =>
      result = self ⦄ := by
  sorry

end keystore2.database.BootTime.Insts.CoreCloneClone

namespace keystore2.database.BootTime.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::default::Default for keystore2::database::BootTime}::default`**

exact: `default` never fails and returns 0. -/
@[step]
theorem default_spec :
    default ⦃ (result : database.BootTime) =>
      result = 0#i64 ⦄ := by
  sorry

end keystore2.database.BootTime.Insts.CoreDefaultDefault

namespace keystore2.database.BootTime.Insts.CoreCmpPartialEqBootTime
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialEq<keystore2::database::BootTime> for keystore2::database::BootTime}::eq`**

exact: `eq` never fails. It returns `true` exactly when the two millisecond counts are
equal. -/
@[step]
theorem eq_spec (self other : database.BootTime) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  sorry

end keystore2.database.BootTime.Insts.CoreCmpPartialEqBootTime

namespace keystore2.database.BootTime.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::cmp::Ord for keystore2::database::BootTime}::cmp`**

exact: `cmp` never fails. It compares the two millisecond counts as signed numbers. -/
@[step]
theorem cmp_spec (self other : database.BootTime) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄ := by
  sorry

end keystore2.database.BootTime.Insts.CoreCmpOrd

namespace keystore2.database.BootTime.Insts.CoreCmpPartialOrdBootTime
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialOrd<keystore2::database::BootTime> for keystore2::database::BootTime}::partial_cmp`**

exact: `partial_cmp` never fails and returns `Some` of the result of `cmp`. -/
@[step]
theorem partial_cmp_spec (self other : database.BootTime) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄ := by
  sorry

end keystore2.database.BootTime.Insts.CoreCmpPartialOrdBootTime

namespace keystore2.database.BootTime
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{keystore2::database::BootTime}::now`**

boundary(get_current_time_in_milliseconds): the statement pins the outcome of the boot clock
read `utils::get_current_time_in_milliseconds` (utils.rs:515-521), an item of keystore2 that the
extraction could not translate. The read of `CLOCK_BOOTTIME` is ambient state that the model does
not represent: one read per statement (idealisation I3), and no statement says what value it
gives.
conditional: `BootTime::now` returns what `get_current_time_in_milliseconds` returned. Hypothesis:
it returned `t`.
Intent: doc comment database.rs:835 (`now` builds the `BootTime` from the boot clock read) and
the doc comment of `get_current_time_in_milliseconds` (utils.rs:512-514: the current time of a
monotonic clock in milliseconds). -/
@[step]
theorem now_spec (t : Std.I64) (h : utils.get_current_time_in_milliseconds = ok t) :
    now ⦃ (result : database.BootTime) =>
      result = t ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::database::{keystore2::database::BootTime}::milliseconds`**

exact: `milliseconds` never fails and returns the stored number. -/
@[step]
theorem milliseconds_spec (self : database.BootTime) :
    milliseconds self ⦃ (result : Std.I64) =>
      result = self ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::database::{keystore2::database::BootTime}::seconds`**

exact: `seconds` never fails. It returns the number of milliseconds divided by 1000, rounded
towards zero. -/
@[step]
theorem seconds_spec (self : database.BootTime) :
    seconds self ⦃ (result : Std.I64) =>
      result.val = Int.tdiv self.val 1000 ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::database::{keystore2::database::BootTime}::checked_sub`**

exact: `checked_sub` never fails. If the difference of the two numbers fits in an `i64` (between
`i64::MIN` and `i64::MAX`), it returns `Some` of the difference; otherwise (it is below `i64::MIN`
or above `i64::MAX`) it returns `None`. -/
@[step]
theorem checked_sub_spec (self other : database.BootTime) :
    checked_sub self other ⦃ (result : Option database.BootTime) =>
      (Std.I64.min ≤ self.val - other.val ∧ self.val - other.val ≤ Std.I64.max →
        ∃ r, result = some r ∧ r.val = self.val - other.val) ∧
      (self.val - other.val < Std.I64.min ∨ Std.I64.max < self.val - other.val →
        result = none) ⦄ := by
  sorry

end keystore2.database.BootTime

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.BootTime renaming now → bootTimeNow

/-- boundary(get_current_time_in_milliseconds): one CLOCK_BOOTTIME observation supplies the reading.
conditional: every time returned by `BootTime::now` equals the successful reading in milliseconds.
open: verification of this intended behaviour is incomplete
Intent: utils.rs:512-521 and database.rs:835-837. -/
theorem boot_time_now_clock (t : Std.I64) (clock : BootClockRead)
    (hsample : bootClockObservation = clock)
    (h : BootClockAssumption clock utils.get_current_time_in_milliseconds)
    (returned : bootTimeNow = ok t) :
    ∃ success : clock.status.val = 0, bootClockMillis clock success = ok t := by
  sorry

end Keystore2Verify.Database
