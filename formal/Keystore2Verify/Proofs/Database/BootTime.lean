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
  unfold clone
  simp

end keystore2.database.BootTime.Insts.CoreCloneClone

namespace keystore2.database.BootTime.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::default::Default for keystore2::database::BootTime}::default`**

exact: `default` never fails and returns 0. -/
@[step]
theorem default_spec :
    default ⦃ (result : database.BootTime) =>
      result = 0#i64 ⦄ := by
  unfold default
  simp [core.default.DefaultI64.default]
  rfl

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
  unfold eq
  simp

end keystore2.database.BootTime.Insts.CoreCmpPartialEqBootTime

namespace keystore2.database.BootTime.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::cmp::Ord for keystore2::database::BootTime}::cmp`**

exact: `cmp` never fails. It compares the two millisecond counts as signed numbers. -/
@[step]
theorem cmp_spec (self other : database.BootTime) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄ := by
  unfold cmp
  simp only [WP.spec_ok, core.cmp.impls.OrdI64.cmp, compare, compareOfLessAndEq]

end keystore2.database.BootTime.Insts.CoreCmpOrd

namespace keystore2.database.BootTime.Insts.CoreCmpPartialOrdBootTime
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialOrd<keystore2::database::BootTime> for keystore2::database::BootTime}::partial_cmp`**

exact: `partial_cmp` never fails and returns `Some` of the result of `cmp`. -/
@[step]
theorem partial_cmp_spec (self other : database.BootTime) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄ := by
  unfold partial_cmp CoreCmpOrd.cmp
  simp only [bind_ok, WP.spec_ok, core.cmp.impls.OrdI64.cmp, compare, compareOfLessAndEq]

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
  unfold now
  simp [h]

/-- **Spec theorem for `keystore2::database::{keystore2::database::BootTime}::milliseconds`**

exact: `milliseconds` never fails and returns the stored number. -/
@[step]
theorem milliseconds_spec (self : database.BootTime) :
    milliseconds self ⦃ (result : Std.I64) =>
      result = self ⦄ := by
  unfold milliseconds
  simp

/-- **Spec theorem for `keystore2::database::{keystore2::database::BootTime}::seconds`**

exact: `seconds` never fails. It returns the number of milliseconds divided by 1000, rounded
towards zero. -/
@[step]
theorem seconds_spec (self : database.BootTime) :
    seconds self ⦃ (result : Std.I64) =>
      result.val = Int.tdiv self.val 1000 ⦄ := by
  unfold seconds
  step*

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
  unfold checked_sub
  have hspec := I64.checked_sub_bv_spec self other
  change (do
    let o ← lift (core.num.checked_sub_IScalar self other)
    core.option.Option.map P.Insts.CoreOpsFunctionFnOnceTupleI64BootTime o
      database.BootTime.constructor) ⦃ _ ⦄
  simp only [lift, bind_ok]
  cases h : core.num.checked_sub_IScalar self other with
  | none =>
    rw [h] at hspec
    simp only [core.option.Option.map, WP.spec_ok, reduceCtorEq, false_and, exists_false,
      imp_false]
    exact ⟨hspec, fun _ => trivial⟩
  | some r =>
    rw [h] at hspec
    simp [core.option.Option.map, P.Insts.CoreOpsFunctionFnOnceTupleI64BootTime.call_once,
      database.BootTime.constructor]
    exact ⟨fun _ _ => hspec.2.2.1, by omega⟩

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
