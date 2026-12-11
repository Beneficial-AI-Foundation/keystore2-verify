import Keystore2Verify.Specs.Defs.Database

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.BootTime.Insts
open CoreCloneClone renaming clone → bootTimeClone
open CoreCmpPartialEqBootTime renaming eq → bootTimeEq
open CoreCmpOrd renaming cmp → bootTimeCmp
open CoreCmpPartialOrdBootTime renaming partial_cmp → bootTimePartialCmp
open CoreDefaultDefault renaming default → bootTimeDefault
open database.BootTime renaming now → bootTimeNow
open database.BootTime renaming milliseconds → bootTimeMilliseconds
open database.BootTime renaming seconds → bootTimeSeconds
open database.BootTime renaming checked_sub → bootTimeCheckedSub

/-- exact: `clone` never fails and returns its argument. -/
theorem boot_time_clone (x : database.BootTime) : bootTimeClone x = ok x := by
  sorry

/-- exact: `default` never fails and returns 0. -/
theorem boot_time_default : bootTimeDefault = ok 0#i64 := by
  sorry

/-- exact: `eq` never fails. It returns `true` exactly when the two millisecond counts are
equal. -/
theorem boot_time_eq (a b : database.BootTime) :
    ∃ r, bootTimeEq a b = ok r ∧ (r = true ↔ a = b) := by
  sorry

/-- exact: `cmp` never fails. It compares the two millisecond counts as signed numbers. -/
theorem boot_time_cmp (a b : database.BootTime) :
    bootTimeCmp a b = ok (compare a.val b.val) := by
  sorry

/-- exact: `partial_cmp` never fails and returns `Some` of the result of `cmp`. -/
theorem boot_time_partial_cmp (a b : database.BootTime) :
    bootTimePartialCmp a b = ok (some (compare a.val b.val)) := by
  sorry

/-- boundary(get_current_time_in_milliseconds): the statement pins the outcome of the boot clock
read `utils::get_current_time_in_milliseconds` (utils.rs:515-521), an item of keystore2 that the
extraction could not translate. The read of `CLOCK_BOOTTIME` is ambient state that the model does
not represent: one read per statement (idealisation I3), and no statement says what value it
gives.
conditional: `BootTime::now` returns what `get_current_time_in_milliseconds` returned. Hypothesis:
it returned `t`.
Intent: doc comment database.rs:835 (`now` builds the `BootTime` from the boot clock read) and
the doc comment of `get_current_time_in_milliseconds` (utils.rs:512-514: the current time of a
monotonic clock in milliseconds). -/
theorem boot_time_now (t : Std.I64) (h : utils.get_current_time_in_milliseconds = ok t) :
    bootTimeNow = ok t := by
  sorry

/-- boundary(get_current_time_in_milliseconds): the statement pins the outcome of the boot clock
read `utils::get_current_time_in_milliseconds` (utils.rs:515-521), an item of keystore2 that the
extraction could not translate; the read of `CLOCK_BOOTTIME` is ambient state that the model does
not represent.
conditional: if the boot clock read `get_current_time_in_milliseconds` fails with `e`,
`BootTime::now` fails with `e`. One clock read (idealisation I3). Rust input: the read computes
`tv_sec * 1000 + tv_nsec / 1_000_000` (utils.rs:520), which panics on an `i64` overflow when
overflow checks are on. Hypothesis: the read returns `fail e`.
Intent: doc comment database.rs:835 (`now` builds the `BootTime` from the boot clock read); no
caller catches the panic. -/
theorem boot_time_now_fails (e : Error) (h : utils.get_current_time_in_milliseconds = fail e) :
    bootTimeNow = fail e := by
  sorry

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

/-- exact: `milliseconds` never fails and returns the stored number. -/
theorem boot_time_milliseconds (x : database.BootTime) : bootTimeMilliseconds x = ok x := by
  sorry

/-- exact: `seconds` never fails. It returns the number of milliseconds divided by 1000, rounded
towards zero. -/
theorem boot_time_seconds (x : database.BootTime) :
    ∃ r, bootTimeSeconds x = ok r ∧ r.val = Int.tdiv x.val 1000 := by
  sorry

/-- conditional: `checked_sub` never fails. Restriction: the difference of the two numbers fits
in an `i64` (between `i64::MIN` and `i64::MAX`). Then it returns the difference. -/
theorem boot_time_checked_sub_some (a b : database.BootTime)
    (h : Std.I64.min ≤ a.val - b.val ∧ a.val - b.val ≤ Std.I64.max) :
    ∃ r, bootTimeCheckedSub a b = ok (some r) ∧ r.val = a.val - b.val := by
  sorry

/-- conditional: `checked_sub` returns `None`. Restriction: the difference of the two numbers does
not fit in an `i64` (it is below `i64::MIN` or above `i64::MAX`). -/
theorem boot_time_checked_sub_none (a b : database.BootTime)
    (h : a.val - b.val < Std.I64.min ∨ Std.I64.max < a.val - b.val) :
    bootTimeCheckedSub a b = ok none := by
  sorry
