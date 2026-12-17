/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.Database.DateTimeError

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

/-- **Spec theorem for
`keystore2::database::{impl core::clone::Clone for keystore2::database::DateTime}::clone`**

exact: `clone` never fails and returns its argument. -/
@[step]
theorem clone_spec (self : database.DateTime) :
    clone self ⦃ (result : database.DateTime) =>
      result = self ⦄ := by
  unfold clone
  step*

end keystore2.database.DateTime.Insts.CoreCloneClone

namespace keystore2.database.DateTime.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::default::Default for keystore2::database::DateTime}::default`**

exact: `default` never fails and returns the time 0 (the Unix epoch). -/
@[step]
theorem default_spec :
    default ⦃ (result : database.DateTime) =>
      result = 0#i64 ⦄ := by
  unfold default
  step*
  rfl

end keystore2.database.DateTime.Insts.CoreDefaultDefault

namespace keystore2.database.DateTime.Insts.CoreCmpPartialEqDateTime
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialEq<keystore2::database::DateTime> for
keystore2::database::DateTime}::eq`**

exact: `eq` never fails. It returns `true` exactly when the two millisecond counts are
equal. -/
@[step]
theorem eq_spec (self other : database.DateTime) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  unfold eq
  step*

end keystore2.database.DateTime.Insts.CoreCmpPartialEqDateTime

namespace keystore2.database.DateTime.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::Ord for keystore2::database::DateTime}::cmp`**

exact: `cmp` never fails. It compares the two millisecond counts as signed numbers. -/
@[step]
theorem cmp_spec (self other : database.DateTime) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄ := by
  unfold cmp
  step*

end keystore2.database.DateTime.Insts.CoreCmpOrd

namespace keystore2.database.DateTime.Insts.CoreCmpPartialOrdDateTime
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialOrd<keystore2::database::DateTime> for
keystore2::database::DateTime}::partial_cmp`**

exact: `partial_cmp` never fails and returns `Some` of the result of `cmp`. -/
@[step]
theorem partial_cmp_spec (self other : database.DateTime) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄ := by
  unfold partial_cmp
  step*

end keystore2.database.DateTime.Insts.CoreCmpPartialOrdDateTime

open Aeneas Aeneas.Std Result keystore2 in
@[local step]
private theorem result_branch_ok_spec {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E)
      ⦃ cf => cf = .Continue v ⦄ := by
  simp only [core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok]

open Aeneas Aeneas.Std Result keystore2 in
@[local step]
private theorem result_branch_err_spec {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E)
      ⦃ cf => cf = .Break (.Err e) ⦄ := by
  simp only [core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok]

open Aeneas Aeneas.Std Result keystore2 in
@[local step]
private theorem from_residual_sys_spec {T : Type} (e : std.time.SystemTimeError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      database.DateTimeError.Insts.CoreConvertFromSystemTimeError (.Err e)
      ⦃ (r : core.result.Result T database.DateTimeError) =>
        r = .Err (.SystemTimeError e) ⦄ := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  step*

open Aeneas Aeneas.Std Result keystore2 in
@[local step]
private theorem from_residual_try_spec {T : Type} (e : core.num.error.TryFromIntError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      database.DateTimeError.Insts.CoreConvertFromTryFromIntError (.Err e)
      ⦃ (r : core.result.Result T database.DateTimeError) =>
        ∃ e', r = .Err (.TypeConversion e') ⦄ := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  step*

open Aeneas Aeneas.Std Result keystore2 in
@[local step]
private theorem option_ok_or_some_spec {T E : Type} (v : T) (err : E) :
    core.option.Option.ok_or (some v) err ⦃ r => r = .Ok v ⦄ := by
  simp only [core.option.Option.ok_or, WP.spec_ok]

open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Database std.time in
@[local step]
private theorem unix_epoch_spec {nanos : SystemTime → Int} (hep : UnixEpochSpec nanos) :
    SystemTime.UNIX_EPOCH ⦃ (ep : SystemTime) =>
      SystemTime.UNIX_EPOCH = ok ep ∧ nanos ep = 0 ⦄ := by
  obtain ⟨ep, heq, hn⟩ := hep
  exact Keystore2Verify.SpecStyle.spec_of_ok heq ⟨heq, hn⟩

open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Database std.time in
@[local step]
private theorem duration_since_spec {nanos : SystemTime → Int} {dnanos : core.time.Duration → Nat}
    (hds : DurationSinceSpec nanos dnanos) (a b : SystemTime) :
    SystemTime.duration_since a b ⦃ (r : core.result.Result core.time.Duration SystemTimeError) =>
      SystemTime.duration_since a b = ok r ∧
      match r with
      | .Ok d => nanos b ≤ nanos a ∧ (dnanos d : Int) = nanos a - nanos b
      | .Err _ => nanos a < nanos b ⦄ := by
  by_cases h : nanos b ≤ nanos a
  · obtain ⟨d, hd, hdn⟩ := (hds a b).1 h
    exact Keystore2Verify.SpecStyle.spec_of_ok hd ⟨hd, h, hdn⟩
  · obtain ⟨e, he⟩ := (hds a b).2 (by omega)
    exact Keystore2Verify.SpecStyle.spec_of_ok he ⟨he, by omega⟩

open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Database in
@[local step]
private theorem duration_as_millis_spec {dnanos : core.time.Duration → Nat}
    (hms : DurationAsMillisSpec dnanos) (d : core.time.Duration)
    (hfit : dnanos d / 1000000 ≤ Std.U128.max) :
    core.time.Duration.as_millis d ⦃ (m : Std.U128) => m.val = dnanos d / 1000000 ⦄ := by
  obtain ⟨m, hm, hmv⟩ := hms d hfit
  exact Keystore2Verify.SpecStyle.spec_of_ok hm hmv

open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Database in
@[local step]
private theorem i64_try_from_u128_spec (hc : I64TryFromU128Spec) (m : Std.U128) :
    I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from m
      ⦃ (r : core.result.Result Std.I64 core.num.error.TryFromIntError) =>
        match r with
        | .Ok v => m.val ≤ Std.I64.max ∧ v.val = m.val
        | .Err _ => Std.I64.max < m.val ⦄ := by
  by_cases h : m.val ≤ Std.I64.max
  · obtain ⟨v, hv, hvv⟩ := (hc m).1 h
    exact Keystore2Verify.SpecStyle.spec_of_ok hv ⟨h, hvv⟩
  · obtain ⟨e, he⟩ := (hc m).2 (by omega)
    exact Keystore2Verify.SpecStyle.spec_of_ok he (by omega)

open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Database in
@[local step]
private theorem u64_try_from_i64_spec (hu : U64TryFromI64Spec) (m : Std.I64) :
    U64.Insts.CoreConvertTryFromI64TryFromIntError.try_from m
      ⦃ (r : core.result.Result Std.U64 core.num.error.TryFromIntError) =>
        match r with
        | .Ok v => 0 ≤ m.val ∧ v.val = m.val
        | .Err _ => m.val < 0 ⦄ := by
  by_cases h : 0 ≤ m.val
  · obtain ⟨v, hv, hvv⟩ := (hu m).1 h
    exact Keystore2Verify.SpecStyle.spec_of_ok hv ⟨h, hvv⟩
  · obtain ⟨e, he⟩ := (hu m).2 (by omega)
    exact Keystore2Verify.SpecStyle.spec_of_ok he (by omega)

open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Database in
@[local step]
private theorem duration_from_millis_spec {dnanos : core.time.Duration → Nat}
    (hfm : DurationFromMillisSpec dnanos) (m : Std.U64) :
    core.time.Duration.from_millis m ⦃ (d : core.time.Duration) =>
      dnanos d = m.val * 1000000 ⦄ := by
  obtain ⟨d, hd, hdn⟩ := hfm m
  exact Keystore2Verify.SpecStyle.spec_of_ok hd hdn

open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Database in
@[local step]
private theorem duration_gt_spec {dnanos : core.time.Duration → Nat}
    (hpc : DurationPartialCmpSpec dnanos) (a b : core.time.Duration) :
    core.cmp.PartialOrd.gt.trait_default core.time.Duration.Insts.CoreCmpPartialOrdDuration a b
      ⦃ (r : Bool) => r = decide (dnanos b < dnanos a) ⦄ := by
  have hpc_eq := hpc a b
  unfold core.cmp.PartialOrd.gt.trait_default core.cmp.PartialOrd.gt.default
    core.cmp.PartialOrd.gt_body
  simp only [hpc_eq, bind_tc_ok, WP.spec_ok, compare, compareOfLessAndEq]
  by_cases hlt : dnanos a < dnanos b
  · simp only [hlt, ↓reduceIte, decide_eq_false (by omega : ¬ dnanos b < dnanos a)]
    decide
  · by_cases heq : dnanos a = dnanos b
    · simp only [heq, Nat.lt_irrefl, ↓reduceIte]
      decide
    · simp only [hlt, heq, ↓reduceIte, decide_eq_true (by omega : dnanos b < dnanos a)]
      decide

open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Database in
@[local step]
private theorem duration_checked_sub_spec {dnanos : core.time.Duration → Nat}
    (hcs : DurationCheckedSubSpec dnanos) (a b : core.time.Duration) (hle : dnanos b ≤ dnanos a) :
    core.time.Duration.checked_sub a b ⦃ (r : Option core.time.Duration) =>
      ∃ d, r = some d ∧ dnanos d + dnanos b = dnanos a ⦄ := by
  obtain ⟨d, hd, hdn⟩ := (hcs a b).1 hle
  exact Keystore2Verify.SpecStyle.spec_of_ok hd ⟨d, rfl, hdn⟩

open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Database std.time in
@[local step]
private theorem system_time_checked_sub_spec {nanos : SystemTime → Int}
    {dnanos : core.time.Duration → Nat} (hsub : SystemTimeCheckedSubSpec nanos dnanos)
    (c : SystemTime) (d : core.time.Duration) :
    SystemTime.checked_sub c d ⦃ (result : Option SystemTime) =>
      (unixNanosMin ≤ nanos c - dnanos d ∧ nanos c - dnanos d ≤ unixNanosMax →
        ∃ t', result = some t' ∧ nanos t' = nanos c - dnanos d) ∧
      (nanos c - dnanos d < unixNanosMin ∨ unixNanosMax < nanos c - dnanos d →
        result = none) ⦄ := by
  by_cases h : unixNanosMin ≤ nanos c - dnanos d ∧ nanos c - dnanos d ≤ unixNanosMax
  · obtain ⟨t', ht', ht'n⟩ := (hsub c d).1 h
    exact Keystore2Verify.SpecStyle.spec_of_ok ht' ⟨fun _ => ⟨t', rfl, ht'n⟩, by omega⟩
  · have hout : nanos c - dnanos d < unixNanosMin ∨ unixNanosMax < nanos c - dnanos d := by omega
    exact Keystore2Verify.SpecStyle.spec_of_ok ((hsub c d).2 hout)
      ⟨fun h' => absurd h' h, fun _ => rfl⟩

open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Database std.time in
@[local step]
private theorem system_time_checked_add_spec {nanos : SystemTime → Int}
    {dnanos : core.time.Duration → Nat} (hadd : SystemTimeCheckedAddSpec nanos dnanos)
    (c : SystemTime) (d : core.time.Duration) :
    SystemTime.checked_add c d ⦃ (result : Option SystemTime) =>
      (unixNanosMin ≤ nanos c + dnanos d ∧ nanos c + dnanos d ≤ unixNanosMax →
        ∃ t', result = some t' ∧ nanos t' = nanos c + dnanos d) ∧
      (nanos c + dnanos d < unixNanosMin ∨ unixNanosMax < nanos c + dnanos d →
        result = none) ⦄ := by
  by_cases h : unixNanosMin ≤ nanos c + dnanos d ∧ nanos c + dnanos d ≤ unixNanosMax
  · obtain ⟨t', ht', ht'n⟩ := (hadd c d).1 h
    exact Keystore2Verify.SpecStyle.spec_of_ok ht' ⟨fun _ => ⟨t', rfl, ht'n⟩, by omega⟩
  · have hout : nanos c + dnanos d < unixNanosMin ∨ unixNanosMax < nanos c + dnanos d := by omega
    exact Keystore2Verify.SpecStyle.spec_of_ok ((hadd c d).2 hout)
      ⟨fun h' => absurd h' h, fun _ => rfl⟩

open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Database in
private theorem option_and_then_some_spec {T U F : Type}
    {inst : core.ops.function.FnOnce F T (Option U)} {p : Option U → Prop}
    (hand : OptionAndThenSpec inst) (x : T) (f : F) (hcall : inst.call_once f x ⦃ p ⦄) :
    core.option.Option.and_then inst (some x) f ⦃ p ⦄ := by
  rw [hand.2 x f]
  exact hcall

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
  unfold from_millis_epoch
  step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::DateTime}::to_millis_epoch`**

exact: `to_millis_epoch` never fails and returns the stored number. -/
@[step]
theorem to_millis_epoch_spec (self : database.DateTime) :
    to_millis_epoch self ⦃ (result : Std.I64) =>
      result = self ⦄ := by
  unfold to_millis_epoch
  step*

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
  have hnow' := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hnow
  unfold now
  step as ⟨t', ht'⟩
  subst t'
  step as ⟨ep, hep_eq, hep_nanos⟩
  step as ⟨r, hr_eq, hr⟩
  cases r with
  | Err e' =>
    step as ⟨cf, hcf⟩
    subst hcf
    step*
  | Ok d =>
    step as ⟨cf, hcf⟩
    subst hcf
    have ht : 0 ≤ nanos t := by omega
    have hdiv : (dnanos d / 1000000 : Int) = nanos t / 1000000 := by omega
    have hu128 : dnanos d / 1000000 ≤ Std.U128.max := by
      by_cases hfit : nanos t / 1000000 ≤ Std.I64.max
      · have : (Std.I64.max : Int) ≤ (Std.U128.max : Int) := by scalar_tac
        omega
      · have := hmsfit ht (by omega)
        omega
    have := hms ht
    have := hc ht
    step
    step as ⟨r1, hr1⟩
    cases r1 with
    | Ok v =>
      step as ⟨cf1, hcf1⟩
      subst hcf1
      step*
      exact ⟨ht, by omega, by omega⟩
    | Err e' =>
      step as ⟨cf1, hcf1⟩
      subst hcf1
      step*

end keystore2.database.DateTime

namespace keystore2.database.DateTime.Insts.CoreConvertTryFromSystemTimeDateTimeError
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open std.time

/-- **Spec theorem for
`keystore2::database::{impl core::convert::TryFrom<std::time::SystemTime,
keystore2::database::DateTimeError> for keystore2::database::DateTime}::try_from`**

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
  unfold try_from
  step as ⟨ep, hep_eq, hep_nanos⟩
  step as ⟨r, hr_eq, hr⟩
  cases r with
  | Err e' =>
    step as ⟨cf, hcf⟩
    subst hcf
    step*
  | Ok d =>
    step as ⟨cf, hcf⟩
    subst hcf
    have ht : 0 ≤ nanos t := by omega
    have hdiv : (dnanos d / 1000000 : Int) = nanos t / 1000000 := by omega
    have hu128 : dnanos d / 1000000 ≤ Std.U128.max := by
      by_cases hfit : nanos t / 1000000 ≤ Std.I64.max
      · have : (Std.I64.max : Int) ≤ (Std.U128.max : Int) := by scalar_tac
        omega
      · have := hmsfit ht (by omega)
        omega
    have := hms ht
    have := hc ht
    step
    step as ⟨r1, hr1⟩
    cases r1 with
    | Ok v =>
      step as ⟨cf1, hcf1⟩
      subst hcf1
      step*
      exact ⟨ht, by omega, by omega⟩
    | Err e' =>
      step as ⟨cf1, hcf1⟩
      subst hcf1
      step*

end keystore2.database.DateTime.Insts.CoreConvertTryFromSystemTimeDateTimeError

namespace keystore2.database.DateTime.Insts.CoreConvertTryIntoSystemTimeDateTimeError
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open std.time
open database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleDurationOptionSystemTime → fnOnceSub
open database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure_1.Insts
  renaming CoreOpsFunctionFnOnceTupleDurationOptionSystemTime → fnOnceAdd

/-- **Spec theorem for
`keystore2::database::{impl core::convert::TryInto<std::time::SystemTime,
keystore2::database::DateTimeError> for keystore2::database::DateTime}::try_into`**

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
  have hnow' := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hnow
  unfold try_into
  step as ⟨t', ht'⟩
  subst t'
  step as ⟨ep, hep_eq, hep_nanos⟩
  step as ⟨r, hr_eq, hr⟩
  cases r with
  | Err e' =>
    step as ⟨cf, hcf⟩
    subst hcf
    step*
  | Ok val =>
    step as ⟨cf, hcf⟩
    subst hcf
    have ht : 0 ≤ nanos t := by omega
    have := hu ht
    step as ⟨r1, hr1⟩
    cases r1 with
    | Err e' =>
      step as ⟨cf1, hcf1⟩
      subst hcf1
      step*
    | Ok u =>
      step as ⟨cf1, hcf1⟩
      subst hcf1
      have hs : 0 ≤ self.val := by omega
      have hself_max : self.val ≤ Std.I64.max := by scalar_tac
      have hrange : unixNanosMin ≤ self.val * 1000000 ∧ self.val * 1000000 ≤ unixNanosMax := by
        unfold unixNanosMin unixNanosMax
        have : Std.I64.max = 2 ^ 63 - 1 := by scalar_tac
        omega
      have := hfm ht hs
      have := hpc ht hs
      step as ⟨te, hte⟩
      step as ⟨b, hb⟩
      split
      · rename_i hbt
        have hlt : self.val * 1000000 < nanos t := by
          have := of_decide_eq_true (hb.symm.trans hbt); omega
        step with duration_checked_sub_spec (hcs ht hs) val te (by omega) as ⟨o, diff, ho, hdiff⟩
        subst ho
        step with option_and_then_some_spec (hand ht hs hlt) diff t
          (system_time_checked_sub_spec (hsub ht hs hlt) t diff) as ⟨o1, ho1, _⟩
        obtain ⟨t', ht', ht'n⟩ := ho1 (by omega) (by omega)
        subst ht'
        step as ⟨r2, hr2⟩
        subst hr2
        step as ⟨cf2, hcf2⟩
        subst hcf2
        step*
      · rename_i hbf
        have hle : nanos t ≤ self.val * 1000000 := by
          have hbf' : b = false := Bool.eq_false_iff.mpr hbf
          have := of_decide_eq_false (hb.symm.trans hbf'); omega
        step with duration_checked_sub_spec (hcs ht hs) te val (by omega) as ⟨o, diff, ho, hdiff⟩
        subst ho
        step with option_and_then_some_spec (hand1 ht hs hle) diff t
          (system_time_checked_add_spec (hadd ht hs hle) t diff) as ⟨o1, ho1, _⟩
        obtain ⟨t', ht', ht'n⟩ := ho1 (by omega) (by omega)
        subst ht'
        step as ⟨r2, hr2⟩
        subst hr2
        step as ⟨cf2, hcf2⟩
        subst hcf2
        step*

end keystore2.database.DateTime.Insts.CoreConvertTryIntoSystemTimeDateTimeError

namespace keystore2.database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure.Insts
namespace CoreOpsFunctionFnOnceTupleDurationOptionSystemTime
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open std.time

/-- **Spec theorem for
`keystore2::database::{impl core::convert::TryInto<std::time::SystemTime,
keystore2::database::DateTimeError> for keystore2::database::DateTime}::try_into::{impl
core::ops::function::FnOnce<(core::time::Duration,), core::option::Option<std::time::SystemTime>>
for keystore2::database::{impl core::convert::TryInto<std::time::SystemTime,
keystore2::database::DateTimeError> for
keystore2::database::DateTime}::try_into::{closure}<'_0>}::call_once`**

conditional: the closure `|d| now.checked_sub(d)` that `try_into` passes to `Option::and_then`
on the earlier branch (database.rs:463), called at its translated `call_once` with the captured
clock reading `c` and any duration `tupled_args`, returns `Some` of the time `tupled_args` before
`c` when that time is in the range of a Unix `SystemTime`, and `None` otherwise. Because
`SystemTime::checked_sub` is left opaque by extraction, the result comes directly from its contract
(`SystemTimeCheckedSubSpec`). The closure goes
to the opaque `and_then`, so it has its own statement; `OptionAndThenSpec` (a hypothesis of
`try_into_spec` on that branch) is the assumption about that call. Hypothesis: the contract for
opaque `SystemTime::checked_sub` (`SystemTimeCheckedSubSpec`).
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
  unfold call_once
  step*

end CoreOpsFunctionFnOnceTupleDurationOptionSystemTime
end keystore2.database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure.Insts

namespace keystore2.database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure_1.Insts
namespace CoreOpsFunctionFnOnceTupleDurationOptionSystemTime
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open std.time

/-- **Spec theorem for
`keystore2::database::{impl core::convert::TryInto<std::time::SystemTime,
keystore2::database::DateTimeError> for keystore2::database::DateTime}::try_into::{impl
core::ops::function::FnOnce<(core::time::Duration,), core::option::Option<std::time::SystemTime>>
for keystore2::database::{impl core::convert::TryInto<std::time::SystemTime,
keystore2::database::DateTimeError> for
keystore2::database::DateTime}::try_into::{closure#1}<'_0>}::call_once`**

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
  unfold call_once
  step*

end CoreOpsFunctionFnOnceTupleDurationOptionSystemTime
end keystore2.database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure_1.Insts
