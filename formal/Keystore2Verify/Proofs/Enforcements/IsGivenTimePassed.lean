/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.SpecStyle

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

/-! A KeyMint `DATE` tag carries a 64-bit unsigned count of milliseconds since 1970-01-01 00:00:00
UTC (AOSP
`hardware/interfaces/security/keymint/aidl/android/hardware/security/keymint/TagType.aidl`,
`DATE = 6 << 28`). Because AIDL has no unsigned integer types, `KeyParameterValue::DateTime`
(`KeyParameterValue.aidl:51`) carries the bit pattern in a signed `i64`, and keystore2 handles
`DATE` alongside `ULONG` (`legacy_blob.rs:580`, `sw_keyblob.rs:542`). The unsigned 64-bit
millisecond value of `given_time : Std.I64` is `given_time.val % 2 ^ 64`. For any clock reading up
to `Std.I64.max` ms after the epoch, comparing `duration.as_millis()` against `given_time as u128`
agrees with comparing `nanos st / 1000000` against `given_time.val % 2 ^ 64`. -/

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::Enforcements}::is_given_time_passed`**

boundary(SystemTime::now): the statement pins the clock reading `st` (one read, idealisation
I3).
conditional: if the clock reads a time at or after the epoch (at most `Std.I64.max` ms) and the
flag is set, `is_given_time_passed` returns whether the whole milliseconds since the epoch
(`nanos st / 1000000`) are at least the unsigned 64-bit KeyMint `DATE` value
(`given_time.val % 2 ^ 64`). Hypotheses: the clock returns `st`, with `0 ≤ nanos st` and
`nanos st / 1000000 ≤ Std.I64.max`; the assumptions about `SystemTime::UNIX_EPOCH`,
`duration_since` and `Duration::as_millis` (`Database.UnixEpochSpec`,
`Database.DurationSinceSpec`, `Database.DurationAsMillisSpec`) for the views `nanos` and `dnanos`.
Intent: the doc comment enforcements.rs:664-665 (whether the time now since the epoch is greater
than, or equal to when the flag is set, the given time in milliseconds), the KeyMint `DATE`
definition (AOSP
`hardware/interfaces/security/keymint/aidl/android/hardware/security/keymint/TagType.aidl`,
64-bit unsigned milliseconds since 1 Jan 1970), and the callers enforcements.rs:508-527
(`ACTIVE_DATETIME`, inclusive: a key is not yet valid before its activation date). -/
theorem is_given_time_passed_inclusive (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos) (hms : Database.DurationAsMillisSpec dnanos)
    (given_time : Std.I64) (st : SystemTime) (hnow : SystemTime.now = ok st) (h0 : 0 ≤ nanos st)
    (hfit : nanos st / 1000000 ≤ Std.I64.max) :
    enforcements.Enforcements.is_given_time_passed given_time true ⦃ (result : Bool) =>
      result = decide (nanos st / 1000000 ≥ given_time.val % 2 ^ 64) ⦄ := by
  obtain ⟨ep, hep_ok, hep0⟩ := hep
  obtain ⟨d, hd_ok, hd_val⟩ := (hds st ep).1 (by omega)
  have hms_bound : dnanos d / 1000000 ≤ Std.U128.max := by
    have : (Std.I64.max : Int) ≤ Std.U128.max := by scalar_tac
    omega
  obtain ⟨m, hm_ok, hm_val⟩ := hms d hms_bound
  unfold enforcements.Enforcements.is_given_time_passed
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hnow as ⟨st', hst'⟩
  subst hst'
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hep_ok as ⟨ep', hep'⟩
  subst hep'
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hd_ok as ⟨dur, hdur⟩
  subst hdur
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hm_ok as ⟨ts, hts⟩
  subst hts
  step*
  have hcast : (IScalar.hcast .U128 given_time).val = (given_time.val % 2 ^ 128).toNat := by
    simp [UScalarTy.U128_numBits_eq]
  have hgb := given_time.hBounds
  simp only [IScalarTy.I64_numBits_eq] at hgb
  have himax : Std.I64.max = 2 ^ 63 - 1 := by scalar_tac
  have hm_int : (ts.val : Int) = nanos st' / 1000000 := by omega
  change decide (i.val ≤ ts.val) = decide (nanos st' / 1000000 ≥ given_time.val % 2 ^ 64)
  rw [i_post, hcast]
  by_cases hneg : 0 ≤ given_time.val
  · have h128 : given_time.val % 2 ^ 128 = given_time.val :=
      Int.emod_eq_of_lt hneg (by omega)
    have h64 : given_time.val % 2 ^ 64 = given_time.val :=
      Int.emod_eq_of_lt hneg (by omega)
    rw [h128, h64]
    exact decide_eq_decide.mpr (by omega)
  · have h128 : given_time.val % 2 ^ 128 = given_time.val + 2 ^ 128 := by omega
    have h64 : given_time.val % 2 ^ 64 = given_time.val + 2 ^ 64 := by omega
    rw [h128, h64]
    exact decide_eq_decide.mpr (by omega)

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::Enforcements}::is_given_time_passed`**

boundary(SystemTime::now): the statement pins the clock reading `st` (one read, idealisation
I3).
conditional: if the clock reads a time at or after the epoch (at most `Std.I64.max` ms) and the
flag is clear, `is_given_time_passed` returns whether the whole milliseconds since the epoch
(`nanos st / 1000000`) are greater than the unsigned 64-bit KeyMint `DATE` value
(`given_time.val % 2 ^ 64`). Hypotheses: those of `is_given_time_passed_inclusive`.
Intent: the doc comment enforcements.rs:664-665, the KeyMint `DATE` definition (AOSP
`hardware/interfaces/security/keymint/aidl/android/hardware/security/keymint/TagType.aidl`,
64-bit unsigned milliseconds since 1 Jan 1970), and the callers enforcements.rs:508-527
(`ORIGINATION_EXPIRE_DATETIME` and `USAGE_EXPIRE_DATETIME`, exclusive: a key whose expiry date has
passed is expired). -/
theorem is_given_time_passed_exclusive (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos) (hms : Database.DurationAsMillisSpec dnanos)
    (given_time : Std.I64) (st : SystemTime) (hnow : SystemTime.now = ok st) (h0 : 0 ≤ nanos st)
    (hfit : nanos st / 1000000 ≤ Std.I64.max) :
    enforcements.Enforcements.is_given_time_passed given_time false ⦃ (result : Bool) =>
      result = decide (nanos st / 1000000 > given_time.val % 2 ^ 64) ⦄ := by
  obtain ⟨ep, hep_ok, hep0⟩ := hep
  obtain ⟨d, hd_ok, hd_val⟩ := (hds st ep).1 (by omega)
  have hms_bound : dnanos d / 1000000 ≤ Std.U128.max := by
    have : (Std.I64.max : Int) ≤ Std.U128.max := by scalar_tac
    omega
  obtain ⟨m, hm_ok, hm_val⟩ := hms d hms_bound
  unfold enforcements.Enforcements.is_given_time_passed
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hnow as ⟨st', hst'⟩
  subst hst'
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hep_ok as ⟨ep', hep'⟩
  subst hep'
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hd_ok as ⟨dur, hdur⟩
  subst hdur
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hm_ok as ⟨ts, hts⟩
  subst hts
  step*
  have hcast : (IScalar.hcast .U128 given_time).val = (given_time.val % 2 ^ 128).toNat := by
    simp [UScalarTy.U128_numBits_eq]
  have hgb := given_time.hBounds
  simp only [IScalarTy.I64_numBits_eq] at hgb
  have himax : Std.I64.max = 2 ^ 63 - 1 := by scalar_tac
  have hm_int : (ts.val : Int) = nanos st' / 1000000 := by omega
  change decide (i.val < ts.val) = decide (nanos st' / 1000000 > given_time.val % 2 ^ 64)
  rw [i_post, hcast]
  by_cases hneg : 0 ≤ given_time.val
  · have h128 : given_time.val % 2 ^ 128 = given_time.val :=
      Int.emod_eq_of_lt hneg (by omega)
    have h64 : given_time.val % 2 ^ 64 = given_time.val :=
      Int.emod_eq_of_lt hneg (by omega)
    rw [h128, h64]
    exact decide_eq_decide.mpr (by omega)
  · have h128 : given_time.val % 2 ^ 128 = given_time.val + 2 ^ 128 := by omega
    have h64 : given_time.val % 2 ^ 64 = given_time.val + 2 ^ 64 := by omega
    rw [h128, h64]
    exact decide_eq_decide.mpr (by omega)

end Keystore2Verify.Enforcements

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open std.time
open core.time

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::Enforcements}::is_given_time_passed`**

boundary(SystemTime::now): the statement pins the clock reading `st` (one read, idealisation
I3).
conditional: covers both pre-epoch (`nanos st < 0`) and post-epoch (`0 ≤ nanos st`) clock
readings. If the clock reads a time before the epoch, `is_given_time_passed` returns `false` for
every `given_time` and flag `is_given_time_inclusive`. If the clock reads a time at or after the
epoch, `is_given_time_passed` compares the `u128` millisecond count returned by
`Duration::as_millis` against `given_time as u128` (`given_time.val % 2 ^ 128`), using `≥` when
`is_given_time_inclusive` is `true` and `>` when `false`; under `Database.DurationAsMillisSpec`
with `nanos st / 1000000 ≤ Std.U128.max`, this equals comparing `nanos st / 1000000` against
`given_time.val % 2 ^ 128`. Hypotheses: the clock returns `st`; the assumptions about
`SystemTime::UNIX_EPOCH` and `duration_since` (`Database.UnixEpochSpec`,
`Database.DurationSinceSpec`); and that `Duration::as_millis` returns when `duration_since`
succeeds.
Intent: the doc comment enforcements.rs:664-665 (whether the time now since the epoch is greater
than, or equal to when the flag is set, the given time in milliseconds), the KeyMint `DATE`
definition (AOSP
`hardware/interfaces/security/keymint/aidl/android/hardware/security/keymint/TagType.aidl`), and
the callers enforcements.rs:508-527 (`ACTIVE_DATETIME`, `ORIGINATION_EXPIRE_DATETIME`,
`USAGE_EXPIRE_DATETIME`). -/
@[step]
theorem is_given_time_passed_spec (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos)
    (given_time : Std.I64) (is_given_time_inclusive : Bool) (st : SystemTime)
    (hnow : SystemTime.now = ok st)
    (hasm : ∀ ep d, SystemTime.UNIX_EPOCH = ok ep →
      SystemTime.duration_since st ep = ok (.Ok d) →
      ∃ ts, Duration.as_millis d = ok ts) :
    is_given_time_passed given_time is_given_time_inclusive ⦃ (result : Bool) =>
      if nanos st < 0 then
        result = false
      else
        (∀ ep d ts, SystemTime.UNIX_EPOCH = ok ep →
          SystemTime.duration_since st ep = ok (.Ok d) →
          Duration.as_millis d = ok ts →
          result = if is_given_time_inclusive then
            decide ((ts.val : Int) ≥ given_time.val % 2 ^ 128)
          else
            decide ((ts.val : Int) > given_time.val % 2 ^ 128)) ∧
        (Database.DurationAsMillisSpec dnanos →
          nanos st / 1000000 ≤ Std.U128.max →
          result = if is_given_time_inclusive then
            decide (nanos st / 1000000 ≥ given_time.val % 2 ^ 128)
          else
            decide (nanos st / 1000000 > given_time.val % 2 ^ 128)) ⦄ := by
  obtain ⟨ep, hep_ok, hep0⟩ := hep
  unfold is_given_time_passed
  by_cases hneg : nanos st < 0
  · obtain ⟨e, hds_err⟩ := (hds st ep).2 (by omega)
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hnow as ⟨st', hst'⟩
    subst hst'
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hep_ok as ⟨ep', hep'⟩
    subst hep'
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hds_err as ⟨dur, hdur⟩
    subst hdur
    step*
  · obtain ⟨d, hd_ok, hd_val⟩ := (hds st ep).1 (by omega)
    obtain ⟨ts, hts_ok⟩ := hasm ep d hep_ok hd_ok
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hnow as ⟨st', hst'⟩
    subst st'
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hep_ok as ⟨ep', hep'⟩
    subst ep'
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hd_ok as ⟨dur, hdur⟩
    subst dur
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hts_ok as ⟨ts', hts'⟩
    subst ts'
    have hcast : (IScalar.hcast .U128 given_time).val = (given_time.val % 2 ^ 128).toNat := by
      simp [UScalarTy.U128_numBits_eq]
    have hmod_nn : 0 ≤ given_time.val % 2 ^ 128 := Int.emod_nonneg _ (by decide)
    have hbranch : ∀ (r : Bool),
        (if is_given_time_inclusive then
          r = decide ((IScalar.hcast .U128 given_time).val ≤ ts.val)
        else
          r = decide ((IScalar.hcast .U128 given_time).val < ts.val)) →
        (if nanos st < 0 then
          r = false
        else
          (∀ ep0 d0 ts0, SystemTime.UNIX_EPOCH = ok ep0 →
            SystemTime.duration_since st ep0 = ok (.Ok d0) →
            Duration.as_millis d0 = ok ts0 →
            r = if is_given_time_inclusive then
              decide ((ts0.val : Int) ≥ given_time.val % 2 ^ 128)
            else
              decide ((ts0.val : Int) > given_time.val % 2 ^ 128)) ∧
          (Database.DurationAsMillisSpec dnanos →
            nanos st / 1000000 ≤ Std.U128.max →
            r = if is_given_time_inclusive then
              decide (nanos st / 1000000 ≥ given_time.val % 2 ^ 128)
            else
              decide (nanos st / 1000000 > given_time.val % 2 ^ 128))) := by
      intro r hr
      simp only [hneg, ↓reduceIte]
      have hr_ts : r = if is_given_time_inclusive then
          decide ((ts.val : Int) ≥ given_time.val % 2 ^ 128)
        else
          decide ((ts.val : Int) > given_time.val % 2 ^ 128) := by
        cases is_given_time_inclusive <;> simp only [↓reduceIte, Bool.false_eq_true] at hr ⊢ <;>
          rw [hr, hcast] <;> exact decide_eq_decide.mpr (by omega)
      refine ⟨?_, ?_⟩
      · intro ep0 d0 ts0 hep0' hd0' hts0'
        rw [hep_ok] at hep0'; obtain rfl := Result.ok_injective hep0'
        rw [hd_ok] at hd0'; obtain rfl := core.result.Result.Ok.inj (Result.ok_injective hd0')
        rw [hts_ok] at hts0'; obtain rfl := Result.ok_injective hts0'
        exact hr_ts
      · intro hms hfit
        have hms_b : dnanos d / 1000000 ≤ Std.U128.max := by omega
        obtain ⟨m, hm_ok, hm_val⟩ := hms d hms_b
        rw [hts_ok] at hm_ok; obtain rfl := Result.ok_injective hm_ok
        have hts_int : (ts.val : Int) = nanos st / 1000000 := by omega
        rw [hr_ts, hts_int]
    cases is_given_time_inclusive
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step
      · exact hbranch _ (by simp [i_post])
    · simp only [↓reduceIte]
      step
      · exact hbranch _ (by simp [i_post])

end keystore2.enforcements.Enforcements
