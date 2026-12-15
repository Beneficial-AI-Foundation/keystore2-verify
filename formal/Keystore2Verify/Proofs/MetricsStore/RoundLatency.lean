import Keystore2Verify.Specs.Defs.MetricsStore
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorem for `keystore2::metrics_store::round_latency`

`round_latency` rounds a latency in milliseconds, capped at `i32::MAX`, to a value that
keeps useful precision and limits the number of different atom objects.

Source: "keystore2/src/metrics_store.rs"
-/

namespace keystore2.metrics_store
open Aeneas Aeneas.Std Result
open Keystore2Verify.MetricsStore

/-- **Spec theorem for `keystore2::metrics_store::round_latency`**

conditional: `round_latency` never fails and returns `roundLatencyNat n`, where `n` is the
number of whole milliseconds of the duration (`millis`): `n` is capped at `i32::MAX`, then rounded
to the nearest multiple of 5 (up to 10 ms), 10 (up to 100 ms) or half the largest power of ten at
most the capped value (above that), halves rounding up. The result fits in an `i32`. Hypotheses: the
assumption about `Duration::as_millis` (for the observation `millis`); the millisecond count of
`latency` fits in a `u128`, the result type of `as_millis` (every `Duration` has fewer than `2^75`
milliseconds); only when the capped value is above 100 ms, the only case that calls them: the
assumptions about `u32::ilog10` and `u32::pow` (up to 100 ms the step is the literal 5 or 10).
Intent: the doc comment metrics_store.rs:787-792 (latency is rounded to a value that keeps useful
precision, following OperationLatency.aidl) and the code metrics_store.rs:794-801. -/
@[step]
theorem round_latency_spec (latency : core.time.Duration) (millis : core.time.Duration → Nat)
    (hms : DurationAsMillisSpec millis) (hmsfit : millis latency ≤ Std.U128.max)
    (hil : 100 < min (millis latency) (2 ^ 31 - 1) → U32Ilog10Spec)
    (hpow : 100 < min (millis latency) (2 ^ 31 - 1) → U32PowSpec) :
    round_latency latency ⦃ (result : Std.I32) =>
      result.val = (roundLatencyNat (millis latency) : Int) ⦄ := by
  obtain ⟨i, hi, hiv⟩ := hms latency hmsfit
  unfold round_latency
  simp only [hi, bind_ok]
  set hi1 : Std.U128 := IScalar.hcast .U128 core.num.I32.MAX
  have hi1_val : hi1.val = 2 ^ 31 - 1 := by decide
  obtain ⟨i2, hi2, hi2v⟩ : ∃ i2, core.cmp.impls.OrdU128.clamp i 0#u128 hi1 = ok i2 ∧
      i2.val = min (millis latency) (2 ^ 31 - 1) := by
    unfold core.cmp.impls.OrdU128.clamp UScalar.clamp
    by_cases hgt : hi1 < i
    · refine ⟨hi1, by simp [massert]; intro h; exfalso; scalar_tac, ?_⟩
      have : hi1.val < i.val := by scalar_tac
      omega
    · refine ⟨i, by simp [massert]; intro h; exfalso; scalar_tac, ?_⟩
      have : i.val ≤ hi1.val := by scalar_tac
      omega
  simp only [lift, bind_ok, hi2]
  set ms : Std.U32 := UScalar.cast .U32 i2
  have hms_val : ms.val = min (millis latency) (2 ^ 31 - 1) := by
    have : i2.val ≤ U32.max := by rw [hi2v]; scalar_tac
    have hcast : (UScalar.cast .U32 i2).val = i2.val := by scalar_tac
    rw [← hi2v]; exact hcast
  have h0le : 0#u32 ≤ ms := by scalar_tac
  simp only [h0le, ↓reduceIte]
  have hstep : ∃ step : Std.U32,
      (if ms ≤ 10#u32 then ok 5#u32
       else if 11#u32 ≤ ms then
         if ms ≤ 100#u32 then ok 10#u32
         else do let i3 ← core.num.U32.ilog10 ms; let i4 ← core.num.U32.pow 10#u32 i3; i4 / 2#u32
       else do let i3 ← core.num.U32.ilog10 ms; let i4 ← core.num.U32.pow 10#u32 i3; i4 / 2#u32) =
      ok step ∧ step.val = latencyStep ms.val ∧
      0 < step.val ∧ ms.val + step.val / 2 < 2 ^ 32 ∧
      (ms.val + step.val / 2) / step.val * step.val ≤ 2 ^ 31 - 1 := by
    by_cases h10 : ms.val ≤ 10
    · have h10' : ms ≤ 10#u32 := by scalar_tac
      refine ⟨5#u32, by simp [h10'], by simp [latencyStep, h10], by decide,
        by simp; omega, by simp; omega⟩
    · have hn10 : ¬ (ms ≤ 10#u32) := by scalar_tac
      have h11 : 11#u32 ≤ ms := by scalar_tac
      by_cases h100 : ms.val ≤ 100
      · have h100' : ms ≤ 100#u32 := by scalar_tac
        refine ⟨10#u32, by simp [hn10, h11, h100'], by simp [latencyStep, h10, h100],
          by decide, by simp; omega, by simp; omega⟩
      · have hn100 : ¬ (ms ≤ 100#u32) := by scalar_tac
        have hgt100 : 100 < min (millis latency) (2 ^ 31 - 1) := by omega
        obtain ⟨e, he, hev⟩ := hil hgt100 ms (by omega)
        have he_ge : 2 ≤ e.val := by
          rw [hev]
          have : Nat.log 10 100 ≤ Nat.log 10 ms.val := Nat.log_mono_right (by omega)
          have hlog100 : Nat.log 10 100 = 2 := by decide
          omega
        have he_le : e.val ≤ 9 := by
          rw [hev]
          have hlt10 : ms.val < 10 ^ 10 := by omega
          have := Nat.log_lt_of_lt_pow (by omega) hlt10
          omega
        obtain ⟨i4, hi4, hi4v⟩ := hpow hgt100 e he_ge he_le
        obtain ⟨st, hst, hstv⟩ := UScalar.div_spec (x := i4) (y := 2#u32) (by decide)
        have hstv' : st.val = 10 ^ Nat.log 10 ms.val / 2 := by
          rw [hstv, hi4v, hev]; rfl
        have hpow_ge : 100 ≤ 10 ^ Nat.log 10 ms.val := by
          have : 10 ^ 2 ≤ 10 ^ Nat.log 10 ms.val := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hpow_le : 10 ^ Nat.log 10 ms.val ≤ ms.val := Nat.pow_log_le_self 10 (by omega)
        have hround_le : (ms.val + st.val / 2) / st.val * st.val ≤ 2 ^ 31 - 1 := by
          by_cases he9 : Nat.log 10 ms.val = 9
          · rw [he9] at hstv'
            have : st.val = 500000000 := by omega
            rw [this]; omega
          · have he_le8 : Nat.log 10 ms.val ≤ 8 := by omega
            have hms_lt : ms.val < 10 ^ 9 := by
              have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 10) ms.val
              have h2 : 10 ^ (Nat.log 10 ms.val + 1) ≤ 10 ^ 9 :=
                Nat.pow_le_pow_right (by decide) (by omega)
              omega
            have hmul_le : (ms.val + st.val / 2) / st.val * st.val ≤ ms.val + st.val / 2 :=
              Nat.div_mul_le_self _ _
            omega
        refine ⟨st, by simp [hn10, h11, hn100, he, hi4, hst], ?_, by omega, by omega, hround_le⟩
        simp [latencyStep, h10, h100, hstv']
  obtain ⟨step, hstep_eq, hstep_val, hstep_pos, hsum_lt, hround_le⟩ := hstep
  simp only [hstep_eq, bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := UScalar.div_spec (x := step) (y := 2#u32) (by decide)
  obtain ⟨i4, hi4, hi4v⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
    (UScalar.add_spec (x := ms) (y := i3) (by rw [hi3v]; scalar_tac))
  obtain ⟨i5, hi5, hi5v⟩ := UScalar.div_spec (x := i4) (y := step) (by omega)
  obtain ⟨rounded_ms, hrm, hrmv⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
    (UScalar.mul_spec (x := i5) (y := step) (by
      rw [hi5v, hi4v, hi3v]
      have : (ms.val + step.val / 2) / step.val * step.val ≤ ms.val + step.val / 2 :=
        Nat.div_mul_le_self _ _
      scalar_tac))
  simp only [hi3, bind_ok, hi4, hi5, hrm]
  refine Keystore2Verify.SpecStyle.spec_of_ok rfl ?_
  have hrmv' : rounded_ms.val = roundLatencyNat (millis latency) := by
    rw [hrmv, hi5v, hi4v, hi3v, hstep_val, roundLatencyNat, hms_val]
    rfl
  rw [← hrmv']
  have hle_i32 : rounded_ms.val ≤ 2 ^ 31 - 1 := by
    rw [hrmv, hi5v, hi4v, hi3v]; exact hround_le
  rw [UScalar.hcast_val_eq]
  change Int.bmod (rounded_ms.val : Int) (2 ^ 32) = (rounded_ms.val : Int)
  rw [Int.bmod_eq_of_le] <;> omega

end keystore2.metrics_store
