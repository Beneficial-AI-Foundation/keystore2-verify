/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.MetricsStore
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `keystore2::metrics_store::round_latency`

`round_latency` rounds a latency in milliseconds, capped at `i32::MAX`, to a value that
keeps useful precision and limits the number of different atom objects.

Source: "keystore2/src/metrics_store.rs"
-/

namespace keystore2.metrics_store
open Aeneas Aeneas.Std Result
open Keystore2Verify.MetricsStore

private theorem clamp_u128_zero_spec (x hi : Std.U128) :
    core.cmp.impls.OrdU128.clamp x 0#u128 hi
      ⦃ (r : Std.U128) => r.val = min x.val hi.val ⦄ := by
  unfold core.cmp.impls.OrdU128.clamp UScalar.clamp
  step*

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
  have h_ms : ∀ d, millis d ≤ Std.U128.max →
      core.time.Duration.as_millis d ⦃ (m : Std.U128) => m.val = millis d ⦄ :=
    fun d hd => Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hms d hd)
  unfold round_latency
  step as ⟨i, hiv⟩
  step as ⟨i1, hi1v⟩
  have hi1_val : i1.val = 2 ^ 31 - 1 := by rw [hi1v]; decide
  step with clamp_u128_zero_spec as ⟨i2, hi2v⟩
  step as ⟨ms, hmsv⟩
  have hms_val : ms.val = min (millis latency) (2 ^ 31 - 1) := by
    have : i2.val ≤ U32.max := by rw [hi2v, hiv, hi1_val]; scalar_tac
    rw [hmsv, ← hiv, ← hi1_val, ← hi2v]
    scalar_tac
  have h0le : 0#u32 ≤ ms := by scalar_tac
  simp only [h0le, ↓reduceIte]
  have hst :
      (if ms ≤ 10#u32 then ok 5#u32
       else if 11#u32 ≤ ms then
         if ms ≤ 100#u32 then ok 10#u32
         else do
           let i3 ← core.num.U32.ilog10 ms
           let i4 ← core.num.U32.pow 10#u32 i3
           i4 / 2#u32
       else do
         let i3 ← core.num.U32.ilog10 ms
         let i4 ← core.num.U32.pow 10#u32 i3
         i4 / 2#u32)
        ⦃ (st : Std.U32) =>
          st.val = latencyStep ms.val ∧ 0 < st.val ∧ ms.val + st.val / 2 < 2 ^ 32 ∧
          (ms.val + st.val / 2) / st.val * st.val ≤ 2 ^ 31 - 1 ⦄ := by
    split
    · step*
      refine ⟨by simp only [latencyStep, show ms.val ≤ 10 by scalar_tac, ↓reduceIte]; rfl,
        by decide, by scalar_tac, by scalar_tac⟩
    · split
      · split
        · step*
          have hn10 : ¬ ms.val ≤ 10 := by scalar_tac
          have h100 : ms.val ≤ 100 := by scalar_tac
          refine ⟨by simp only [latencyStep, hn10, h100, ↓reduceIte]; rfl,
            by decide, by scalar_tac, by scalar_tac⟩
        · have hgt100 : 100 < min (millis latency) (2 ^ 31 - 1) := by scalar_tac
          have h_il : ∀ v : Std.U32, 101 ≤ v.val →
              core.num.U32.ilog10 v ⦃ (e : Std.U32) => e.val = Nat.log 10 v.val ⦄ :=
            fun v hv => Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hil hgt100 v hv)
          have h_pw : ∀ e : Std.U32, 2 ≤ e.val → e.val ≤ 9 →
              core.num.U32.pow 10#u32 e ⦃ (r : Std.U32) => r.val = 10 ^ e.val ⦄ :=
            fun e h1 h2 => Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hpow hgt100 e h1 h2)
          step as ⟨e, hev⟩
          have he_ge : 2 ≤ e.val := by
            rw [hev]
            have : Nat.log 10 100 ≤ Nat.log 10 ms.val := Nat.log_mono_right (by scalar_tac)
            have hlog100 : Nat.log 10 100 = 2 := by decide
            omega
          have he_le : e.val ≤ 9 := by
            rw [hev]
            have hlt10 : ms.val < 10 ^ 10 := by scalar_tac
            have := Nat.log_lt_of_lt_pow (by omega) hlt10
            omega
          step as ⟨i4, hi4v⟩
          step as ⟨st, hstv⟩
          have hstv' : st.val = 10 ^ Nat.log 10 ms.val / 2 := by rw [hstv, hi4v, hev]
          have hpow_ge : 100 ≤ 10 ^ Nat.log 10 ms.val := by
            have : 10 ^ 2 ≤ 10 ^ Nat.log 10 ms.val := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hpow_le : 10 ^ Nat.log 10 ms.val ≤ ms.val := Nat.pow_log_le_self 10 (by scalar_tac)
          have hround_le : (ms.val + st.val / 2) / st.val * st.val ≤ 2 ^ 31 - 1 := by
            by_cases he9 : Nat.log 10 ms.val = 9
            · rw [he9] at hstv'
              have : st.val = 500000000 := by omega
              rw [this]; scalar_tac
            · have hms_lt : ms.val < 10 ^ 9 := by
                have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 10) ms.val
                have h2 : 10 ^ (Nat.log 10 ms.val + 1) ≤ 10 ^ 9 :=
                  Nat.pow_le_pow_right (by decide) (by omega)
                omega
              have hmul_le : (ms.val + st.val / 2) / st.val * st.val ≤ ms.val + st.val / 2 :=
                Nat.div_mul_le_self _ _
              omega
          have hn10 : ¬ ms.val ≤ 10 := by scalar_tac
          have hn100 : ¬ ms.val ≤ 100 := by scalar_tac
          refine ⟨by simp only [latencyStep, hn10, hn100, ↓reduceIte, hstv'],
            by omega, by scalar_tac, hround_le⟩
      · exfalso; scalar_tac
  step with hst as ⟨st, hst_val, hst_pos, hsum_lt, hround_le⟩
  step as ⟨i3, hi3v⟩
  step as ⟨i4, hi4v⟩
  step as ⟨i5, hi5v⟩
  have hmul_le : i5.val * st.val ≤ ms.val + st.val / 2 := by
    rw [hi5v, hi4v, hi3v]
    exact Nat.div_mul_le_self _ _
  step as ⟨rounded_ms, hrmv⟩
  have hrmv' : rounded_ms.val = roundLatencyNat (millis latency) := by
    rw [hrmv, hi5v, hi4v, hi3v, hst_val, roundLatencyNat, hms_val]
  rw [← hrmv']
  have hle_i32 : rounded_ms.val ≤ 2 ^ 31 - 1 := by
    rw [hrmv, hi5v, hi4v, hi3v]; exact hround_le
  rw [UScalar.hcast_val_eq]
  change Int.bmod (rounded_ms.val : Int) (2 ^ 32) = (rounded_ms.val : Int)
  rw [Int.bmod_eq_of_le] <;> omega

end keystore2.metrics_store
