import Keystore2Verify.Specs.Defs.MetricsStore
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorem for `keystore2::metrics_store::round_logarithmic`

`round_logarithmic` rounds a value to a bucket that keeps relative precision and limits
the number of different atom objects: values up to a threshold are not rounded, larger
values are rounded to a step that depends on the decade of the value.

Source: "keystore2/src/metrics_store.rs"
-/

namespace keystore2.metrics_store
open Aeneas Aeneas.Std Result
open Keystore2Verify.MetricsStore

/-- **Spec theorem for `keystore2::metrics_store::round_logarithmic`**

exact: if `val ≤ no_round_threshold`, `round_logarithmic` returns `val` unchanged, read as an
`i64`. The cast is a wrapping cast: a `val` above `i64::MAX` gives the negative number
`val - 2^64`.
conditional: if `val > no_round_threshold`, `round_logarithmic` returns `val` rounded to the
nearest multiple of the step (halves round up), capped at `i64::MAX` (`roundLogRounded`).
Hypotheses, only when `val > no_round_threshold`: the assumptions about `u64::ilog10` and
`u64::pow`; `val < 10^19` (values of `10^19` or more: see the separate open statement
`round_logarithmic_high_bucket`); and, for the values below `10^19`, the three conditions without
which the function panics: `buckets_per_decade ≠ 0` (`round_logarithmic_zero_buckets`), the step
is not 0 (`round_logarithmic_zero_step`) and `val` plus half the step fits in a `u64`
(`round_logarithmic_sum_overflow`). -/
@[step]
theorem round_logarithmic_spec (val : Std.U64) (buckets_per_decade : Std.U32)
    (min_step no_round_threshold : Std.U64)
    (h_ilog10 : no_round_threshold.val < val.val → U64Ilog10Spec)
    (h_pow : no_round_threshold.val < val.val → U64PowSpec)
    (h_val : no_round_threshold.val < val.val → val.val < 10 ^ 19)
    (h_buckets : no_round_threshold.val < val.val → 0 < buckets_per_decade.val)
    (h_step : no_round_threshold.val < val.val →
      0 < roundLogStep val.val buckets_per_decade.val min_step.val)
    (h_sum : no_round_threshold.val < val.val →
      val.val + roundLogStep val.val buckets_per_decade.val min_step.val / 2 < 2 ^ 64) :
    round_logarithmic val buckets_per_decade min_step no_round_threshold
      ⦃ (result : Std.I64) =>
      (val.val ≤ no_round_threshold.val → result.val =
        if val.val ≤ 2 ^ 63 - 1 then (val.val : Int) else (val.val : Int) - 2 ^ 64) ∧
      (no_round_threshold.val < val.val → result.val =
        (min (roundLogRounded val.val buckets_per_decade.val min_step.val)
          (2 ^ 63 - 1) : Nat)) ⦄ := by
  unfold round_logarithmic
  by_cases hle : val.val ≤ no_round_threshold.val
  · have hle' : val ≤ no_round_threshold := by scalar_tac
    simp only [hle', ↓reduceIte]
    refine Keystore2Verify.SpecStyle.spec_of_ok rfl ⟨fun _ => ?_, fun hgt => by omega⟩
    rw [UScalar.hcast_val_eq]
    change Int.bmod (val.val : Int) (2 ^ 64) = _
    split_ifs with h
    · rw [Int.bmod_eq_of_le] <;> omega
    · have hv_lt : val.val < 2 ^ 64 := by scalar_tac
      have h1 : (val.val : Int) = ((val.val : Int) - 2 ^ 64) + ((2 ^ 64 : Nat) : Int) := by omega
      rw [h1, Int.add_bmod_right, Int.bmod_eq_of_le] <;> omega
  · have hgt : no_round_threshold.val < val.val := by omega
    have hnle : ¬ (val ≤ no_round_threshold) := by scalar_tac
    have hv_lt := h_val hgt
    have hb_pos := h_buckets hgt
    have hst_pos := h_step hgt
    have hsum_lt := h_sum hgt
    obtain ⟨exp, hexp, hexpv⟩ := h_ilog10 hgt val (by omega)
    have hexp_le : exp.val ≤ 18 := by
      rw [hexpv]
      have := Nat.log_lt_of_lt_pow (by omega) hv_lt
      omega
    obtain ⟨i, hi, hiv⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (UScalar.add_spec (x := exp) (y := 1#u32) (by scalar_tac))
    have hi_le : i.val ≤ 19 := by scalar_tac
    have hi_pos : 1 ≤ i.val := by scalar_tac
    have hpow_lt : 10 ^ i.val < 2 ^ 64 := by
      have : 10 ^ i.val ≤ 10 ^ 19 := Nat.pow_le_pow_right (by decide) hi_le
      omega
    obtain ⟨i1, hi1, hi1v⟩ := (h_pow hgt i hi_pos (by omega)).1 hpow_lt
    have hi2v : (UScalar.cast .U64 buckets_per_decade).val = buckets_per_decade.val := by
      scalar_tac
    obtain ⟨st, hst, hstv⟩ :=
      UScalar.div_spec (x := i1) (y := UScalar.cast .U64 buckets_per_decade) (by omega)
    have hst1 : core.cmp.max core.cmp.OrdU64 st min_step = ok (core.cmp.impls.OrdU64.max st min_step) := rfl
    set st1 : Std.U64 := core.cmp.impls.OrdU64.max st min_step
    have hst1_eq : st1.val = roundLogStep val.val buckets_per_decade.val min_step.val := by
      have hmaxv : st1.val = max st.val min_step.val := core.cmp.impls.OrdU64.max_val st min_step
      rw [hmaxv, hstv, hi1v, hiv, hexpv, hi2v, roundLogStep]
      rfl
    obtain ⟨i3, hi3, hi3v⟩ := UScalar.div_spec (x := st1) (y := 2#u64) (by decide)
    obtain ⟨i4, hi4, hi4v⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (UScalar.add_spec (x := val) (y := i3) (by rw [hi3v, hst1_eq]; scalar_tac))
    obtain ⟨i5, hi5, hi5v⟩ := UScalar.div_spec (x := i4) (y := st1) (by omega)
    obtain ⟨rounded, hrm, hrmv⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (UScalar.mul_spec (x := i5) (y := st1) (by
        rw [hi5v, hi4v, hi3v]
        have : (val.val + st1.val / 2) / st1.val * st1.val ≤ val.val + st1.val / 2 :=
          Nat.div_mul_le_self _ _
        rw [hst1_eq] at this ⊢; scalar_tac))
    have hi7 : core.cmp.min core.cmp.OrdU64 rounded (IScalar.hcast .U64 core.num.I64.MAX) =
        ok (core.cmp.impls.OrdU64.min rounded (IScalar.hcast .U64 core.num.I64.MAX)) := rfl
    set i7 : Std.U64 := core.cmp.impls.OrdU64.min rounded (IScalar.hcast .U64 core.num.I64.MAX)
    simp only [hnle, ↓reduceIte, hexp, bind_ok, hi, hi1, lift, hst, hst1, hi3, hi4, hi5, hrm, hi7]
    refine Keystore2Verify.SpecStyle.spec_of_ok rfl ⟨fun hle2 => by omega, fun _ => ?_⟩
    have hi6v : (IScalar.hcast .U64 core.num.I64.MAX).val = 2 ^ 63 - 1 := by decide
    have hi7v : i7.val = min rounded.val (IScalar.hcast .U64 core.num.I64.MAX).val :=
      core.cmp.impls.OrdU64.min_val rounded _
    have hi7v' : i7.val = min (roundLogRounded val.val buckets_per_decade.val min_step.val) (2 ^ 63 - 1) := by
      rw [hi7v, hrmv, hi5v, hi4v, hi3v, hst1_eq, hi6v, roundLogRounded]
      rfl
    have hi7_le : i7.val ≤ 2 ^ 63 - 1 := by rw [hi7v']; exact Nat.min_le_right _ _
    rw [← hi7v', UScalar.hcast_val_eq]
    change Int.bmod (i7.val : Int) (2 ^ 64) = (i7.val : Int)
    rw [Int.bmod_eq_of_le] <;> omega

end keystore2.metrics_store

namespace Keystore2Verify.MetricsStore
open Aeneas Aeneas.Std Result keystore2

/-- conditional: if `val > no_round_threshold`, `val < 10^19` and `buckets_per_decade = 0`,
`round_logarithmic` fails with a division by zero. Hypotheses: the assumptions about
`u64::ilog10` and `u64::pow`. -/
theorem round_logarithmic_zero_buckets (hil : U64Ilog10Spec) (hpow : U64PowSpec)
    (val : Std.U64) (buckets_per_decade : Std.U32) (min_step no_round_threshold : Std.U64)
    (hgt : no_round_threshold.val < val.val) (hval : val.val < 10 ^ 19)
    (hb : buckets_per_decade.val = 0) :
    metrics_store.round_logarithmic val buckets_per_decade min_step no_round_threshold =
      fail Error.divisionByZero := by
  have hnle : ¬ (val ≤ no_round_threshold) := by scalar_tac
  obtain ⟨exp, hexp, hexpv⟩ := hil val (by omega)
  have hexp_le : exp.val ≤ 18 := by
    rw [hexpv]; have := Nat.log_lt_of_lt_pow (by omega) hval; omega
  obtain ⟨i, hi, hiv⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
    (UScalar.add_spec (x := exp) (y := 1#u32) (by scalar_tac))
  have hi_le : i.val ≤ 19 := by scalar_tac
  have hi_pos : 1 ≤ i.val := by scalar_tac
  have hpow_lt : 10 ^ i.val < 2 ^ 64 := by
    have : 10 ^ i.val ≤ 10 ^ 19 := Nat.pow_le_pow_right (by decide) hi_le
    omega
  obtain ⟨i1, hi1, _⟩ := (hpow i hi_pos (by omega)).1 hpow_lt
  have hb0 : UScalar.cast .U64 buckets_per_decade = 0#u64 := by
    apply UScalar.val_eq_imp
    scalar_tac
  have hdiv : i1 / 0#u64 = fail Error.divisionByZero := by
    simp [HDiv.hDiv, UScalar.div]
  unfold metrics_store.round_logarithmic
  simp [hnle, hexp, hi, hi1, lift, hb0, hdiv]

/-- conditional: if `val > no_round_threshold`, `val < 10^19`, `buckets_per_decade ≠ 0` and the step
is 0 (`min_step = 0` and `10^(e+1) < buckets_per_decade`), `round_logarithmic` fails with a
division by zero. Hypotheses: the assumptions about `u64::ilog10` and `u64::pow`. -/
theorem round_logarithmic_zero_step (hil : U64Ilog10Spec) (hpow : U64PowSpec)
    (val : Std.U64) (buckets_per_decade : Std.U32) (min_step no_round_threshold : Std.U64)
    (hgt : no_round_threshold.val < val.val) (hval : val.val < 10 ^ 19)
    (hb : 0 < buckets_per_decade.val)
    (hstep : roundLogStep val.val buckets_per_decade.val min_step.val = 0) :
    metrics_store.round_logarithmic val buckets_per_decade min_step no_round_threshold =
      fail Error.divisionByZero := by
  have hnle : ¬ (val ≤ no_round_threshold) := by scalar_tac
  obtain ⟨exp, hexp, hexpv⟩ := hil val (by omega)
  have hexp_le : exp.val ≤ 18 := by
    rw [hexpv]; have := Nat.log_lt_of_lt_pow (by omega) hval; omega
  obtain ⟨i, hi, hiv⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
    (UScalar.add_spec (x := exp) (y := 1#u32) (by scalar_tac))
  have hi_le : i.val ≤ 19 := by scalar_tac
  have hi_pos : 1 ≤ i.val := by scalar_tac
  have hpow_lt : 10 ^ i.val < 2 ^ 64 := by
    have : 10 ^ i.val ≤ 10 ^ 19 := Nat.pow_le_pow_right (by decide) hi_le
    omega
  obtain ⟨i1, hi1, hi1v⟩ := (hpow i hi_pos (by omega)).1 hpow_lt
  have hi2v : (UScalar.cast .U64 buckets_per_decade).val = buckets_per_decade.val := by scalar_tac
  obtain ⟨st, hst, hstv⟩ :=
    UScalar.div_spec (x := i1) (y := UScalar.cast .U64 buckets_per_decade) (by omega)
  have hst1 : core.cmp.max core.cmp.OrdU64 st min_step = ok (core.cmp.impls.OrdU64.max st min_step) := rfl
  set st1 : Std.U64 := core.cmp.impls.OrdU64.max st min_step
  have hst1_0 : st1 = 0#u64 := by
    apply UScalar.val_eq_imp
    have hmaxv : st1.val = max st.val min_step.val := core.cmp.impls.OrdU64.max_val st min_step
    rw [hmaxv, hstv, hi1v, hiv, hexpv, hi2v]
    simpa [roundLogStep] using hstep
  obtain ⟨z, hi3, hzv⟩ := UScalar.div_spec (x := 0#u64) (y := 2#u64) (by decide)
  have hz0 : z = 0#u64 := by apply UScalar.val_eq_imp; scalar_tac
  subst hz0
  obtain ⟨i4, hi4, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
    (UScalar.add_spec (x := val) (y := 0#u64) (by scalar_tac))
  have hdiv : i4 / 0#u64 = fail Error.divisionByZero := by
    simp [HDiv.hDiv, UScalar.div]
  unfold metrics_store.round_logarithmic
  simp only [hnle, ↓reduceIte, hexp, bind_ok, hi, hi1, lift, hst, hst1, hst1_0, hi3, hi4, hdiv,
    bind_fail]

/-- conditional: if `val > no_round_threshold`, `val < 10^19`, the step is not 0 and `val` plus half
the step does not fit in a `u64`, `round_logarithmic` fails with an integer overflow.
Hypotheses: the assumptions about `u64::ilog10` and `u64::pow`, and `buckets_per_decade ≠ 0`. -/
theorem round_logarithmic_sum_overflow (hil : U64Ilog10Spec) (hpow : U64PowSpec)
    (val : Std.U64) (buckets_per_decade : Std.U32) (min_step no_round_threshold : Std.U64)
    (hgt : no_round_threshold.val < val.val) (hval : val.val < 10 ^ 19)
    (hb : 0 < buckets_per_decade.val)
    (hstep : 0 < roundLogStep val.val buckets_per_decade.val min_step.val)
    (hsum : 2 ^ 64 ≤ val.val + roundLogStep val.val buckets_per_decade.val min_step.val / 2) :
    metrics_store.round_logarithmic val buckets_per_decade min_step no_round_threshold =
      fail Error.integerOverflow := by
  have _ := hstep
  have hnle : ¬ (val ≤ no_round_threshold) := by scalar_tac
  obtain ⟨exp, hexp, hexpv⟩ := hil val (by omega)
  have hexp_le : exp.val ≤ 18 := by
    rw [hexpv]; have := Nat.log_lt_of_lt_pow (by omega) hval; omega
  obtain ⟨i, hi, hiv⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
    (UScalar.add_spec (x := exp) (y := 1#u32) (by scalar_tac))
  have hi_le : i.val ≤ 19 := by scalar_tac
  have hi_pos : 1 ≤ i.val := by scalar_tac
  have hpow_lt : 10 ^ i.val < 2 ^ 64 := by
    have : 10 ^ i.val ≤ 10 ^ 19 := Nat.pow_le_pow_right (by decide) hi_le
    omega
  obtain ⟨i1, hi1, hi1v⟩ := (hpow i hi_pos (by omega)).1 hpow_lt
  have hi2v : (UScalar.cast .U64 buckets_per_decade).val = buckets_per_decade.val := by scalar_tac
  obtain ⟨st, hst, hstv⟩ :=
    UScalar.div_spec (x := i1) (y := UScalar.cast .U64 buckets_per_decade) (by omega)
  have hst1 : core.cmp.max core.cmp.OrdU64 st min_step = ok (core.cmp.impls.OrdU64.max st min_step) := rfl
  set st1 : Std.U64 := core.cmp.impls.OrdU64.max st min_step
  have hst1_eq : st1.val = roundLogStep val.val buckets_per_decade.val min_step.val := by
    have hmaxv : st1.val = max st.val min_step.val := core.cmp.impls.OrdU64.max_val st min_step
    rw [hmaxv, hstv, hi1v, hiv, hexpv, hi2v, roundLogStep]; rfl
  obtain ⟨i3, hi3, hi3v⟩ := UScalar.div_spec (x := st1) (y := 2#u64) (by decide)
  have hover : val + i3 = fail Error.integerOverflow := by
    have hge : 2 ^ 64 ≤ val.val + i3.val := by rw [hi3v, hst1_eq]; exact hsum
    change UScalar.tryMk .U64 (val.val + i3.val) = fail Error.integerOverflow
    unfold UScalar.tryMk UScalar.tryMkOpt
    have : ¬ (val.val + i3.val < 18446744073709551616) := by omega
    simp [this]
  unfold metrics_store.round_logarithmic
  simp only [hnle, ↓reduceIte, hexp, bind_ok, hi, hi1, lift, hst, hst1, hi3, hover, bind_fail]

/-- **Spec theorem for `keystore2::metrics_store::round_logarithmic`**

conditional: in the highest decade, round to the nearest bucket and cap the result at
`i64::MAX`. The streaming metrics callers use ten buckets and a minimum increment of one,
so this decade returns the cap.
open: verification of this intended behaviour is incomplete
Intent: the helper's documentation at metrics_store.rs:767-770, its cap at line 784, and the
streaming metrics calls at lines 761-762. -/
theorem round_logarithmic_high_bucket (hil : U64Ilog10Spec) (hpow : U64PowSpec)
    (val : Std.U64) (buckets_per_decade : Std.U32) (min_step no_round_threshold : Std.U64)
    (hgt : no_round_threshold.val < val.val) (hval : 10 ^ 19 ≤ val.val)
    (hb : 0 < buckets_per_decade.val) :
    metrics_store.round_logarithmic val buckets_per_decade min_step no_round_threshold
      ⦃ (result : Std.I64) =>
      result.val = (min (roundLogRounded val.val buckets_per_decade.val min_step.val)
        (2 ^ 63 - 1) : Nat) ∧
      (buckets_per_decade.val = 10 → min_step.val = 1 → result.val = 2 ^ 63 - 1) ⦄ := by
  sorry

/-- conditional: if `val > no_round_threshold` and `10 ^ 19 ≤ val`, `val.ilog10()` returns `19`
and `10u64.pow(20)` overflows `u64` (`metrics_store.rs:780-781`), so `round_logarithmic` fails
with an integer overflow. Hypotheses: the assumptions about `u64::ilog10` and `u64::pow`. -/
theorem round_logarithmic_high_bucket_overflows (hil : U64Ilog10Spec) (hpow : U64PowSpec)
    (val : Std.U64) (buckets_per_decade : Std.U32) (min_step no_round_threshold : Std.U64)
    (hgt : no_round_threshold.val < val.val) (hval : 10 ^ 19 ≤ val.val) :
    metrics_store.round_logarithmic val buckets_per_decade min_step no_round_threshold =
      fail Error.integerOverflow := by
  have hnle : ¬ (val ≤ no_round_threshold) := by scalar_tac
  obtain ⟨exp, hexp, hexpv⟩ := hil val (by omega)
  have hexp_ge : 19 ≤ exp.val := by
    rw [hexpv]
    have h1 : Nat.log 10 (10 ^ 19) ≤ Nat.log 10 val.val := Nat.log_mono_right hval
    have h2 : Nat.log 10 (10 ^ 19) = 19 := Nat.log_pow (by decide) 19
    omega
  have hexp_le : exp.val ≤ 19 := by
    rw [hexpv]
    have hv_lt : val.val < 10 ^ 20 := by
      have : val.val < 2 ^ 64 := by scalar_tac
      omega
    have := Nat.log_lt_of_lt_pow (by omega) hv_lt
    omega
  have hexp19 : exp.val = 19 := by omega
  obtain ⟨i, hi, hiv⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
    (UScalar.add_spec (x := exp) (y := 1#u32) (by scalar_tac))
  have hi20 : i.val = 20 := by scalar_tac
  have hpow_fail : core.num.U64.pow 10#u64 i = fail Error.integerOverflow :=
    (hpow i (by omega) (by omega)).2 (by rw [hi20]; decide)
  unfold metrics_store.round_logarithmic
  simp only [hnle, ↓reduceIte, hexp, bind_ok, hi, hpow_fail, bind_fail]

end Keystore2Verify.MetricsStore
