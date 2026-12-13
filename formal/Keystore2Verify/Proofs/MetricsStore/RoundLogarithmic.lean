import Keystore2Verify.Specs.Defs.MetricsStore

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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

end Keystore2Verify.MetricsStore
