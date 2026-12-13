import Keystore2Verify.Specs.Defs.MetricsStore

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
  sorry

end keystore2.metrics_store
