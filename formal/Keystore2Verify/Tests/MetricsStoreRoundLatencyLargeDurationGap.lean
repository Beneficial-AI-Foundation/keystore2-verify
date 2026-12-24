/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.MetricsStore.RoundLatency

/-!
# Regression test: `metrics_store::round_latency` closes the `hmsfit` coverage gap

The previous `MetricsStore.DurationAsMillisAssumption` was guarded by `millis d ≤ Std.U128.max`,
which forced `round_latency_spec` to carry an extra `hmsfit` path premise that returning runs
under abstract observers did not imply. Removing that guard from
`MetricsStore.DurationAsMillisAssumption` eliminates `hmsfit` from `round_latency_spec` and
derives the `u128` range bound directly from the contract.
-/

namespace Keystore2Verify.Tests.MetricsStoreRoundLatencyLargeDurationGap
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.MetricsStore

/-- Under the previous guarded `DurationAsMillis` shape, an observer returning `U128.max + 1`
satisfied the guarded contract vacuously while failing the previous `hmsfit` precondition. -/
theorem old_pre_fails_at_large_observer :
    let millisHuge : core.time.Duration → Nat := fun _ => Std.U128.max + 1
    let oldAsMillis : core.time.Duration → Result Std.U128 := fun _ => ok 0#u128
    (∀ d, millisHuge d ≤ Std.U128.max → ∃ m, oldAsMillis d = ok m ∧ m.val = millisHuge d) ∧
    ∀ d, ¬ (millisHuge d ≤ Std.U128.max) :=
  ⟨fun _ h => absurd h (Nat.not_succ_le_self _), fun _ h => Nat.not_succ_le_self _ h⟩

/-- Under the strengthened unguarded `DurationAsMillisSpec`, every duration automatically
satisfies `millis latency ≤ Std.U128.max`, closing the coverage gap. -/
theorem new_assumps_imply_u128_fit
    (millis : core.time.Duration → Nat) (hms : DurationAsMillisSpec millis)
    (latency : core.time.Duration) :
    millis latency ≤ Std.U128.max := by
  obtain ⟨m, _, hmv⟩ := hms latency
  have hm_le : m.val ≤ Std.U128.max := by scalar_tac
  omega

/-- The strengthened `round_latency_spec` applies directly without any `hmsfit` premise. -/
theorem new_spec_applies_without_hmsfit
    (latency : core.time.Duration) (millis : core.time.Duration → Nat)
    (hms : DurationAsMillisSpec millis)
    (h15 : millis latency = 15) :
    metrics_store.round_latency latency ⦃ (result : Std.I32) => result.val = 20 ⦄ :=
  WP.spec_mono
    (metrics_store.round_latency_spec latency millis hms
      (fun h => by rw [h15] at h; omega)
      (fun h => by rw [h15] at h; omega))
    fun _ hr => by
      rw [hr, h15]
      decide

/-- Concrete bounded duration-observer model witnessing that the strengthened
`MetricsStore.DurationAsMillisAssumption` is satisfiable. -/
theorem premises_satisfiable :
    ∃ (millis : core.time.Duration → Nat) (as_millis : core.time.Duration → Result Std.U128),
      DurationAsMillisAssumption millis as_millis ∧
      ∀ d, millis d = 15 :=
  ⟨fun _ => 15, fun _ => ok 15#u128, fun _ => ⟨15#u128, rfl, rfl⟩, fun _ => rfl⟩

end Keystore2Verify.Tests.MetricsStoreRoundLatencyLargeDurationGap
