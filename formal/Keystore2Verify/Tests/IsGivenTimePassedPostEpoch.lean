/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Enforcements.IsGivenTimePassed
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Regression test: `Enforcements::is_given_time_passed` post-epoch coverage

The previous `@[step]` statement of `is_given_time_passed_spec` restricted its
domain to pre-epoch clock readings (`nanos st < 0`), excluding post-epoch
readings (`0 ≤ nanos st`) such as activation-time equality (`100 ms` vs `100`,
inclusive) and strict expiration checks (`false`).

This file checks:
1. The previous precondition rejects a `100 ms` post-epoch clock reading.
2. The updated `is_given_time_passed_spec` accepts that reading and derives
   both activation-time equality (`true`) and strict expiration comparison
   directly from the spec.
3. The external-call premises used by the test are jointly satisfiable.
-/

namespace Keystore2Verify.Tests.IsGivenTimePassedPostEpoch
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Enforcements
open std.time core.time

/-- Against the previous statement: a post-epoch clock reading (`100 ms`) fails
the old pre-epoch precondition `nanos st < 0`. -/
theorem old_pre_rejects_post_epoch (nanos : SystemTime → Int) (st : SystemTime)
    (h100 : nanos st = 100000000) : ¬ (nanos st < 0) := by
  omega

/-- Against the updated statement: a post-epoch clock reading (`100 ms`) meets
the new precondition and derives `true` for inclusive comparison against `100`
directly from `is_given_time_passed_spec`. -/
theorem new_spec_accepts_post_epoch_inclusive (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos) (hms : Database.DurationAsMillisSpec dnanos)
    (st : SystemTime) (hnow : SystemTime.now = ok st) (h100 : nanos st = 100000000) :
    (∀ ep d, SystemTime.UNIX_EPOCH = ok ep →
      SystemTime.duration_since st ep = ok (.Ok d) →
      ∃ ts, Duration.as_millis d = ok ts) ∧
    enforcements.Enforcements.is_given_time_passed 100#i64 true ⦃ fun r => r = true ⦄ := by
  have hasm : ∀ ep d, SystemTime.UNIX_EPOCH = ok ep →
      SystemTime.duration_since st ep = ok (.Ok d) →
      ∃ ts, Duration.as_millis d = ok ts := by
    intro ep d hep' hd'
    obtain ⟨ep0, hep0_ok, hep0⟩ := hep
    rw [hep0_ok] at hep'; obtain rfl := Result.ok_injective hep'
    obtain ⟨d0, hd0_ok, hd0_val⟩ := (hds st ep0).1 (by omega)
    rw [hd0_ok] at hd'; obtain rfl := core.result.Result.Ok.inj (Result.ok_injective hd')
    have h100u : (100 : Nat) ≤ Std.U128.max := by scalar_tac
    obtain ⟨m, hm_ok, _⟩ := hms d0 (by omega)
    exact ⟨m, hm_ok⟩
  refine ⟨hasm, WP.spec_mono
    (enforcements.Enforcements.is_given_time_passed_spec nanos dnanos hep hds
      100#i64 true st hnow hasm) ?_⟩
  intro r hr
  have hnotneg : ¬ (nanos st < 0) := by omega
  simp only [hnotneg, ↓reduceIte] at hr
  have hfit : nanos st / 1000000 ≤ Std.U128.max := by
    have : (Std.U128.max : Int) ≥ 100 := by scalar_tac
    omega
  have hr' := hr.2 hms hfit
  rw [hr', h100]; decide

/-- Against the updated statement: for any non-negative millisecond threshold,
exclusive comparison (`is_given_time_inclusive = false`) triggers strictly after
the threshold millisecond, proved from `is_given_time_passed_spec` alone. -/
theorem new_spec_proves_exclusive_strict (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos) (hms : Database.DurationAsMillisSpec dnanos)
    (given_time : Std.I64) (hgt_nn : 0 ≤ given_time.val) (st : SystemTime)
    (hnow : SystemTime.now = ok st) (h0 : 0 ≤ nanos st)
    (hfit : nanos st / 1000000 ≤ Std.U128.max) :
    enforcements.Enforcements.is_given_time_passed given_time false
      ⦃ fun r => r = decide (nanos st / 1000000 > given_time.val) ⦄ := by
  have hasm : ∀ ep d, SystemTime.UNIX_EPOCH = ok ep →
      SystemTime.duration_since st ep = ok (.Ok d) →
      ∃ ts, Duration.as_millis d = ok ts := by
    intro ep d hep' hd'
    obtain ⟨ep0, hep0_ok, hep0⟩ := hep
    rw [hep0_ok] at hep'; obtain rfl := Result.ok_injective hep'
    obtain ⟨d0, hd0_ok, hd0_val⟩ := (hds st ep0).1 (by omega)
    rw [hd0_ok] at hd'; obtain rfl := core.result.Result.Ok.inj (Result.ok_injective hd')
    obtain ⟨m, hm_ok, _⟩ := hms d0 (by omega)
    exact ⟨m, hm_ok⟩
  exact WP.spec_mono
    (enforcements.Enforcements.is_given_time_passed_spec nanos dnanos hep hds
      given_time false st hnow hasm) fun r hr => by
      have hnotneg : ¬ (nanos st < 0) := by omega
      simp only [hnotneg, ↓reduceIte] at hr
      have hr' := hr.2 hms hfit
      have hgb := given_time.hBounds
      simp only [IScalarTy.I64_numBits_eq] at hgb
      have hmod : given_time.val % 2 ^ 128 = given_time.val :=
        Int.emod_eq_of_lt hgt_nn (by omega)
      rw [hmod] at hr'
      exact hr'

/-- Concrete witness that the time-assumption shapes and post-epoch reading
(`100 ms`) used in the tests above are jointly satisfiable. -/
theorem premises_satisfiable :
    Database.UnixEpochAssumption (Tm := Int) (fun x => x) (ok (0 : Int)) ∧
    Database.DurationSinceAssumption (Tm := Int) (Du := Nat) (E := Unit) (fun x => x) (fun x => x)
      (fun a b => if b ≤ a then ok (.Ok (a - b).toNat) else ok (.Err ())) ∧
    Database.DurationAsMillisAssumption (Du := Nat) (fun x => x)
      (fun d => if h : d / 1000000 ≤ Std.U128.max then
        ok (Std.U128.ofNatCore (d / 1000000) (by scalar_tac)) else fail Error.panic) ∧
    (100000000 : Int) = 100000000 := by
  refine ⟨⟨0, rfl, rfl⟩, ?_, ?_, rfl⟩
  · intro a b
    refine ⟨fun h => by dsimp only at h; exact ⟨(a - b).toNat, by simp [h], by dsimp only; omega⟩,
            fun h => by dsimp only at h; exact ⟨(), by simp [show ¬ (b ≤ a) by omega]⟩⟩
  · intro d h
    refine ⟨Std.U128.ofNatCore (d / 1000000) (by scalar_tac), ?_, ?_⟩
    · simp only [h, ↓reduceDIte]
    · simp [Std.U128.ofNatCore]

end Keystore2Verify.Tests.IsGivenTimePassedPostEpoch
