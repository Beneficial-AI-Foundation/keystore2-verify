/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Database.DateTime

/-!
# Regression test: `DateTime::try_from` closes the `hmsfit` coverage gap

The previous `Database.DurationAsMillisAssumption` was guarded by
`dnanos d / 1000000 ≤ Std.U128.max`, which forced `DateTime::try_from_spec` to carry an extra
`hmsfit` path premise that returning runs under abstract observers did not imply. Removing that
guard from `Database.DurationAsMillisAssumption` eliminates `hmsfit` from `DateTime::try_from_spec`
and derives the `u128` range bound directly from the contract.
-/

namespace Keystore2Verify.Tests.DateTimeTryFromLargeTimeGap
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Database
open std.time

private theorem u128_fits {n : Nat} (h : n ≤ Std.U128.max) :
    n < 2 ^ UScalarTy.U128.numBits := by
  rw [UScalarTy.U128_numBits_eq,
    show (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 by norm_num]
  rw [Std.U128.max_eq] at h
  omega

/-- Under the previous guarded `DurationAsMillis` shape, a large time observation
`tHuge = (U128.max + 1) * 10^6` satisfied the guarded contract yet failed the previous `hmsfit`
precondition of `DateTime::try_from_spec`. -/
theorem old_pre_fails_at_large_observer :
    let tHuge : Int := ((Std.U128.max : Int) + 1) * 1000000
    let oldAsMillis : Nat → Result Std.U128 := fun d =>
      if h : d / 1000000 ≤ Std.U128.max then
        ok (Std.U128.ofNatCore (d / 1000000) (u128_fits h))
      else ok 0#u128
    (∀ d, d / 1000000 ≤ Std.U128.max →
      ∃ m, oldAsMillis d = ok m ∧ m.val = d / 1000000) ∧
    ¬ (0 ≤ tHuge → Std.I64.max < tHuge / 1000000 → tHuge / 1000000 ≤ Std.U128.max) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro d h
    exact ⟨Std.U128.ofNatCore (d / 1000000) (u128_fits h),
      by simp only [h, _root_.dite_true], Std.U128.ofNatCore_val_eq _⟩
  · intro hfit
    have h0 : 0 ≤ ((Std.U128.max : Int) + 1) * 1000000 := by scalar_tac
    have hgt : Std.I64.max < ((Std.U128.max : Int) + 1) * 1000000 / 1000000 := by
      rw [Int.mul_ediv_cancel _ (by decide)]
      have : (Std.I64.max : Int) < (Std.U128.max : Int) := by scalar_tac
      omega
    have hle := hfit h0 hgt
    rw [Int.mul_ediv_cancel _ (by decide)] at hle
    omega

/-- Under the strengthened unguarded `DurationAsMillisSpec`, every post-epoch time automatically
satisfies `nanos t / 1000000 ≤ Std.U128.max`, closing the coverage gap. -/
theorem new_assumps_imply_u128_fit
    (nanos : SystemTime → Int) (dnanos : core.time.Duration → Nat)
    (hep : UnixEpochSpec nanos) (hds : DurationSinceSpec nanos dnanos)
    (hms : DurationAsMillisSpec dnanos)
    (t : SystemTime) (h0 : 0 ≤ nanos t) :
    nanos t / 1000000 ≤ Std.U128.max := by
  obtain ⟨ep, _, hep0⟩ := hep
  obtain ⟨d, _, hdn⟩ := (hds t ep).1 (by omega)
  obtain ⟨m, _, hmv⟩ := hms d
  have hm_le : m.val ≤ Std.U128.max := by scalar_tac
  omega

/-- The strengthened `DateTime::try_from_spec` applies directly without any `hmsfit` premise. -/
theorem new_spec_applies_without_hmsfit
    (t : SystemTime) (nanos : SystemTime → Int) (dnanos : core.time.Duration → Nat)
    (hep : UnixEpochSpec nanos) (hds : DurationSinceSpec nanos dnanos)
    (hms : 0 ≤ nanos t → DurationAsMillisSpec dnanos)
    (hc : 0 ≤ nanos t → I64TryFromU128Spec)
    (hgt : Std.I64.max < nanos t / 1000000) :
    database.DateTime.Insts.CoreConvertTryFromSystemTimeDateTimeError.try_from t
      ⦃ (result : core.result.Result database.DateTime database.DateTimeError) =>
        ∃ e', result = .Err (.TypeConversion e') ⦄ :=
  WP.spec_mono
    (database.DateTime.Insts.CoreConvertTryFromSystemTimeDateTimeError.try_from_spec
      t nanos dnanos hep hds hms hc) fun r hr => by
    have h0 : 0 ≤ nanos t := by
      have : (0 : Int) < Std.I64.max := by scalar_tac
      omega
    cases r with
    | Ok v =>
      rcases hr with ⟨_, hle, _⟩
      omega
    | Err e =>
      rcases hr with ⟨hlt, _⟩ | ⟨_, _, e', rfl⟩
      · omega
      · exact ⟨e', rfl⟩

/-- Concrete bounded Unix time/duration model witnessing that the strengthened
`DurationAsMillisAssumption` is jointly satisfiable with `UnixEpochAssumption` and
`DurationSinceAssumption`. -/
theorem premises_satisfiable :
    let MTime := {t : Int // unixNanosMin ≤ t ∧ t ≤ unixNanosMax}
    let MDur := {n : Nat // n < 18446744073709551616000000000}
    ∃ (epoch : Result MTime)
      (since : MTime → MTime → Result (core.result.Result MDur Unit))
      (as_millis : MDur → Result Std.U128),
      UnixEpochAssumption Subtype.val epoch ∧
      DurationSinceAssumption Subtype.val Subtype.val since ∧
      DurationAsMillisAssumption Subtype.val as_millis := by
  have hbounds : unixNanosMin = -9223372036854775808000000000 ∧
      unixNanosMax = 9223372036854775807999999999 := by
    unfold unixNanosMin unixNanosMax
    norm_num
  have hfit : ∀ d : {n : Nat // n < 18446744073709551616000000000},
      d.val / 1000000 ≤ Std.U128.max := by
    intro d
    have := d.property
    rw [Std.U128.max_eq]
    omega
  refine ⟨ok ⟨0, by omega⟩,
    fun a b => if b.val ≤ a.val then
      ok (.Ok ⟨(a.val - b.val).toNat, by have := a.property; have := b.property; omega⟩)
    else ok (.Err ()),
    fun d => ok (Std.U128.ofNatCore (d.val / 1000000) (u128_fits (hfit d))),
    ⟨⟨0, by omega⟩, rfl, rfl⟩, ?_, ?_⟩
  · intro a b
    refine ⟨fun h => ⟨⟨(a.val - b.val).toNat, by have := a.property; have := b.property; omega⟩,
        by simp only [h, ↓reduceIte],
        by change ((a.val - b.val).toNat : Int) = a.val - b.val; omega⟩,
      fun h => ⟨(), by simp only [show ¬ b.val ≤ a.val by omega, ↓reduceIte]⟩⟩
  · intro d
    exact ⟨_, rfl, Std.U128.ofNatCore_val_eq _⟩

end Keystore2Verify.Tests.DateTimeTryFromLargeTimeGap
