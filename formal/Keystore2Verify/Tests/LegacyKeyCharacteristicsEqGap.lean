/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.LegacyBlob.LegacyKeyCharacteristics

/-!
# Regression test: `LegacyKeyCharacteristics::eq_spec` scoped element premise

When comparing `Cache [KeySize 128]` with itself, `LegacyKeyCharacteristics::eq` never compares
unrelated `KeyParameterValue` variants such as `KeyPurpose`. The previous specification demanded
`∀ x y, ...` globally whenever the vectors were non-empty; the tightened specification quantifies
only over aligned indices whose preceding prefixes agree.
-/

namespace Keystore2Verify.Tests.LegacyKeyCharacteristicsEqGap
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCmpPartialEqKeyParameter → kpEqInst

private def kp128 : key_parameter.KeyParameter := ⟨.KeySize 128#i32, 100#i32⟩
private def kpPurp : key_parameter.KeyParameter := ⟨.KeyPurpose 0#i32, 0#i32⟩
private def vec128 : alloc.vec.Vec key_parameter.KeyParameter :=
  alloc.vec.Vec.from [kp128] (by scalar_tac)

/-- The previous global precondition fails on `Cache [kp128]` when equality on an unused variant
fails. -/
theorem old_pre_rejected
    (hfail : kpEqInst.eq kpPurp kpPurp = fail .panic) :
    ¬ (characteristicsIndex (.Cache vec128) = characteristicsIndex (.Cache vec128) →
        (lkcList (.Cache vec128)).length = (lkcList (.Cache vec128)).length →
        lkcList (.Cache vec128) ≠ [] →
        ∀ x y, ∃ r, kpEqInst.eq x y = ok r ∧ (r = true ↔ x = y)) := by
  intro hold
  have hne : lkcList (.Cache vec128) ≠ [] := by
    simp only [lkcList, vec128, alloc.vec.Vec.from_val, ne_eq, reduceCtorEq, not_false_eq_true]
  obtain ⟨r, hr, _⟩ := hold rfl rfl hne kpPurp kpPurp
  rw [hfail] at hr
  simp at hr

/-- The tightened prefix-scoped precondition holds on `Cache [kp128]` from `kp128 == kp128`
alone. -/
theorem new_pre_accepted
    (hok : kpEqInst.eq kp128 kp128 = ok true) :
    characteristicsIndex (.Cache vec128) = characteristicsIndex (.Cache vec128) →
      (lkcList (.Cache vec128)).length = (lkcList (.Cache vec128)).length →
      ∀ i (_h1 : i < (lkcList (.Cache vec128)).length)
        (_h2 : i < (lkcList (.Cache vec128)).length),
        (lkcList (.Cache vec128)).take i = (lkcList (.Cache vec128)).take i →
        ∃ r, kpEqInst.eq ((lkcList (.Cache vec128))[i]) ((lkcList (.Cache vec128))[i]) = ok r ∧
          (r = true ↔ (lkcList (.Cache vec128))[i] = (lkcList (.Cache vec128))[i]) := by
  intro _ _ i h1 _ _
  have hi : i = 0 := by
    simp only [lkcList, vec128, alloc.vec.Vec.from_val, List.length_singleton] at h1
    omega
  subst hi
  exact ⟨true, hok, Iff.intro (fun _ => rfl) (fun _ => rfl)⟩

/-- Concrete witness that `hfail` and `hok` are simultaneously satisfiable. -/
theorem premises_satisfiable :
    ∃ (eqFn : key_parameter.KeyParameter → key_parameter.KeyParameter → Result Bool),
      eqFn kpPurp kpPurp = fail .panic ∧ eqFn kp128 kp128 = ok true :=
  ⟨fun x y => match x.value, y.value with
    | .KeyPurpose _, .KeyPurpose _ => fail .panic
    | _, _ => ok true, rfl, rfl⟩

end Keystore2Verify.Tests.LegacyKeyCharacteristicsEqGap
