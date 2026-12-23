/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.LegacyImporter.AugmentLegacyCharacteristics

/-!
# Regression test: `augment_legacy_characteristics_file_with_key_characteristics_spec`

When `from_km` and `legacy` are empty, the function never compares parameter values and never
calls `core.mem.size_of`. The previous specification demanded both global `∀ a b, valueEqInst.eq`
and an unconditional `size_of` / capacity triple; the tightened specification scopes `heq` to
reachable pairs and bounds only the resulting vector length by `Usize.max`.
-/

namespace Keystore2Verify.Tests.AugmentLegacyCharacteristicsGap
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.LegacyImporter
open key_parameter.KeyParameterValue.Insts renaming
  CoreCmpPartialEqKeyParameterValue → valueEqInst

private def vecEmpty : alloc.vec.Vec key_parameter.KeyParameter :=
  alloc.vec.Vec.from [] (Nat.zero_le _)

private def trivEqv (_ _ : key_parameter.KeyParameterValue) : Bool := false

/-- The previous global value-equality precondition fails on empty inputs whenever an unused
variant's equality fails. -/
theorem old_pre_rejected
    (hfail : valueEqInst.eq (.KeyPurpose 0#i32) (.KeyPurpose 0#i32) = fail .panic) :
    ¬ (∀ a b, valueEqInst.eq a b = ok (trivEqv a b)) := by
  intro hold
  have h := hold (.KeyPurpose 0#i32) (.KeyPurpose 0#i32)
  rw [hfail] at h
  simp at h

/-- The tightened reachable-pair and length preconditions hold unconditionally on empty
inputs. -/
theorem new_pre_accepted :
    (∀ y x,
      (y ∈ vecEmpty.val ∧ x ∈ vecEmpty.val ∨
       ∃ (i j : Nat) (_hi : i < vecEmpty.val.length) (hj : j < vecEmpty.val.length),
         i < j ∧ y = vecEmpty.val[i] ∧ x = vecEmpty.val[j]) →
      valueEqInst.eq y.value x.value = ok (trivEqv y.value x.value)) ∧
    (augmentList trivEqv vecEmpty.val vecEmpty.val).length ≤ Std.Usize.max := by
  refine ⟨fun _ _ h => ?_, ?_⟩
  · rcases h with ⟨_, hx⟩ | ⟨_, _, _, hj, _⟩
    · simp only [vecEmpty, alloc.vec.Vec.from_val, List.not_mem_nil] at hx
    · simp only [vecEmpty, alloc.vec.Vec.from_val, List.length_nil, Nat.not_lt_zero] at hj
  · simp only [vecEmpty, alloc.vec.Vec.from_val, augmentList, List.length_nil]
    exact Nat.zero_le _

/-- Concrete witness that `hfail` is satisfiable. -/
theorem premises_satisfiable :
    ∃ (eqVal : key_parameter.KeyParameterValue → key_parameter.KeyParameterValue → Result Bool),
      eqVal (.KeyPurpose 0#i32) (.KeyPurpose 0#i32) = fail .panic :=
  ⟨fun _ _ => fail .panic, rfl⟩

end Keystore2Verify.Tests.AugmentLegacyCharacteristicsGap
