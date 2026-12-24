/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.LegacyBlob.LegacyKeyCharacteristics

/-!
# Regression test: `LegacyKeyCharacteristics::clone_spec` scoped element premise

When `self` holds only `KeySize 128`, `LegacyKeyCharacteristics::clone` never clones unrelated
`KeyParameterValue` variants such as `KeyPurpose`. The previous specification demanded
`∀ x, kpClone x = ok x` globally whenever the vector was non-empty; the tightened specification
scopes the premise to `x ∈ lkcList self`.
-/

namespace Keystore2Verify.Tests.LegacyKeyCharacteristicsCloneGap
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.LegacyBlob

private def kp128 : key_parameter.KeyParameter := ⟨.KeySize 128#i32, 100#i32⟩
private def kpPurp : key_parameter.KeyParameter := ⟨.KeyPurpose 0#i32, 0#i32⟩
private def vec128 : alloc.vec.Vec key_parameter.KeyParameter :=
  alloc.vec.Vec.from [kp128] (by scalar_tac)

/-- The previous global precondition fails on `Cache [kp128]` when cloning an unused variant
fails. -/
theorem old_pre_rejected
    (hfail : key_parameter.KeyParameter.Insts.CoreCloneClone.clone kpPurp = fail .panic) :
    ¬ (lkcList (.Cache vec128) ≠ [] →
        ∀ x, key_parameter.KeyParameter.Insts.CoreCloneClone.clone x = ok x) := by
  intro hold
  have hne : lkcList (.Cache vec128) ≠ [] := by
    simp only [lkcList, vec128, alloc.vec.Vec.from_val, ne_eq, reduceCtorEq, not_false_eq_true]
  have h := hold hne kpPurp
  rw [hfail] at h
  simp at h

/-- The tightened element-scoped precondition holds on `Cache [kp128]` from cloning `kp128`
alone. -/
theorem new_pre_accepted
    (hok : key_parameter.KeyParameter.Insts.CoreCloneClone.clone kp128 = ok kp128) :
    ∀ x ∈ lkcList (.Cache vec128),
      key_parameter.KeyParameter.Insts.CoreCloneClone.clone x = ok x := by
  intro x hx
  simp only [lkcList, vec128, alloc.vec.Vec.from_val, List.mem_singleton] at hx
  subst hx
  exact hok

/-- Concrete witness that `hfail` and `hok` are simultaneously satisfiable. -/
theorem premises_satisfiable :
    ∃ (cl : key_parameter.KeyParameter → Result key_parameter.KeyParameter),
      cl kpPurp = fail .panic ∧ cl kp128 = ok kp128 :=
  ⟨fun x => match x.value with | .KeyPurpose _ => fail .panic | _ => ok x, rfl, rfl⟩

end Keystore2Verify.Tests.LegacyKeyCharacteristicsCloneGap
