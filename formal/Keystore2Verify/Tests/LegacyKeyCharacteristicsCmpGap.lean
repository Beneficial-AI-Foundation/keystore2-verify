/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.LegacyBlob.LegacyKeyCharacteristics

/-!
# Regression test: `LegacyKeyCharacteristics::cmp_spec` scoped vector-comparison premise

When comparing `Cache [KeySize 128]` with itself, `LegacyKeyCharacteristics::cmp` calls
`Vec::cmp` on `vec128` and never compares unrelated variants such as `KeyPurpose`. The previous
specification required a global element comparator `∀ x y, kpOrdInst.cmp x y = ok (c x y)`; the
tightened specification states the `Vec::cmp` outcome directly on the compared vectors.
-/

namespace Keystore2Verify.Tests.LegacyKeyCharacteristicsCmpGap
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCmpOrd → kpOrdInst

private def kp128 : key_parameter.KeyParameter := ⟨.KeySize 128#i32, 100#i32⟩
private def kpPurp : key_parameter.KeyParameter := ⟨.KeyPurpose 0#i32, 0#i32⟩
private def vec128 : alloc.vec.Vec key_parameter.KeyParameter :=
  alloc.vec.Vec.from [kp128] (by scalar_tac)
private def trivOrd (_ _ : key_parameter.KeyParameter) : Ordering := .eq

/-- The previous global element-order precondition fails on `Cache [kp128]` when `kpOrdInst.cmp`
fails on an unused variant. -/
theorem old_pre_rejected
    (hfail : kpOrdInst.cmp kpPurp kpPurp = fail .panic) :
    ¬ (characteristicsIndex (.Cache vec128) = characteristicsIndex (.Cache vec128) →
        lkcList (.Cache vec128) ≠ [] → lkcList (.Cache vec128) ≠ [] →
        ∀ x y, kpOrdInst.cmp x y = ok (trivOrd x y)) := by
  intro hold
  have hne : lkcList (.Cache vec128) ≠ [] := by
    simp only [lkcList, vec128, alloc.vec.Vec.from_val, ne_eq, reduceCtorEq, not_false_eq_true]
  have h := hold rfl hne hne kpPurp kpPurp
  rw [hfail] at h
  simp at h

/-- The tightened `Vec::cmp` precondition holds directly on `Cache [kp128]`. -/
theorem new_pre_accepted
    (hvec : alloc.vec.Vec.Insts.CoreCmpOrd.cmp alloc.alloc.Global kpOrdInst vec128 vec128 =
      ok .eq) :
    ∀ a b,
      ((legacy_blob.LegacyKeyCharacteristics.Cache vec128 = .Cache a ∧
        legacy_blob.LegacyKeyCharacteristics.Cache vec128 = .Cache b) ∨
       (legacy_blob.LegacyKeyCharacteristics.Cache vec128 = .File a ∧
        legacy_blob.LegacyKeyCharacteristics.Cache vec128 = .File b)) →
      alloc.vec.Vec.Insts.CoreCmpOrd.cmp alloc.alloc.Global kpOrdInst a b =
        ok (Keystore2Verify.LegacyBlob.lexOrd trivOrd a.val b.val) := by
  intro a b hsame
  rcases hsame with ⟨ha, hb⟩ | ⟨ha, _⟩
  · cases ha
    cases hb
    simpa [vec128, Keystore2Verify.LegacyBlob.lexOrd, trivOrd] using hvec
  · cases ha

/-- Concrete witness that `hfail` and `hvec` are simultaneously satisfiable. -/
theorem premises_satisfiable :
    ∃ (cmpElem : key_parameter.KeyParameter → key_parameter.KeyParameter → Result Ordering)
      (cmpVec : alloc.vec.Vec key_parameter.KeyParameter →
        alloc.vec.Vec key_parameter.KeyParameter → Result Ordering),
      cmpElem kpPurp kpPurp = fail .panic ∧ cmpVec vec128 vec128 = ok .eq :=
  ⟨fun x y => match x.value, y.value with
     | .KeyPurpose _, .KeyPurpose _ => fail .panic
     | _, _ => ok .eq,
   fun _ _ => ok .eq, rfl, rfl⟩

end Keystore2Verify.Tests.LegacyKeyCharacteristicsCmpGap
