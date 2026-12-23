/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.LegacyBlob.LegacyKeyCharacteristics

/-!
# Regression test: `LegacyKeyCharacteristics::partial_cmp_spec` scoped vector-comparison premise

`LegacyKeyCharacteristics::partial_cmp` delegates to `Ord::cmp` and never compares unrelated
`KeyParameterValue` variants such as `KeyPurpose`. The previous specification inherited the
global element-order premise; the tightened specification states the `Vec::cmp` outcome directly
on the compared vectors.
-/

namespace Keystore2Verify.Tests.LegacyKeyCharacteristicsPartialCmpGap
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCmpOrd → kpOrdInst

private def kp128 : key_parameter.KeyParameter := ⟨.KeySize 128#i32, 100#i32⟩
private def kpPurp : key_parameter.KeyParameter := ⟨.KeyPurpose 0#i32, 0#i32⟩
private def vec128 : alloc.vec.Vec key_parameter.KeyParameter :=
  alloc.vec.Vec.from [kp128] (by scalar_tac)
private def trivOrd (_ _ : key_parameter.KeyParameter) : Ordering := .eq

/-- The previous global element-order precondition fails on `File [kp128]` when `kpOrdInst.cmp`
fails on an unused variant. -/
theorem old_pre_rejected
    (hfail : kpOrdInst.cmp kpPurp kpPurp = fail .panic) :
    ¬ (characteristicsIndex (.File vec128) = characteristicsIndex (.File vec128) →
        lkcList (.File vec128) ≠ [] → lkcList (.File vec128) ≠ [] →
        ∀ x y, kpOrdInst.cmp x y = ok (trivOrd x y)) := by
  intro hold
  have hne : lkcList (.File vec128) ≠ [] := by
    simp only [lkcList, vec128, alloc.vec.Vec.from_val, ne_eq, reduceCtorEq, not_false_eq_true]
  have h := hold rfl hne hne kpPurp kpPurp
  rw [hfail] at h
  simp at h

/-- The tightened `Vec::cmp` precondition holds directly on `File [kp128]`, and
`partial_cmp_spec` yields `some .eq`. -/
theorem new_pre_accepted
    (hvec : alloc.vec.Vec.Insts.CoreCmpOrd.cmp alloc.alloc.Global kpOrdInst vec128 vec128 =
      ok .eq) :
    legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpPartialOrdLegacyKeyCharacteristics.partial_cmp
        (.File vec128) (.File vec128)
      ⦃ (result : Option Ordering) => result = some .eq ⦄ := by
  open legacy_blob.LegacyKeyCharacteristics.Insts in
  refine WP.spec_mono
    (CoreCmpPartialOrdLegacyKeyCharacteristics.partial_cmp_spec
      (.File vec128) (.File vec128) trivOrd ?_) ?_
  · intro a b hsame
    rcases hsame with ⟨ha, _⟩ | ⟨ha, hb⟩
    · cases ha
    · cases ha
      cases hb
      simpa [vec128, Keystore2Verify.LegacyBlob.lexOrd, trivOrd] using hvec
  · intro result hr
    simpa [lkcOrder, characteristicsIndex, lkcList, vec128,
      Keystore2Verify.LegacyBlob.lexOrd, trivOrd] using hr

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

end Keystore2Verify.Tests.LegacyKeyCharacteristicsPartialCmpGap
