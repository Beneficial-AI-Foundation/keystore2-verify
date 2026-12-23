/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Globals

/-!
# Regression test: `StrongCloneAssumption` weak-count converse

The previous `StrongCloneAssumption` only constrained runs with `weak d ≤ 0xfffff`, allowing a
bogus `clone` to return `ok d'` even when `weak d > 0xfffff` (whereas libutils `RefBase.cpp`
terminates on counts above `MAX_COUNT = 0xfffff`). The `issued` predicate remains a provenance
hypothesis without a converse.

This file checks:
1. The previous one-way contract admits `weak d = 0x100000` paired with `clone d = ok d`.
2. The updated `StrongCloneAssumption` rejects that bogus pair.
3. Under the updated contract, any returning `clone d = ok d'` implies `weak d ≤ 0xfffff`.
4. The updated contract is satisfiable for every `issued`, `ident`, and `weak`.
-/

namespace Keystore2Verify.Tests.GlobalsStrongCloneWeakConverse
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Globals

/-- The previous one-way `StrongCloneAssumption` without the weak-count return converse. -/
private def OldStrongCloneAssumption {H β : Type} (issued : H → Prop) (ident : H → β)
    (weak : H → Nat) (clone : H → Result H) : Prop :=
  ∀ d, issued d → weak d ≤ 0xfffff → ∃ d', clone d = ok d' ∧ issued d' ∧ ident d' = ident d

/-- Against the previous contract: a handle with `weak d = 0x100000 > 0xfffff` paired with a
returning `clone` satisfies the one-way assumption vacuously. -/
theorem old_assumption_admits_high_weak_count :
    OldStrongCloneAssumption (H := Nat) (β := Nat)
      (fun _ => True) id (fun _ => 0x100000) (fun d => ok d) := by
  intro _ _ hw
  dsimp only at hw
  omega

/-- Against the updated contract: the same over-limit handle paired with a returning `clone` is
rejected. -/
theorem new_assumption_rejects_high_weak_count :
    ¬ StrongCloneAssumption (H := Nat) (β := Nat)
      (fun _ => True) id (fun _ => 0x100000) (fun d => ok d) := by
  intro h
  have hw := h.2 0 0 rfl
  dsimp only at hw
  omega

/-- Coverage: under the updated `StrongCloneAssumption`, any returning `clone d = ok d'` implies
`weak d ≤ 0xfffff`. -/
theorem new_assumption_covers_weak_bound {H β : Type}
    {issued : H → Prop} {ident : H → β} {weak : H → Nat} {clone : H → Result H}
    (h : StrongCloneAssumption issued ident weak clone) {d d'} (hok : clone d = ok d') :
    weak d ≤ 0xfffff :=
  h.2 d d' hok

/-- Consistency: the updated `StrongCloneAssumption` is satisfiable. -/
theorem premises_consistent (H β : Type) (issued : H → Prop) (ident : H → β) (weak : H → Nat) :
    ∃ clone, StrongCloneAssumption issued ident weak clone := by
  refine ⟨fun d => if weak d ≤ 0xfffff then ok d else fail .panic,
    fun d hd hw => ⟨d, by simp only [hw, ↓reduceIte], hd, rfl⟩,
    fun d _ h => ?_⟩
  by_cases hw : weak d ≤ 0xfffff
  · exact hw
  · simp only [hw, ↓reduceIte] at h
    simp at h

end Keystore2Verify.Tests.GlobalsStrongCloneWeakConverse
