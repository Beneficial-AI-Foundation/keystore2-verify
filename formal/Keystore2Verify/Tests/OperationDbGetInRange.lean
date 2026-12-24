/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Operation.OperationDbGet
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Regression test: `OperationDb::get` in-range slot coverage

The previous `@[step]` statement of `OperationDb.get_spec` required
`v.val.length ≤ index.val`, restricting it to out-of-range lookups and
excluding all in-range slots (both live and expired).

This file checks:
1. The previous precondition rejects index `0` on a one-slot table.
2. The updated `OperationDb.get_spec` accepts index `0` and derives both the
   live-slot outcome (`some a` with matching allocation id) and the expired-slot
   outcome (`none`) directly from the spec.
3. The external-call premises used by the test are jointly satisfiable.
-/

namespace Keystore2Verify.Tests.OperationDbGetInRange
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Operation
open std.sync.poison.mutex

/-- Against the previous statement: index `0` on a one-slot table fails the old
out-of-range precondition `v.val.length ≤ index.val`. -/
theorem old_pre_rejects_in_range
    (v : alloc.vec.Vec (alloc.sync.Weak operation.Operation alloc.alloc.Global))
    (w : alloc.sync.Weak operation.Operation alloc.alloc.Global) (hv : v.val = [w]) :
    ¬ (v.val.length ≤ (0#usize).val) := by
  simp [hv]

/-- Against the updated statement: index `0` on a one-slot table satisfies the
new precondition and derives both the live-slot (`some a` with matching id) and
expired-slot (`none`) caller facts directly from `OperationDb.get_spec`. -/
theorem new_spec_accepts_in_range {I : Type}
    (obs : UpgradeObservation (alloc.sync.Weak operation.Operation alloc.alloc.Global)
      (alloc.sync.Arc operation.Operation) I) (hand : OptionAndThenSpec)
    (self : operation.OperationDb)
    (mg : MutexGuard (alloc.vec.Vec (alloc.sync.Weak operation.Operation alloc.alloc.Global)))
    (hlock : Mutex.lock self.operations = ok (.Ok mg))
    (v : alloc.vec.Vec (alloc.sync.Weak operation.Operation alloc.alloc.Global))
    (hderef : MutexGuard.Insts.CoreOpsDerefDeref.deref mg = ok v)
    (w : alloc.sync.Weak operation.Operation alloc.alloc.Global) (hv : v.val = [w])
    (hu : WeakUpgradeSpec obs w) (hb : (obs.strongCount w : Int) ≤ Std.Isize.max) :
    (∀ w', v.val[(0#usize).val]? = some w' →
      ∃ res, alloc.sync.Weak.upgrade alloc.alloc.Global.Insts.CoreAllocAllocatorClone w' = ok res) ∧
    (0 < obs.strongCount w →
      operation.OperationDb.get self 0#usize ⦃ fun r =>
        ∃ a, r = some a ∧ obs.strongId a = obs.weakId w ⦄) ∧
    (obs.strongCount w = 0 →
      operation.OperationDb.get self 0#usize ⦃ fun r => r = none ⦄) := by
  have hslot : v.val[(0#usize).val]? = some w := by simp [hv]
  have hup : ∀ w', v.val[(0#usize).val]? = some w' →
      ∃ res, alloc.sync.Weak.upgrade
        alloc.alloc.Global.Insts.CoreAllocAllocatorClone w' = ok res := by
    intro w' hw'
    rw [hslot] at hw'; obtain rfl := Option.some.inj hw'
    have hout := hu hb
    unfold UpgradeObservation.outcome at hout
    split at hout
    · exact ⟨none, hout⟩
    · obtain ⟨a, ha, _⟩ := hout; exact ⟨some a, ha⟩
  have hspec := operation.OperationDb.get_spec hand self 0#usize mg hlock v hderef hup
  refine ⟨hup, fun hpos => WP.spec_mono hspec fun r hr => ?_,
               fun hz => WP.spec_mono hspec fun r hr => ?_⟩
  · have h := (hr.2 w hslot).2 obs hu hb
    simp only [show obs.strongCount w ≠ 0 by omega, ↓reduceIte] at h
    exact h
  · have h := (hr.2 w hslot).2 obs hu hb
    simp only [hz, ↓reduceIte] at h
    exact h

/-- Concrete witness that `OptionAndThenAssumption` and `WeakUpgradeAssumption`
hold together for both expired (`count = 0`) and live (`0 < count ≤ Isize.max`)
slots. -/
theorem premises_satisfiable (count : Nat) (hcount : (count : Int) ≤ Std.Isize.max) :
    let obs : UpgradeObservation Nat Nat Nat := ⟨fun _ => count, id, id⟩
    let upg : Nat → Result (Option Nat) := fun w => ok (if count = 0 then none else some w)
    let fnOnce : core.ops.function.FnOnce Unit Nat (Option Nat) := ⟨fun _ w => upg w⟩
    ExternalsMore.OptionAndThenAssumption fnOnce
      (fun o c => match o with | none => ok none | some x => fnOnce.call_once c x) ∧
    WeakUpgradeAssumption obs upg 0 ∧
    (obs.strongCount 0 : Int) ≤ Std.Isize.max := by
  dsimp only
  refine ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => ?_, hcount⟩
  unfold UpgradeObservation.outcome
  by_cases hc : count = 0 <;> simp [hc]

end Keystore2Verify.Tests.OperationDbGetInRange
