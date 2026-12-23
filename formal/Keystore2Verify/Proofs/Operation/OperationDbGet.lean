/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Operation
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `OperationDb::get`

`get` locks the operation table and upgrades the weak reference in the slot at `index`: it returns
`None` for an index outside the table and for an expired slot, and a strong reference to the
operation for a live slot.

Source: "keystore2/src/operation.rs"
-/

namespace Keystore2Verify.Operation
open Aeneas Aeneas.Std Result keystore2
open operation.OperationDb renaming get → operationDbGet
open std.sync.poison.mutex

/-- boundary(alloc::sync::Weak::upgrade): adapter glue for the closure `Weak::upgrade` passed to
`Option::and_then`. Because `alloc::sync::Weak::upgrade` is left opaque by extraction, the
`obs.outcome` postcondition (returning `None` for an expired slot and a strong reference to the
same allocation for a live slot within the reference-count bound) comes directly from its contract
(`WeakUpgradeSpec obs w`). The strong count is read inside the library at the upgrade
(alloc/src/sync.rs, `Weak::upgrade`), including its reference-count limit (idealisation I5).
Intent: operation.rs:594-597 and the use of live operations at operation.rs:769-778. -/
theorem operation_db_get_callback {I : Type}
    (obs : UpgradeObservation (alloc.sync.Weak operation.Operation alloc.alloc.Global)
      (alloc.sync.Arc operation.Operation) I) (c : operation.OperationDb.get.closure)
    (w : alloc.sync.Weak operation.Operation alloc.alloc.Global)
    (hu : WeakUpgradeSpec obs w) (hb : (obs.strongCount w : Int) ≤ Std.Isize.max) :
    obs.outcome w (operation.OperationDb.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared0WeakOperationGlobalOptionArcOperation.call_once
      c w) := by
  exact hu hb

/-- boundary(alloc::sync::Weak::upgrade): for an occupied slot the method returns None at count
zero. At a positive bounded count it returns a strong reference to the indexed allocation.
conditional: the slot at `index` contains `w`. Hypotheses: the lock succeeds and gives the guard
`mg` (the outcome of `Mutex::lock`), the guard dereferences to the vector `v` (the outcome of
`deref`), and the assumption about `Option::and_then` (`OptionAndThenSpec`).
Intent: operation.rs:595-596 and 769-778 use an indexed operation only while it is live. -/
theorem operation_db_get_slot {I : Type}
    (obs : UpgradeObservation (alloc.sync.Weak operation.Operation alloc.alloc.Global)
      (alloc.sync.Arc operation.Operation) I) (hand : OptionAndThenSpec)
    (self : operation.OperationDb) (index : Std.Usize)
    (mg : MutexGuard (alloc.vec.Vec (alloc.sync.Weak operation.Operation alloc.alloc.Global)))
    (hlock : Mutex.lock self.operations = ok (.Ok mg))
    (v : alloc.vec.Vec (alloc.sync.Weak operation.Operation alloc.alloc.Global))
    (hderef : MutexGuard.Insts.CoreOpsDerefDeref.deref mg = ok v)
    (w : alloc.sync.Weak operation.Operation alloc.alloc.Global)
    (hw : v.val[index.val]? = some w) (hu : WeakUpgradeSpec obs w)
    (hb : (obs.strongCount w : Int) ≤ Std.Isize.max) :
    obs.outcome w (operationDbGet self index) := by
  unfold operationDbGet
  simp only [hlock, core.result.Result.expect, bind_ok, hderef]
  have hget : core.slice.Slice.get
      (core.slice.index.SliceIndexUsizeSlice
        (alloc.sync.Weak operation.Operation alloc.alloc.Global))
      (alloc.vec.Vec.deref v) index = ok (some w) := by
    simp [core.slice.Slice.get, alloc.vec.Vec.deref, hw]
  simp only [hget, bind_ok, hand.2]
  exact hu hb

/-- conditional: if the lock is poisoned (`Mutex::lock` returns an error `pe`), `get` panics
(`expect`): it returns `fail`. Hypothesis: the outcome of `Mutex::lock`. -/
theorem operation_db_get_poisoned (self : operation.OperationDb) (index : Std.Usize)
    (pe : std.sync.poison.PoisonError (MutexGuard (alloc.vec.Vec (alloc.sync.Weak
      operation.Operation alloc.alloc.Global))))
    (hlock : Mutex.lock self.operations = ok (.Err pe)) :
    operationDbGet self index = fail Error.panic := by
  unfold operationDbGet
  simp [hlock, core.result.Result.expect]

end Keystore2Verify.Operation

namespace keystore2.operation.OperationDb
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Operation
open std.sync.poison.mutex

/-- **Spec theorem for `keystore2::operation::{keystore2::operation::OperationDb}::get`**

boundary(alloc::sync::Weak::upgrade): covers both out-of-range and in-range slots.
conditional: if `index` is out of range (`v.val[index.val]? = none`), `get` returns `None`. If
`index` is in range (`v.val[index.val]? = some w`), `get` returns the result of upgrading `w`, and
under any `WeakUpgradeSpec obs w` within the reference-count bound `(obs.strongCount w : Int) ≤
Std.Isize.max` (idealisation I5) it returns `None` when `obs.strongCount w = 0` and `Some a` with
`obs.strongId a = obs.weakId w` when `obs.strongCount w > 0`. Hypotheses: the lock succeeds and
gives the guard `mg`, the guard dereferences to the vector `v`, `Option::and_then` satisfies
`OptionAndThenSpec`, and `Weak::upgrade` returns when the slot is occupied. A poisoned lock is the
panic equation `operation_db_get_poisoned`.
Intent: operation.rs:595-596 and `OperationDb::prune` at operation.rs:769-778. -/
@[step]
theorem get_spec (hand : OptionAndThenSpec)
    (self : operation.OperationDb) (index : Std.Usize)
    (mg : MutexGuard (alloc.vec.Vec (alloc.sync.Weak operation.Operation alloc.alloc.Global)))
    (hlock : Mutex.lock self.operations = ok (.Ok mg))
    (v : alloc.vec.Vec (alloc.sync.Weak operation.Operation alloc.alloc.Global))
    (hderef : MutexGuard.Insts.CoreOpsDerefDeref.deref mg = ok v)
    (hup : ∀ w, v.val[index.val]? = some w →
      ∃ res, alloc.sync.Weak.upgrade alloc.alloc.Global.Insts.CoreAllocAllocatorClone w = ok res) :
    get self index ⦃ (result : Option (alloc.sync.Arc operation.Operation)) =>
      (v.val[index.val]? = none → result = none) ∧
      (∀ w, v.val[index.val]? = some w →
        alloc.sync.Weak.upgrade alloc.alloc.Global.Insts.CoreAllocAllocatorClone w = ok result ∧
        ∀ {I : Type}
          (obs : UpgradeObservation (alloc.sync.Weak operation.Operation alloc.alloc.Global)
            (alloc.sync.Arc operation.Operation) I),
          WeakUpgradeSpec obs w → (obs.strongCount w : Int) ≤ Std.Isize.max →
          if obs.strongCount w = 0 then result = none
          else ∃ a, result = some a ∧ obs.strongId a = obs.weakId w) ⦄ := by
  unfold get
  cases hslot : v.val[index.val]? with
  | none =>
    have hget : core.slice.Slice.get
        (core.slice.index.SliceIndexUsizeSlice
          (alloc.sync.Weak operation.Operation alloc.alloc.Global))
        (alloc.vec.Vec.deref v) index = ok none := by
      simp [core.slice.Slice.get, alloc.vec.Vec.deref, hslot]
    simp only [hlock, core.result.Result.expect, bind_ok, hderef, hget,
      hand.1 ExternalsMore.DropSafe.captureless]
    rw [WP.spec_ok]
    exact ⟨fun _ => rfl, fun _ h => nomatch h⟩
  | some w =>
    obtain ⟨res, hres⟩ := hup w hslot
    have hget : core.slice.Slice.get
        (core.slice.index.SliceIndexUsizeSlice
          (alloc.sync.Weak operation.Operation alloc.alloc.Global))
        (alloc.vec.Vec.deref v) index = ok (some w) := by
      simp [core.slice.Slice.get, alloc.vec.Vec.deref, hslot]
    open operation.OperationDb.get.closure.Insts in
    have hcl :
        CoreOpsFunctionFnOnceTupleShared0WeakOperationGlobalOptionArcOperation.call_once
          () w = ok res := hres
    simp only [hlock, core.result.Result.expect, bind_ok, hderef, hget, hand.2, hcl]
    rw [WP.spec_ok]
    refine ⟨(fun h => nomatch h), fun w' hw' => ?_⟩
    obtain rfl := Option.some.inj hw'
    refine ⟨hres, fun obs hu hb => ?_⟩
    have hout := hu hb
    unfold UpgradeObservation.outcome at hout
    by_cases h0 : obs.strongCount w = 0 <;> simp only [h0, ↓reduceIte] at hout ⊢
    · rw [hres] at hout; exact Result.ok_injective hout
    · obtain ⟨a, ha, hid⟩ := hout
      rw [hres] at ha
      exact ⟨a, Result.ok_injective ha, hid⟩

end keystore2.operation.OperationDb
