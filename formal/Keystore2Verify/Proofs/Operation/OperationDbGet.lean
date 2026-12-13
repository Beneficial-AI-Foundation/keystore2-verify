import Keystore2Verify.Specs.Defs.Operation

namespace Keystore2Verify.Operation
open Aeneas Aeneas.Std Result keystore2
open operation.OperationDb renaming get → operationDbGet
open std.sync.poison.mutex

/-- boundary(alloc::sync::Weak::upgrade): the callback returns None for an expired slot and a strong
reference to the same allocation for a live slot within the reference-count bound. The strong count is read inside the library at the upgrade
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

/-- boundary(alloc::sync::Weak::upgrade): for an occupied slot the method returns None at count zero.
At a positive bounded count it returns a strong reference to the indexed allocation.
conditional: the slot at `index` contains `w`. Hypotheses: the lock succeeds and gives the guard `mg` (the outcome of
`Mutex::lock`), the guard dereferences to the vector `v` (the outcome of `deref`), and the
assumption about `Option::and_then` (`OptionAndThenSpec`).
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
  sorry

/-- conditional: if the index is not less than the length of the operation table, `get` returns
`None`. Hypotheses: the lock succeeds and gives the guard `mg` (the outcome of `Mutex::lock`), the
guard dereferences to the vector `v` (the outcome of `deref`), and the assumption about
`Option::and_then` (`OptionAndThenSpec`). -/
theorem operation_db_get_out_of_range (hand : OptionAndThenSpec)
    (self : operation.OperationDb) (index : Std.Usize)
    (mg : MutexGuard (alloc.vec.Vec (alloc.sync.Weak operation.Operation alloc.alloc.Global)))
    (hlock : Mutex.lock self.operations = ok (.Ok mg))
    (v : alloc.vec.Vec (alloc.sync.Weak operation.Operation alloc.alloc.Global))
    (hderef : MutexGuard.Insts.CoreOpsDerefDeref.deref mg = ok v)
    (hw : v.val.length ≤ index.val) :
    operationDbGet self index = ok none := by
  sorry

/-- conditional: if the lock is poisoned (`Mutex::lock` returns an error `pe`), `get` panics
(`expect`): it returns `fail`. Hypothesis: the outcome of `Mutex::lock`. -/
theorem operation_db_get_poisoned (self : operation.OperationDb) (index : Std.Usize)
    (pe : std.sync.poison.PoisonError (MutexGuard (alloc.vec.Vec (alloc.sync.Weak
      operation.Operation alloc.alloc.Global))))
    (hlock : Mutex.lock self.operations = ok (.Err pe)) :
    operationDbGet self index = fail Error.panic := by
  sorry
