import Keystore2Verify.Proofs.Operation.UpdateOutcome
import Keystore2Verify.Proofs.Operation.CheckInputLength
import Keystore2Verify.Proofs.Operation.OperationDbGet

namespace keystore2.operation.Operation
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Operation
open android_system_keystore2.aidl.android.system.keystore2

recall update_outcome_spec {T : Type} (self : operation.Operation)
    (locked_outcome : operation.Outcome) (err : core.result.Result T error.Error) :
    update_outcome self locked_outcome err ⦃
        ((res : core.result.Result T error.Error), (outcome : operation.Outcome)) =>
      res = err ∧
      match res with
      | .Ok _ => outcome = locked_outcome
      | .Err e =>
          ∃ se, outcome = .ErrorCode se ∧
            (∀ r, e = .Rc r → se = r) ∧ (∀ ec, e = .Km ec → se = ec) ∧
            (∀ a b, e = .Binder a b → se = ResponseCode.ResponseCode.SYSTEM_ERROR) ∧
            (∀ a, e = .BinderTransaction a →
              se = ResponseCode.ResponseCode.SYSTEM_ERROR) ⦄

recall check_input_length_spec (root : anyhow.Error → ErrRoot) (data : Slice Std.U8)
    (hnew : 32768 < data.length → AnyhowKindTraitNewSpec root)
    (hmust : 32768 < data.length → AnyhowMustUseSpec)
    (hrc : 32768 < data.length → ExternalsMore.KsResponseCodesSpec) :
    check_input_length data ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok _ => data.length ≤ 32768
      | .Err e => 32768 < data.length ∧ root e = ErrRoot.ks (error.Error.Rc 21#i32) ⦄

end keystore2.operation.Operation

namespace Keystore2Verify.Operation

section OperationDbGet
open Aeneas Aeneas.Std Result keystore2
open operation.OperationDb renaming get → operationDbGet
open std.sync.poison.mutex

recall operation_db_get_callback {I : Type}
    (obs : UpgradeObservation (alloc.sync.Weak operation.Operation alloc.alloc.Global)
      (alloc.sync.Arc operation.Operation) I) (c : operation.OperationDb.get.closure)
    (w : alloc.sync.Weak operation.Operation alloc.alloc.Global)
    (hu : WeakUpgradeSpec obs w) (hb : (obs.strongCount w : Int) ≤ Std.Isize.max) :
    obs.outcome w (operation.OperationDb.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared0WeakOperationGlobalOptionArcOperation.call_once
      c w)

recall operation_db_get_slot {I : Type}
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
    obs.outcome w (operationDbGet self index)

recall operation_db_get_poisoned (self : operation.OperationDb) (index : Std.Usize)
    (pe : std.sync.poison.PoisonError (MutexGuard (alloc.vec.Vec (alloc.sync.Weak
      operation.Operation alloc.alloc.Global))))
    (hlock : Mutex.lock self.operations = ok (.Err pe)) :
    operationDbGet self index = fail Error.panic

end OperationDbGet

end Keystore2Verify.Operation

namespace keystore2.operation.OperationDb
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Operation
open std.sync.poison.mutex

recall get_spec (hand : OptionAndThenSpec)
    (self : operation.OperationDb) (index : Std.Usize)
    (mg : MutexGuard (alloc.vec.Vec (alloc.sync.Weak operation.Operation alloc.alloc.Global)))
    (hlock : Mutex.lock self.operations = ok (.Ok mg))
    (v : alloc.vec.Vec (alloc.sync.Weak operation.Operation alloc.alloc.Global))
    (hderef : MutexGuard.Insts.CoreOpsDerefDeref.deref mg = ok v)
    (hw : v.val.length ≤ index.val) :
    get self index ⦃ (result : Option (alloc.sync.Arc operation.Operation)) =>
      result = none ⦄

end keystore2.operation.OperationDb
