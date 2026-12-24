/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Operation.UpdateOutcome
import Keystore2Verify.Proofs.Operation.CheckInputLength
import Keystore2Verify.Proofs.Operation.OperationDbGet

/-!
# Exported statements for `Operation`

The statements of `Proofs/Operation/`, restated with `recall`.
-/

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

/-- info: 'keystore2.operation.Operation.update_outcome_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode,
 Operation] -/
#guard_msgs (whitespace := lax) in
#print axioms update_outcome_spec

recall check_input_length_spec (root : anyhow.Error → ErrRoot) (data : Slice Std.U8)
    (hnew : 32768 < data.length → AnyhowKindTraitNewSpec root)
    (hmust : 32768 < data.length → AnyhowMustUseSpec)
    (hrc : 32768 < data.length → ExternalsMore.KsResponseCodesSpec) :
    check_input_length data ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok _ => data.length ≤ 32768
      | .Err e => 32768 < data.length ∧ root e = ErrRoot.ks (error.Error.Rc 21#i32) ⦄

/-- info: 'keystore2.operation.Operation.check_input_length_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 anyhow.__private.must_use,
 anyhow.kind.Trait.new,
 anyhow.Error.Insts.CoreConvertFrom.from,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 ResponseCode.ResponseCode.BACKEND_BUSY,
 ResponseCode.ResponseCode.OUT_OF_KEYS_PENDING_INTERNET_CONNECTIVITY,
 ResponseCode.ResponseCode.OUT_OF_KEYS_PERMANENT_ERROR,
 ResponseCode.ResponseCode.OUT_OF_KEYS_REQUIRES_SYSTEM_UPGRADE,
 ResponseCode.ResponseCode.OUT_OF_KEYS_TRANSIENT_ERROR,
 ResponseCode.ResponseCode.PERMISSION_DENIED,
 ResponseCode.ResponseCode.TOO_MUCH_DATA] -/
#guard_msgs (whitespace := lax) in
#print axioms check_input_length_spec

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

/-- info: 'Keystore2Verify.Operation.operation_db_get_callback' depends on axioms: [propext,
 Quot.sound,
 operation.Operation,
 alloc.sync.Arc,
 alloc.sync.Weak,
 alloc.sync.Weak.upgrade] -/
#guard_msgs (whitespace := lax) in
#print axioms operation_db_get_callback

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

/-- info: 'Keystore2Verify.Operation.operation_db_get_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 operation.Operation,
 alloc.sync.Arc,
 alloc.sync.Weak,
 std.path.PathBuf,
 std.time.SystemTime,
 alloc.sync.Weak.upgrade,
 core.option.Option.and_then,
 std.sync.poison.PoisonError,
 Mutex,
 MutexGuard,
 Mutex.lock,
 std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt,
 MutexGuard.Insts.CoreOpsDerefDeref.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms operation_db_get_slot

recall operation_db_get_poisoned (self : operation.OperationDb) (index : Std.Usize)
    (pe : std.sync.poison.PoisonError (MutexGuard (alloc.vec.Vec (alloc.sync.Weak
      operation.Operation alloc.alloc.Global))))
    (hlock : Mutex.lock self.operations = ok (.Err pe)) :
    operationDbGet self index = fail Error.panic

/-- info: 'Keystore2Verify.Operation.operation_db_get_poisoned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 operation.Operation,
 alloc.sync.Arc,
 alloc.sync.Weak,
 alloc.sync.Weak.upgrade,
 core.option.Option.and_then,
 std.sync.poison.PoisonError,
 Mutex,
 MutexGuard,
 Mutex.lock,
 std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt,
 MutexGuard.Insts.CoreOpsDerefDeref.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms operation_db_get_poisoned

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
          else ∃ a, result = some a ∧ obs.strongId a = obs.weakId w) ⦄

/-- info: 'keystore2.operation.OperationDb.get_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Operation,
 alloc.sync.Arc,
 alloc.sync.Weak,
 std.path.PathBuf,
 std.time.SystemTime,
 alloc.sync.Weak.upgrade,
 core.option.Option.and_then,
 std.sync.poison.PoisonError,
 Mutex,
 MutexGuard,
 Mutex.lock,
 std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt,
 MutexGuard.Insts.CoreOpsDerefDeref.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms get_spec

end keystore2.operation.OperationDb
