import Keystore2Verify.Proofs.AsyncTask.State
import Keystore2Verify.Proofs.AsyncTask.QueueHi
import Keystore2Verify.Proofs.AsyncTask.QueueLo
import Keystore2Verify.Proofs.AsyncTask.Queue

namespace keystore2.async_task.State.Insts.CoreCmpPartialEqState
open Aeneas Aeneas.Std Result

recall eq_spec (self other : async_task.State) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

end keystore2.async_task.State.Insts.CoreCmpPartialEqState

namespace Keystore2Verify.AsyncTask

section QueueHi
open Aeneas Aeneas.Std Result keystore2
open async_task.AsyncTask

recall queue_hi_eq_queue {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (self : async_task.AsyncTask) (f : F) :
    queue_hi inst self f = queue inst self f true

recall queue_hi_fail {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (locked : QueueLock) (calls : QueueCalls F)
    (self : async_task.AsyncTask) (f : F) (e : Error)
    (disposition : QueueJobDisposition) (hc : QueueIfContract inst locked calls self () f true disposition)
    (hdrop : QueueUnwindDropReturns disposition)
    (h : queue_if (alwaysTrueCond inst) inst self () f true = fail e) :
    queue_hi inst self f = fail e ∧ e = Error.panic ∧
      ((disposition = .unwindDropReturned ∧ locked self = none ∧ calls self () f true = []) ∨
        (disposition = .boxedUnwindDropReturned ∨ disposition = .movedToQueue) ∧
          ∃ st, locked self = some st ∧ calls self () f true = [(st, true)] ∧
            (alwaysTrueCond inst).call_once () st = ok true)

end QueueHi

section QueueLo
open Aeneas Aeneas.Std Result keystore2
open async_task.AsyncTask

recall queue_lo_eq_queue {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (self : async_task.AsyncTask) (f : F) :
    queue_lo inst self f = queue inst self f false

recall queue_lo_fail {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (locked : QueueLock) (calls : QueueCalls F)
    (self : async_task.AsyncTask) (f : F) (e : Error)
    (disposition : QueueJobDisposition) (hc : QueueIfContract inst locked calls self () f false disposition)
    (hdrop : QueueUnwindDropReturns disposition)
    (h : queue_if (alwaysTrueCond inst) inst self () f false = fail e) :
    queue_lo inst self f = fail e ∧ e = Error.panic ∧
      ((disposition = .unwindDropReturned ∧ locked self = none ∧ calls self () f false = []) ∨
        (disposition = .boxedUnwindDropReturned ∨ disposition = .movedToQueue) ∧
          ∃ st, locked self = some st ∧ calls self () f false = [(st, true)] ∧
            (alwaysTrueCond inst).call_once () st = ok true)

end QueueLo

section Queue
open Aeneas Aeneas.Std Result keystore2
open async_task.AsyncTask

recall queue_fail {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (locked : QueueLock) (calls : QueueCalls F)
    (self : async_task.AsyncTask) (f : F) (hi_prio : Bool) (e : Error)
    (disposition : QueueJobDisposition) (hc : QueueIfContract inst locked calls self () f hi_prio disposition)
    (hdrop : QueueUnwindDropReturns disposition)
    (h : queue_if (alwaysTrueCond inst) inst self () f hi_prio = fail e) :
    queue inst self f hi_prio = fail e ∧ e = Error.panic ∧
      ((disposition = .unwindDropReturned ∧ locked self = none ∧ calls self () f hi_prio = []) ∨
        (disposition = .boxedUnwindDropReturned ∨ disposition = .movedToQueue) ∧
          ∃ st, locked self = some st ∧ calls self () f hi_prio = [(st, true)] ∧
            (alwaysTrueCond inst).call_once () st = ok true)

end Queue

end Keystore2Verify.AsyncTask

namespace keystore2.async_task.AsyncTask
open Aeneas Aeneas.Std Result
open Keystore2Verify.AsyncTask

recall queue_hi_spec {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (locked : QueueLock) (calls : QueueCalls F)
    (self : async_task.AsyncTask) (f : F) (b : Bool)
    (disposition : QueueJobDisposition)
    (hc : QueueIfContract inst locked calls self () f true disposition)
    (h : queue_if (alwaysTrueCond inst) inst self () f true = ok b) :
    queue_hi inst self f ⦃ (result : Unit) =>
      b = true ∧ disposition = .movedToQueue ∧
      ∃ st, locked self = some st ∧ calls self () f true = [(st, true)] ∧
        (alwaysTrueCond inst).call_once () st = ok true ⦄

recall queue_lo_spec {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (locked : QueueLock) (calls : QueueCalls F)
    (self : async_task.AsyncTask) (f : F) (b : Bool)
    (disposition : QueueJobDisposition)
    (hc : QueueIfContract inst locked calls self () f false disposition)
    (h : queue_if (alwaysTrueCond inst) inst self () f false = ok b) :
    queue_lo inst self f ⦃ (result : Unit) =>
      b = true ∧ disposition = .movedToQueue ∧
      ∃ st, locked self = some st ∧ calls self () f false = [(st, true)] ∧
        (alwaysTrueCond inst).call_once () st = ok true ⦄

recall queue_spec {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (locked : QueueLock) (calls : QueueCalls F)
    (self : async_task.AsyncTask) (f : F) (hi_prio b : Bool)
    (disposition : QueueJobDisposition)
    (hc : QueueIfContract inst locked calls self () f hi_prio disposition)
    (h : queue_if (alwaysTrueCond inst) inst self () f hi_prio = ok b) :
    queue inst self f hi_prio ⦃ (result : Unit) =>
      b = true ∧ disposition = .movedToQueue ∧
      ∃ st, locked self = some st ∧ calls self () f hi_prio = [(st, true)] ∧
        (alwaysTrueCond inst).call_once () st = ok true ⦄

end keystore2.async_task.AsyncTask

namespace keystore2.async_task.AsyncTask.queue.closure.Insts.CoreOpsFunctionFnOnceTupleShared0AsyncTaskStateBool
open Aeneas Aeneas.Std Result

recall call_once_spec {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (c : async_task.AsyncTask.queue.closure F) (_state : async_task.AsyncTaskState) :
    call_once inst c _state ⦃ (result : Bool) =>
      result = true ⦄

end keystore2.async_task.AsyncTask.queue.closure.Insts.CoreOpsFunctionFnOnceTupleShared0AsyncTaskStateBool
