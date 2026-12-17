/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.AsyncTask.State
import Keystore2Verify.Proofs.AsyncTask.QueueHi
import Keystore2Verify.Proofs.AsyncTask.QueueLo
import Keystore2Verify.Proofs.AsyncTask.Queue

/-!
# Exported statements for `AsyncTask`

The statements of `Proofs/AsyncTask/`, restated with `recall`.
-/

namespace keystore2.async_task.State.Insts.CoreCmpPartialEqState
open Aeneas Aeneas.Std Result

recall eq_spec (self other : async_task.State) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

/-- info: 'keystore2.async_task.State.Insts.CoreCmpPartialEqState.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.async_task.State.Insts.CoreCmpPartialEqState

namespace Keystore2Verify.AsyncTask

section QueueHi
open Aeneas Aeneas.Std Result keystore2
open async_task.AsyncTask

recall queue_hi_eq_queue {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (self : async_task.AsyncTask) (f : F) :
    queue_hi inst self f = queue inst self f true

/-- info: 'Keystore2Verify.AsyncTask.queue_hi_eq_queue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 async_task.AsyncTaskState,
 async_task.Shelf,
 alloc.sync.Arc,
 queue_if,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex] -/
#guard_msgs (whitespace := lax) in
#print axioms queue_hi_eq_queue

recall queue_hi_fail {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (locked : QueueLock) (calls : QueueCalls F)
    (self : async_task.AsyncTask) (f : F) (e : Error)
    (disposition : QueueJobDisposition)
    (hc : QueueIfContract inst locked calls self () f true disposition)
    (hdrop : QueueUnwindDropReturns disposition)
    (h : queue_if (alwaysTrueCond inst) inst self () f true = fail e) :
    queue_hi inst self f = fail e ∧ e = Error.panic ∧
      ((disposition = .unwindDropReturned ∧ locked self = none ∧ calls self () f true = []) ∨
        (disposition = .boxedUnwindDropReturned ∨ disposition = .movedToQueue) ∧
          ∃ st, locked self = some st ∧ calls self () f true = [(st, true)] ∧
            (alwaysTrueCond inst).call_once () st = ok true)

/-- info: 'Keystore2Verify.AsyncTask.queue_hi_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 async_task.AsyncTaskState,
 async_task.Shelf,
 alloc.sync.Arc,
 queue_if,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex] -/
#guard_msgs (whitespace := lax) in
#print axioms queue_hi_fail

end QueueHi

section QueueLo
open Aeneas Aeneas.Std Result keystore2
open async_task.AsyncTask

recall queue_lo_eq_queue {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (self : async_task.AsyncTask) (f : F) :
    queue_lo inst self f = queue inst self f false

/-- info: 'Keystore2Verify.AsyncTask.queue_lo_eq_queue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 async_task.AsyncTaskState,
 async_task.Shelf,
 alloc.sync.Arc,
 queue_if,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex] -/
#guard_msgs (whitespace := lax) in
#print axioms queue_lo_eq_queue

recall queue_lo_fail {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (locked : QueueLock) (calls : QueueCalls F)
    (self : async_task.AsyncTask) (f : F) (e : Error)
    (disposition : QueueJobDisposition)
    (hc : QueueIfContract inst locked calls self () f false disposition)
    (hdrop : QueueUnwindDropReturns disposition)
    (h : queue_if (alwaysTrueCond inst) inst self () f false = fail e) :
    queue_lo inst self f = fail e ∧ e = Error.panic ∧
      ((disposition = .unwindDropReturned ∧ locked self = none ∧ calls self () f false = []) ∨
        (disposition = .boxedUnwindDropReturned ∨ disposition = .movedToQueue) ∧
          ∃ st, locked self = some st ∧ calls self () f false = [(st, true)] ∧
            (alwaysTrueCond inst).call_once () st = ok true)

/-- info: 'Keystore2Verify.AsyncTask.queue_lo_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 async_task.AsyncTaskState,
 async_task.Shelf,
 alloc.sync.Arc,
 queue_if,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex] -/
#guard_msgs (whitespace := lax) in
#print axioms queue_lo_fail

end QueueLo

section Queue
open Aeneas Aeneas.Std Result keystore2
open async_task.AsyncTask

recall queue_fail {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (locked : QueueLock) (calls : QueueCalls F)
    (self : async_task.AsyncTask) (f : F) (hi_prio : Bool) (e : Error)
    (disposition : QueueJobDisposition)
    (hc : QueueIfContract inst locked calls self () f hi_prio disposition)
    (hdrop : QueueUnwindDropReturns disposition)
    (h : queue_if (alwaysTrueCond inst) inst self () f hi_prio = fail e) :
    queue inst self f hi_prio = fail e ∧ e = Error.panic ∧
      ((disposition = .unwindDropReturned ∧ locked self = none ∧ calls self () f hi_prio = []) ∨
        (disposition = .boxedUnwindDropReturned ∨ disposition = .movedToQueue) ∧
          ∃ st, locked self = some st ∧ calls self () f hi_prio = [(st, true)] ∧
            (alwaysTrueCond inst).call_once () st = ok true)

/-- info: 'Keystore2Verify.AsyncTask.queue_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 async_task.AsyncTaskState,
 async_task.Shelf,
 alloc.sync.Arc,
 queue_if,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex] -/
#guard_msgs (whitespace := lax) in
#print axioms queue_fail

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

/-- info: 'keystore2.async_task.AsyncTask.queue_hi_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AsyncTaskState,
 Shelf,
 alloc.sync.Arc,
 queue_if,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex] -/
#guard_msgs (whitespace := lax) in
#print axioms queue_hi_spec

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

/-- info: 'keystore2.async_task.AsyncTask.queue_lo_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AsyncTaskState,
 Shelf,
 alloc.sync.Arc,
 queue_if,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex] -/
#guard_msgs (whitespace := lax) in
#print axioms queue_lo_spec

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

/-- info: 'keystore2.async_task.AsyncTask.queue_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AsyncTaskState,
 Shelf,
 alloc.sync.Arc,
 queue_if,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex] -/
#guard_msgs (whitespace := lax) in
#print axioms queue_spec

end keystore2.async_task.AsyncTask

namespace keystore2.async_task.AsyncTask.queue.closure.Insts
namespace CoreOpsFunctionFnOnceTupleShared0AsyncTaskStateBool
open Aeneas Aeneas.Std Result

recall call_once_spec {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (c : async_task.AsyncTask.queue.closure F) (_state : async_task.AsyncTaskState) :
    call_once inst c _state ⦃ (result : Bool) =>
      result = true ⦄

/-- info: 'keystore2.async_task.AsyncTask.queue.closure.Insts.CoreOpsFunctionFnOnceTupleShared0AsyncTaskStateBool.call_once_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AsyncTaskState,
 Shelf] -/
#guard_msgs (whitespace := lax) in
#print axioms call_once_spec

end CoreOpsFunctionFnOnceTupleShared0AsyncTaskStateBool
end keystore2.async_task.AsyncTask.queue.closure.Insts
