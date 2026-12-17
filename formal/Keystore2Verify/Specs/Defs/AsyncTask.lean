/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals

/-!
# Definitions for the statements about `async_task.rs`

A short name for the `FnOnce` instance of the condition closure that `AsyncTask::queue` passes to
`queue_if`, the observation of the lock that `queue_if` takes, and its contract. Nothing here is an
axiom.
-/

namespace Keystore2Verify.AsyncTask
open Aeneas Aeneas.Std Result keystore2

/-- The condition `|_state| true` that `AsyncTask::queue` passes to `queue_if`, as an instance of
`FnOnce`. It is built from the instance of the job type. -/
abbrev alwaysTrueCond {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit) :=
  async_task.AsyncTask.queue.closure.Insts.CoreOpsFunctionFnOnceTupleShared0AsyncTaskStateBool
    inst

/-- An observation of the lock that a call of `queue_if` on `self` takes before it calls its
condition (async_task.rs:185-186, `state.lock().unwrap()` on the mutex of `self.state`): `some st`
when the lock returns a guard, `st` being the task state behind it, on which the call then calls
its condition; `none` when the mutex is poisoned and `unwrap` panics, before the condition is
called. It is a function of `self`, as an external read of the model is a function of its
arguments (idealisation I3); a statement observes the lock of one call. A lock that waits forever
gives a run that does not end, and nothing is stated about it (idealisation I7). The translation
keeps the task state opaque (`async_task.AsyncTaskState`): `st` names the state that the condition
is given, not what it holds. -/
abbrev QueueLock : Type := async_task.AsyncTask → Option async_task.AsyncTaskState

/-- The ordered predicate calls observed in this invocation of the opaque queue operation,
with each locked input and returned value. A lock failure has an empty trace. -/
abbrev QueueCalls (F : Type) := async_task.AsyncTask → async_task.AsyncTask.queue.closure F →
  F → Bool → List (async_task.AsyncTaskState × Bool)

/-- The disposition of the owned job during this invocation of `queue_if` (async_task.rs:185-199).
A lock failure unwinds with the original job. After the condition returns true, the box owns
the job until insertion transfers it to the queue. -/
inductive QueueJobDisposition where
  | movedToQueue
  | unwindDropReturned
  | boxedUnwindDropReturned
  | unwindDropDidNotReturn

/-- The job entered the queue, or cleanup of the original job or its box returned in this unwind. -/
def QueueUnwindDropReturns (disposition : QueueJobDisposition) : Prop :=
  disposition = .movedToQueue ∨ disposition = .unwindDropReturned ∨
    disposition = .boxedUnwindDropReturned

/-- The shape of the contract of `queue_if` at the condition `|_state| true` of `AsyncTask::queue`,
over the job instance `inst`, the observation `locked` of the lock of the call (`QueueLock`) and the
function `queue_if` (with that condition and the job instance fixed). The disposition of the
owned job is an observation of this invocation, on these arguments and in its cleanup context:
* when the call returns `r`, its lock gave a state `st` (`locked self = some st`), the condition was
  called on `st` and returned `true`, and `r` is that result, `true`. The condition is called once:
  it is an `FnOnce` value that the call moves into its one call (async_task.rs:187);
* when the call fails with `e` and any drop of the unqueued job during unwinding completes,
  `e` is a panic, and the failure is one of two kinds: before the
  lock gave a state (`locked self = none`: the mutex is poisoned and `unwrap` panics; the condition
  is not called), or after the condition, called on the state `st` of the lock, returned `true`
  (the box was dropped before insertion completed, or the job entered the queue before the failure).
  This condition always succeeds.
The model idealises allocation and capacity limits (I5) and describes only returning calls (I7).
Appending to the selected queue, starting a worker and waking a waiting worker affect the state
behind the lock (idealisation I2).
Domain: the condition of `AsyncTask::queue` and every job; call sites: async_task.rs:174 (through
`QueueIfContract`). -/
def QueueIfAssumption {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (locked : QueueLock) (calls : QueueCalls F)
    (queue_if : async_task.AsyncTask → async_task.AsyncTask.queue.closure F → F → Bool →
      Result Bool) (self : async_task.AsyncTask) (c : async_task.AsyncTask.queue.closure F)
    (f : F) (hi_prio : Bool) (disposition : QueueJobDisposition) : Prop :=
    (∀ r, queue_if self c f hi_prio = ok r →
      disposition = .movedToQueue ∧ ∃ st, locked self = some st ∧
        calls self c f hi_prio = [(st, true)] ∧
        (alwaysTrueCond inst).call_once c st = ok true ∧ r = true) ∧
    (∀ e, QueueUnwindDropReturns disposition → queue_if self c f hi_prio = fail e →
      e = Error.panic ∧
      ((disposition = .unwindDropReturned ∧ locked self = none ∧ calls self c f hi_prio = []) ∨
        (disposition = .boxedUnwindDropReturned ∨ disposition = .movedToQueue) ∧
          ∃ st, locked self = some st ∧ calls self c f hi_prio = [(st, true)] ∧
            (alwaysTrueCond inst).call_once c st = ok true))

/-- Unproved assumption about keystore2 code: `AsyncTask::queue_if` (async_task.rs:177-205, record
`ks2-ext-async-task-asynctask-queue-if`; opaque in the translation), at the condition
`|_state| true` that `AsyncTask::queue` passes (async_task.rs:174), with the observation `locked` of
the lock of the call. It is `QueueIfAssumption` at the opaque function: a returned result is
`true`, after one call of the condition on the state of the lock, which returned `true`; a failure
with a completed unwind of any unqueued job is a panic, either before the lock gave a state or
after the condition returned `true`. In the latter case the box was dropped before insertion
completed or the job had already moved into the queue.
Intent: doc comment async_task.rs:177-179 (the job is added when the condition returns `true`, and
the result says whether it was); the code async_task.rs:185-187 (the condition is called on the
locked state); test `test_async_task_panic` (async_task/tests.rs:129-142: queueing after a job
panicked panics).
Domain: the condition of `AsyncTask::queue` and every job; call sites: async_task.rs:174. -/
def QueueIfContract {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (locked : QueueLock) (calls : QueueCalls F) (self : async_task.AsyncTask)
    (c : async_task.AsyncTask.queue.closure F) (f : F) (hi_prio : Bool)
    (disposition : QueueJobDisposition) : Prop :=
  QueueIfAssumption inst locked calls (async_task.AsyncTask.queue_if (alwaysTrueCond inst) inst)
    self c f hi_prio disposition

end Keystore2Verify.AsyncTask
