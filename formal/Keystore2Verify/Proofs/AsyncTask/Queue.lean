/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.AsyncTask
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `AsyncTask::queue`

`queue` queues a job through `queue_if` with the condition `|_state| true`. When `queue_if` returns
for that condition, `queue` returns `()` and the job is queued; if `queue_if` fails, `queue` fails
with the same panic. The condition itself, the closure at async_task.rs:174, always returns `true`.

Source: "keystore2/src/async_task.rs"
-/

namespace keystore2.async_task.AsyncTask
open Aeneas Aeneas.Std Result
open Keystore2Verify.AsyncTask

/-- **Spec theorem for `keystore2::async_task::{keystore2::async_task::AsyncTask}::queue`**

boundary(async_task::AsyncTask::queue_if): `AsyncTask::queue_if` is left opaque by extraction; the
statement pins the condition `|_state| true`, the job `f`, the priority flag and the outcome of
`queue_if`, while the queues, the worker thread and the wake-up behind the lock of `self` are not
in the model (idealisation I2). The postconditions (`b = true`, `disposition = .movedToQueue`, and
the lock and condition-call observations) come directly from the contract of opaque
`AsyncTask::queue_if` (`QueueIfContract`), while the extracted `queue` proves only that it passes
the always-true condition closure to `queue_if` and drops `b`.
conditional: if `queue_if` returns `ok b` for the always-true condition and the priority
`hi_prio`, `queue` returns `ok ()`, and `b` is `true`: the job is queued (`queue` drops `b`); the
lock of the call gave a state `st` (`locked self = some st`), and the condition was called on `st`
and returned `true`. Hypotheses: the contract of opaque `AsyncTask::queue_if` (`QueueIfContract`)
with the observation `locked` of its lock, and its outcome for that priority.
Intent: the body async_task.rs:170-175 and the doc comment async_task.rs:177-179 (`queue` queues
the job unconditionally; the job is added when the condition, called on the locked state at
async_task.rs:185-187, returns `true`). -/
@[step]
theorem queue_spec {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (locked : QueueLock) (calls : QueueCalls F)
    (self : async_task.AsyncTask) (f : F) (hi_prio b : Bool)
    (disposition : QueueJobDisposition)
    (hc : QueueIfContract inst locked calls self () f hi_prio disposition)
    (h : queue_if (alwaysTrueCond inst) inst self () f hi_prio = ok b) :
    queue inst self f hi_prio ⦃ (result : Unit) =>
      b = true ∧ disposition = .movedToQueue ∧
      ∃ st, locked self = some st ∧ calls self () f hi_prio = [(st, true)] ∧
        (alwaysTrueCond inst).call_once () st = ok true ⦄ := by
  obtain ⟨hdisp, st, hlock, hcalls, hcall, hb⟩ := hc.1 b h
  unfold queue
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h
  exact ⟨hb, hdisp, st, hlock, hcalls, hcall⟩

end keystore2.async_task.AsyncTask

namespace Keystore2Verify.AsyncTask
open Aeneas Aeneas.Std Result keystore2
open async_task.AsyncTask

/-- boundary(async_task::AsyncTask::queue_if): `AsyncTask::queue_if` is left opaque by extraction;
the statement pins the condition `|_state| true`, the job `f`, the priority flag and the outcome of
`queue_if`, while the queues, the worker thread and the wake-up behind the lock of `self` are not
in the model (idealisation I2). The panic, disposition, lock, and condition-call postconditions
come directly from the contract of opaque `AsyncTask::queue_if` (`QueueIfContract`), while the
extracted `queue` propagates the failure.
dropped effect: if unwinding starts before the job enters the queue, `QueueUnwindDropReturns`
observes completion of the destructor of the original job or its box.
conditional: if `queue_if` fails with `e` for the always-true condition, `queue` fails with
`e`, and `e` is a panic, raised either before the lock of the call gave a state
(`locked self = none`, a poisoned mutex; the condition is not called) or after the condition,
called on the state `st` of the lock, returned `true`. In the latter case the box was dropped
before insertion completed or the job had already moved into the queue.
Hypotheses: the contract of opaque `AsyncTask::queue_if` (`QueueIfContract`) with the observation
`locked` of its lock, and its outcome.
Intent: test `test_async_task_panic` (async_task/tests.rs:129-142): queueing after a job panicked
panics, and the panic reaches the caller; the code async_task.rs:185-187, 223-232 (the lock, the
condition, then the join and spawn of the worker). -/
theorem queue_fail {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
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
            (alwaysTrueCond inst).call_once () st = ok true) := by
  obtain ⟨he, hbranch⟩ := hc.2 e hdrop h
  refine ⟨?_, he, hbranch⟩
  unfold queue
  simp [h]

end Keystore2Verify.AsyncTask

namespace keystore2.async_task.AsyncTask.queue.closure.Insts
namespace CoreOpsFunctionFnOnceTupleShared0AsyncTaskStateBool
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::async_task::{keystore2::async_task::AsyncTask}::queue::{impl
core::ops::function::FnOnce<(&'_0 keystore2::async_task::AsyncTaskState,), bool> for
keystore2::async_task::{keystore2::async_task::AsyncTask}::queue::{closure}<F>}::call_once`**

exact: the condition `|_state| true` that `queue` passes to `queue_if` returns `true` for every
state, without failing.
Intent: the closure at async_task.rs:174. -/
@[step]
theorem call_once_spec {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (c : async_task.AsyncTask.queue.closure F) (_state : async_task.AsyncTaskState) :
    call_once inst c _state ⦃ (result : Bool) =>
      result = true ⦄ := by
  unfold call_once
  step*

end CoreOpsFunctionFnOnceTupleShared0AsyncTaskStateBool
end keystore2.async_task.AsyncTask.queue.closure.Insts
