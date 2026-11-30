import Keystore2Verify.Specs.Defs.AsyncTask

namespace Keystore2Verify.AsyncTask
open Aeneas Aeneas.Std Result keystore2
open async_task.AsyncTask

/-- boundary(async_task::AsyncTask::queue_if): the statement pins the condition `|_state| true`, the
job `f`, the priority flag and the outcome of `queue_if`; the queues, the worker thread and the
wake-up behind the lock of `self` are not in the model (idealisation I2).
conditional: if `queue_if` returns `ok b` for the always-true condition and the priority
`hi_prio`, `queue` returns `ok ()`, and `b` is `true`: the job is queued (`queue` drops `b`).
Hypotheses: the contract of `queue_if` (`QueueIfContract`) and its outcome for that priority.
Intent: the body async_task.rs:170-175 and the doc comment async_task.rs:177-179 (`queue` queues
the job unconditionally). -/
theorem queue_ok {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (hc : QueueIfContract inst)
    (self : async_task.AsyncTask) (f : F) (hi_prio b : Bool)
    (h : queue_if (alwaysTrueCond inst) inst self () f hi_prio = ok b) :
    queue inst self f hi_prio = ok () ∧ b = true := by
  sorry

/-- boundary(async_task::AsyncTask::queue_if): the statement pins the condition `|_state| true`, the
job `f`, the priority flag and the outcome of `queue_if`; the queues, the worker thread and the
wake-up behind the lock of `self` are not in the model (idealisation I2).
conditional: if `queue_if` fails with `e` for the always-true condition, `queue` fails with
`e`, and `e` is a panic. Hypotheses: the contract of `queue_if` (`QueueIfContract`) and its outcome.
Intent: test `test_async_task_panic` (async_task/tests.rs:129-142): queueing after a job panicked
panics, and the panic reaches the caller. -/
theorem queue_fail {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (hc : QueueIfContract inst)
    (self : async_task.AsyncTask) (f : F) (hi_prio : Bool) (e : Error)
    (h : queue_if (alwaysTrueCond inst) inst self () f hi_prio = fail e) :
    queue inst self f hi_prio = fail e ∧ e = Error.panic := by
  sorry

/-- exact: the condition `|_state| true` that `queue` passes to `queue_if` returns `true` for every
state, without failing.
Intent: the closure at async_task.rs:174. -/
theorem queue_closure_call_once {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (c : async_task.AsyncTask.queue.closure F) (st : async_task.AsyncTaskState) :
    (alwaysTrueCond inst).call_once c st = ok true := by
  sorry
