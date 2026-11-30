import Keystore2Verify.Specs.Defs.AsyncTask

namespace Keystore2Verify.AsyncTask
open Aeneas Aeneas.Std Result keystore2
open async_task.AsyncTask

/-- exact: `queue_lo f` is `queue f false`, that is, it asks for the low priority queue. It has no
other effect and returns what `queue` returns. -/
theorem queue_lo_eq_queue {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (self : async_task.AsyncTask) (f : F) :
    queue_lo inst self f = queue inst self f false := by
  sorry

/-- boundary(async_task::AsyncTask::queue_if): the statement pins the condition `|_state| true`, the
job `f`, the priority flag and the outcome of `queue_if`; the queues, the worker thread and the
wake-up behind the lock of `self` are not in the model (idealisation I2).
conditional: if `queue_if` returns `ok b` for the always-true condition and the low priority,
`queue_lo` returns `ok ()`, and `b` is `true`: the job is queued. In the Rust source `queue_if`
pushes the job on the low priority queue and starts or wakes the worker; the result of
`queue_lo` does not say which queue was chosen. Hypotheses: the contract of `queue_if`
(`QueueIfContract`) and its outcome.
Intent: doc comment of `queue_lo` (async_task.rs:148-151). -/
theorem queue_lo_ok {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (hc : QueueIfContract inst)
    (self : async_task.AsyncTask) (f : F) (b : Bool)
    (h : queue_if (alwaysTrueCond inst) inst self () f false = ok b) :
    queue_lo inst self f = ok () ∧ b = true := by
  sorry

/-- boundary(async_task::AsyncTask::queue_if): the statement pins the condition `|_state| true`, the
job `f`, the priority flag and the outcome of `queue_if`; the queues, the worker thread and the
wake-up behind the lock of `self` are not in the model (idealisation I2).
conditional: if `queue_if` fails with `e` for the always-true condition, `queue_lo` fails with
`e`, and `e` is a panic. Hypotheses: the contract of `queue_if` (`QueueIfContract`) and its
outcome.
Intent: test `test_async_task_panic` (async_task/tests.rs:129-142): queueing after a job panicked
panics, and the panic reaches the caller. -/
theorem queue_lo_fail {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (hc : QueueIfContract inst)
    (self : async_task.AsyncTask) (f : F) (e : Error)
    (h : queue_if (alwaysTrueCond inst) inst self () f false = fail e) :
    queue_lo inst self f = fail e ∧ e = Error.panic := by
  sorry
