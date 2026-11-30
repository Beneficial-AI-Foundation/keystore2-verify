import Keystore2Verify.Specs.Defs.Externals

/-!
# Definitions for the statements about `async_task.rs`

A short name for the `FnOnce` instance of the condition closure that `AsyncTask::queue` passes to
`queue_if`. Nothing here is an axiom.
-/

namespace Keystore2Verify.AsyncTask
open Aeneas Aeneas.Std Result keystore2

/-- The condition `|_state| true` that `AsyncTask::queue` passes to `queue_if`, as an instance of
`FnOnce`. It is built from the instance of the job type. -/
abbrev alwaysTrueCond {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit) :=
  async_task.AsyncTask.queue.closure.Insts.CoreOpsFunctionFnOnceTupleShared0AsyncTaskStateBool
    inst

/-- The shape of the contract of `queue_if` at the condition `|_state| true` of `AsyncTask::queue`,
over the function `queue_if` (with that condition and the job instance fixed): on its
returning path the call returns `true`, the condition holding for every state; a failure of the
call is a panic (a poisoned state lock, the `expect` on the join of a worker that panicked, or a
failed thread spawn). Whether the call returns is not stated (idealisation I7). Where the job goes
(the back of the selected queue), the start of a worker and the wake-up of the waiting worker are
writes to the state behind the lock, not stated (idealisation I2).
Domain: the condition of `AsyncTask::queue` and every job; call sites: async_task.rs:174 (through
`QueueIfContract`). -/
def QueueIfAssumption {F : Type}
    (queue_if : async_task.AsyncTask → async_task.AsyncTask.queue.closure F → F → Bool →
      Result Bool) : Prop :=
  ∀ self f hi_prio,
    (∀ r, queue_if self () f hi_prio = ok r → r = true) ∧
    (∀ e, queue_if self () f hi_prio = fail e → e = Error.panic)

/-- Unproved assumption about keystore2 code: `AsyncTask::queue_if` (async_task.rs:177-205, record
`ks2-ext-async-task-asynctask-queue-if`; opaque in the translation), at the condition
`|_state| true` that `AsyncTask::queue` passes (async_task.rs:174). It is `QueueIfAssumption` at
the opaque function: a returned result is `true`, and a failure is a panic. The condition is
called once on the locked state (async_task.rs:187); this one returns `true` without looking at
it (`queue_closure_call_once`).
Intent: doc comment async_task.rs:177-179 (the job is added when the condition returns `true`, and
the result says whether it was); test `test_async_task_panic` (async_task/tests.rs:129-142: queueing
after a job panicked panics).
Domain: the condition of `AsyncTask::queue` and every job; call sites: async_task.rs:174. -/
def QueueIfContract {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit) : Prop :=
  QueueIfAssumption (async_task.AsyncTask.queue_if (alwaysTrueCond inst) inst)

end Keystore2Verify.AsyncTask
