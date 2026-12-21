/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.AsyncTask
import Keystore2Verify.Proofs.AsyncTask.Queue

/-!
# Spec theorems for `AsyncTask::queue_hi`

`queue_hi` is `queue` with the high priority flag. When `queue_if` returns for the always-true
condition, it returns `()` and the job is queued; if `queue_if` fails, `queue_hi` fails with the
same panic.

Source: "keystore2/src/async_task.rs"
-/

namespace Keystore2Verify.AsyncTask
open Aeneas Aeneas.Std Result keystore2
open async_task.AsyncTask

/-- exact: `queue_hi f` is `queue f true`, that is, it asks for the high priority queue. It has no
other effect and returns what `queue` returns. -/
theorem queue_hi_eq_queue {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (self : async_task.AsyncTask) (f : F) :
    queue_hi inst self f = queue inst self f true := by
  rfl

/-- boundary(async_task::AsyncTask::queue_if): the statement pins the condition `|_state| true`, the
job `f`, the priority flag and the outcome of `queue_if`; the queues, the worker thread and the
wake-up behind the lock of `self` are not in the model (idealisation I2).
dropped effect: if unwinding starts before the job enters the queue, `QueueUnwindDropReturns`
observes completion of the destructor of the original job or its box.
conditional: if `queue_if` fails with `e` for the always-true condition, `queue_hi` fails with
`e`, and `e` is a panic, raised either before the lock of the call gave a state
(`locked self = none`, a poisoned mutex; the condition is not called) or after the condition,
called on the state `st` of the lock, returned `true`. In the latter case the box was dropped
before insertion completed or the job had already moved into the queue.
Hypotheses: the contract of `queue_if` (`QueueIfContract`) with the observation `locked` of its
lock, and its outcome.
Intent: test `test_async_task_panic` (async_task/tests.rs:129-142): queueing after a job panicked
panics, and the panic reaches the caller; the code async_task.rs:185-187, 223-232 (the lock, the
condition, then the join and spawn of the worker). -/
theorem queue_hi_fail {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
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
            (alwaysTrueCond inst).call_once () st = ok true) := by
  obtain ⟨he, hbranch⟩ := hc.2 e hdrop h
  refine ⟨?_, he, hbranch⟩
  unfold queue_hi queue
  simp [h]

end Keystore2Verify.AsyncTask

namespace keystore2.async_task.AsyncTask
open Aeneas Aeneas.Std Result
open Keystore2Verify.AsyncTask

/-- **Spec theorem for `keystore2::async_task::{keystore2::async_task::AsyncTask}::queue_hi`**

boundary(async_task::AsyncTask::queue_if): `AsyncTask::queue_if` is left opaque by extraction; the
statement pins the condition `|_state| true`, the job `f`, the priority flag `hi_prio = true`, and
the outcome of `queue_if`, while the queues, the worker thread and the wake-up behind the lock of
`self` are not in the model (idealisation I2). The postconditions (`b = true`,
`disposition = .movedToQueue`, and the lock and condition-call observations) come directly from the
contract of opaque `AsyncTask::queue_if` (`QueueIfContract`, instantiated at `hi_prio = true`); the
extracted `queue_hi` proves only that it delegates to `queue` with `hi_prio = true`, passes the
always-true condition to `queue_if`, and drops `b`.
conditional: if `queue_if` returns `ok b` for the always-true condition and `hi_prio = true`,
`queue_hi` returns `ok ()`, and `b` is `true`: the job is queued. In the Rust source `queue_if`
pushes the job on the high priority queue and starts or wakes the worker; neither `QueueIfContract`
nor the postcondition of `queue_hi_spec` distinguishes the high-priority queue from the
low-priority queue. The lock of the call gave a state `st` (`locked self = some st`), and the
condition was called on `st` and returned `true`. Hypotheses: the contract of opaque
`AsyncTask::queue_if` (`QueueIfContract`) with the observation `locked` of its lock, and its
outcome at `hi_prio = true`.
Intent: doc comment of `queue_hi` (async_task.rs:138-140); the doc comment async_task.rs:177-179 and
the code async_task.rs:185-187 (the job is added when the condition, called on the locked state,
returns `true`). -/
@[step]
theorem queue_hi_spec {F : Type} (inst : core.ops.function.FnOnce F async_task.Shelf Unit)
    (locked : QueueLock) (calls : QueueCalls F)
    (self : async_task.AsyncTask) (f : F) (b : Bool)
    (disposition : QueueJobDisposition)
    (hc : QueueIfContract inst locked calls self () f true disposition)
    (h : queue_if (alwaysTrueCond inst) inst self () f true = ok b) :
    queue_hi inst self f ⦃ (result : Unit) =>
      b = true ∧ disposition = .movedToQueue ∧
      ∃ st, locked self = some st ∧ calls self () f true = [(st, true)] ∧
        (alwaysTrueCond inst).call_once () st = ok true ⦄ := by
  unfold queue_hi
  step with queue_spec inst locked calls self f true b disposition hc h as
    ⟨hb, hd, st, hl, hcs, hcl⟩
  exact ⟨hb, hd, st, hl, hcs, hcl⟩

end keystore2.async_task.AsyncTask
