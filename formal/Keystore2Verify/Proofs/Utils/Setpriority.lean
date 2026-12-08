import Keystore2Verify.Specs.Defs.Utils

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open libc.unix.linux_like.linux.gnu renaming PRIO_PROCESS → prioProcess,
  setpriority → libcSetpriority

/-- boundary(utils::errno_clear, libc::setpriority, utils::errno_read): relates `utils::setpriority`
to the shared current-thread state `ThreadPrioState` through the per-invocation contract
`SetprioritySpec s0 s1 s2 prio canRaise` (independent of any `getpriority` call's `errno_read`):
`errno` is cleared (`s0 → s1`), then `libc::setpriority(PRIO_PROCESS, 0, prio)` runs (`s1 → s2`).
conditional: when the post-call `errno` is 0 (`s2.errno = 0`), every normally returning invocation
of `utils::setpriority prio` executes `SetpriorityTrace s0 s1 s2 prio 0#i32 canRaise`, updating
the thread's nice value to `clampNice prio.val` (in `[-20, 19]`, respecting `canRaise` when raising
priority). The post-state `s2` feeds directly into a subsequent `GetprioritySpec s2 g1 g2`
(`SetpriorityTrace.then_getpriority`). In the Rust source this path does not read `errno` or log.
Intent: the doc comment utils.rs:852-855 (a best-effort wrapper around `setpriority` for the
current thread: failures are logged, not returned) and the caller `self_renice`
(utils.rs:873-879). -/
theorem setpriority_ok (s0 s1 s2 : ThreadPrioState) (prio : Std.I32)
    (canRaise : Int → Int → Prop)
    (hprio : SetprioritySpec s0 s1 s2 prio canRaise)
    (hsuc : s2.errno = 0#i32) :
    utils.setpriority prio = ok () →
      SetpriorityTrace s0 s1 s2 prio 0#i32 canRaise ∧
      (clampNice prio.val < s0.nice → canRaise s0.nice (clampNice prio.val)) ∧
      s2.nice = clampNice prio.val ∧ ValidNice s2.nice := by
  sorry

/-- boundary(utils::errno_clear, libc::setpriority, utils::errno_read): relates `utils::setpriority`
to the shared current-thread state `ThreadPrioState` through `SetprioritySpec s0 s1 s2 prio canRaise`:
`errno` is cleared, then `libc::setpriority(PRIO_PROCESS, 0, prio)` fails (`s2.errno ≠ 0`), then
`errno` is read from `s2`.
conditional: when `s2.errno ≠ 0`, every normally returning best-effort invocation of
`utils::setpriority prio` executes `SetpriorityTrace s0 s1 s2 prio (-1)#i32 canRaise` leaving the
thread's priority unchanged (`s2.nice = s0.nice`), and separately when `Warn` logging is enabled
(`ExternalsMore.LogLevelEnabled log.Level.Warn`), executes `log::__private_api::log` at target
`"keystore2::utils"` and level `Warn`, dispatching the warning log without assuming a total
`LogPrivateApiLogSpec` premise.
Intent: the doc comment utils.rs:852-855 (a best-effort wrapper around `setpriority` for the
current thread: failures are logged, not returned) and the caller `self_renice`
(utils.rs:873-879). -/
theorem setpriority_failed (s0 s1 s2 : ThreadPrioState) (prio : Std.I32)
    (canRaise : Int → Int → Prop)
    (hprio : SetprioritySpec s0 s1 s2 prio canRaise)
    (hfail : s2.errno ≠ 0#i32)
    (logged : Str → log.Level → Bool) (hdispatch : ExternalsMore.LogDispatchSpec logged) :
    utils.setpriority prio = ok () →
      SetpriorityTrace s0 s1 s2 prio (-1)#i32 canRaise ∧
      s2.nice = s0.nice ∧
      (ExternalsMore.LogLevelEnabled log.Level.Warn →
        logged (toStr "keystore2::utils") log.Level.Warn = true) := by
  sorry

/-- boundary(utils::errno_clear, libc::setpriority, utils::errno_read): the statement pins the
outcomes of the calls, which run in this order on the calling thread: `errno` is cleared, then
`setpriority(PRIO_PROCESS, 0, prio)` runs, then, only when it returned a value other than 0,
`errno` is read. The new priority of the thread is ambient state that the model does not represent
(idealisation I9).
conditional: if `errno_clear` fails with `e`, `setpriority` fails with `e`. Hypothesis: the
outcome of the opaque call (`hcl`).
Intent: the doc comment utils.rs:852-855 (a best-effort wrapper around `setpriority` for the
current thread: failures are logged, not returned) and the caller `self_renice`
(utils.rs:873-879). -/
theorem setpriority_fail_clear (prio : Std.I32) (e : Error) (hcl : utils.errno_clear = fail e) :
    utils.setpriority prio = fail e := by
  sorry

/-- boundary(utils::errno_clear, libc::setpriority, utils::errno_read): the statement pins the
outcomes of the calls, which run in this order on the calling thread: `errno` is cleared, then
`setpriority(PRIO_PROCESS, 0, prio)` runs, then, only when it returned a value other than 0,
`errno` is read. The new priority of the thread is ambient state that the model does not represent
(idealisation I9).
conditional: if `errno_clear` returns `()` and the constant `PRIO_PROCESS` fails with `e`,
`setpriority` fails with `e`. Hypotheses: `hcl`, `hp`.
Intent: the doc comment utils.rs:852-855 (a best-effort wrapper around `setpriority` for the
current thread: failures are logged, not returned) and the caller `self_renice`
(utils.rs:873-879). -/
theorem setpriority_fail_prio (prio : Std.I32) (e : Error) (hcl : utils.errno_clear = ok ())
    (hp : prioProcess = fail e) : utils.setpriority prio = fail e := by
  sorry

/-- boundary(utils::errno_clear, libc::setpriority, utils::errno_read): the statement pins the
outcomes of the calls, which run in this order on the calling thread: `errno` is cleared, then
`setpriority(PRIO_PROCESS, 0, prio)` runs, then, only when it returned a value other than 0,
`errno` is read. The new priority of the thread is ambient state that the model does not represent
(idealisation I9).
conditional: if the first two calls return normally and the libc call `setpriority` fails
with `e`, `setpriority` fails with `e`. Hypotheses: `hcl`, `hp` (`PRIO_PROCESS` is `ok p`), `hr`.
Intent: the doc comment utils.rs:852-855 (a best-effort wrapper around `setpriority` for the
current thread: failures are logged, not returned) and the caller `self_renice`
(utils.rs:873-879). -/
theorem setpriority_fail_libc (prio : Std.I32) (p : Std.U32) (e : Error)
    (hcl : utils.errno_clear = ok ()) (hp : prioProcess = ok p)
    (hr : libcSetpriority p 0#u32 prio = fail e) : utils.setpriority prio = fail e := by
  sorry

/-- boundary(utils::errno_clear, libc::setpriority, utils::errno_read): the statement pins the
outcomes of the calls, which run in this order on the calling thread: `errno` is cleared, then
`setpriority(PRIO_PROCESS, 0, prio)` runs, then, only when it returned a value other than 0,
`errno` is read. The new priority of the thread is ambient state that the model does not represent
(idealisation I9).
conditional: if the libc call returns a value other than 0 and `errno_read` fails with `e`,
`setpriority` fails with `e`. In the Rust source this path returns before logging. Hypotheses:
`hcl`, `hp`, `hr` (the libc call returns `ok r` with `r ≠ 0`), `he`.
Intent: the doc comment utils.rs:852-855 (a best-effort wrapper around `setpriority` for the
current thread: failures are logged, not returned) and the caller `self_renice`
(utils.rs:873-879). -/
theorem setpriority_fail_errno (prio : Std.I32) (p : Std.U32) (r : Std.I32) (e : Error)
    (hcl : utils.errno_clear = ok ()) (hp : prioProcess = ok p)
    (hr : libcSetpriority p 0#u32 prio = ok r) (hne : r ≠ 0#i32)
    (he : utils.errno_read = fail e) : utils.setpriority prio = fail e := by
  sorry

end Keystore2Verify.Utils
