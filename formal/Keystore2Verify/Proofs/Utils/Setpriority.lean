import Keystore2Verify.Specs.Defs.Utils

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open libc.unix.linux_like.linux.gnu renaming PRIO_PROCESS → prioProcess,
  setpriority → libcSetpriority

/-- boundary(utils::errno_clear, libc::setpriority, utils::errno_read): the statement pins the
outcomes of the calls and relates them through the shared current-thread state `ThreadPrioState`
(`ThreadPrioritySpec`): `errno` is cleared (`setS0 → setS1`), then `setpriority(PRIO_PROCESS, 0, prio)`
runs (`setS1 → setS2 prio`).
conditional: if `libc::setpriority(PRIO_PROCESS, 0, prio)` returns 0, `setpriority` returns `()`,
`SetpriorityTrace obs.setS0 obs.setS1 (obs.setS2 prio) prio 0#i32 canRaise` holds, and the thread's
nice value becomes `clampNice prio.val` (respecting Linux's `[-20, 19]` clamping and privilege rule
`canRaise` for lowering nice value). In the Rust source this path does not read `errno` and does
not log. Hypotheses: `ThreadPrioritySpec obs canRaise`, `errno_clear` returns `()`, `PRIO_PROCESS`
is `ok p`, and the libc call returns 0.
Intent: the doc comment utils.rs:852-855 (a best-effort wrapper around `setpriority` for the
current thread: failures are logged, not returned) and the caller `self_renice`
(utils.rs:873-879). -/
theorem setpriority_ok (obs : ThreadPriorityObs) (canRaise : Int → Int → Prop)
    (hprio : ThreadPrioritySpec obs canRaise) (prio : Std.I32) (p : Std.U32)
    (hcl : utils.errno_clear = ok ()) (hp : prioProcess = ok p)
    (hr : libcSetpriority p 0#u32 prio = ok 0#i32) :
    utils.setpriority prio = ok () ∧
      SetpriorityTrace obs.setS0 obs.setS1 (obs.setS2 prio) prio 0#i32 canRaise ∧
      (obs.setS2 prio).nice = clampNice prio.val := by
  sorry

/-- boundary(utils::errno_clear, libc::setpriority, utils::errno_read): the statement pins the
outcomes of the calls and relates them through the shared current-thread state `ThreadPrioState`
(`ThreadPrioritySpec`): `errno` is cleared, then `setpriority(PRIO_PROCESS, 0, prio)` fails with
`r ≠ 0`, then `errno` is read from the post-call state `obs.setS2 prio`.
conditional: on failure (`r ≠ 0`), the best-effort wrapper still returns `()`, the state transition
leaves the thread's priority unchanged (`SetpriorityTrace` with `(obs.setS2 prio).nice = obs.setS0.nice`
and `e = (obs.setS2 prio).errno ≠ 0`), and separately a warning log is dispatched when `Warn`
logging is enabled (`PriorityLogLevelEnabled log.Level.Warn → logged log.Level.Warn = true`).
Hypotheses: `ThreadPrioritySpec obs canRaise`, `PriorityLogDispatchSpec logged`, the shared logging
assumptions, `hcl`, `hp`, `hr`, `hne : r ≠ 0#i32`, and `he`.
Intent: the doc comment utils.rs:852-855 (a best-effort wrapper around `setpriority` for the
current thread: failures are logged, not returned) and the caller `self_renice`
(utils.rs:873-879). -/
theorem setpriority_failed (obs : ThreadPriorityObs) (canRaise : Int → Int → Prop)
    (hprio : ThreadPrioritySpec obs canRaise)
    (logged : log.Level → Bool) (hdispatch : PriorityLogDispatchSpec logged)
    (prio : Std.I32) (p : Std.U32) (r e : Std.I32)
    (hmax : LogMaxLevelSpec) (hcmp : LogLevelPartialCmpSpec) (hloc : LogLocSpec)
    (hlog : LogPrivateApiLogSpec)
    (hcl : utils.errno_clear = ok ()) (hp : prioProcess = ok p)
    (hr : libcSetpriority p 0#u32 prio = ok r) (hne : r ≠ 0#i32)
    (he : utils.errno_read = ok e) :
    utils.setpriority prio = ok () ∧
      SetpriorityTrace obs.setS0 obs.setS1 (obs.setS2 prio) prio r canRaise ∧
      (obs.setS2 prio).nice = obs.setS0.nice ∧
      e = (obs.setS2 prio).errno ∧
      (PriorityLogLevelEnabled log.Level.Warn → logged log.Level.Warn = true) := by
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
