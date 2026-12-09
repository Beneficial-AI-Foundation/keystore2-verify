import Keystore2Verify.Specs.Defs.Utils

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open libc.unix.linux_like.linux.gnu renaming PRIO_PROCESS → prioProcess,
  setpriority → libcSetpriority

/-- boundary(utils::errno_clear, libc::setpriority, utils::errno_read): relates one call of
`utils::setpriority` to the shared current-thread state `ThreadPrioState` through the assumed
single-call contract `SetprioritySpec s0 s1 s2 prio canRaise`: `errno` is cleared (`s0 → s1`), then
`libc::setpriority(PRIO_PROCESS, 0, prio)` runs (`s1 → s2`).
Single-call scope (idealisation I3): `SetprioritySpec` and `GetprioritySpec` instantiate the same
nullary `utils.errno_read`. This success path does not read `errno`, so in one interpretation this
statement can apply together with `getpriority_ok` (which needs `utils.errno_read = ok 0#i32`).
conditional: when the post-call `errno` is 0 (`s2.errno = 0`, a condition on the modelled state:
the wrapper skips `errno_read` on success), every normally returning invocation of
`utils::setpriority prio` executes `SetpriorityTrace s0 s1 s2 prio 0#i32 canRaise`, updating the
thread's nice value to `clampNice prio.val` (in `[-20, 19]`, respecting `canRaise` when raising
priority). The post-state `s2` can start a subsequent `GetpriorityTrace s2 g1 g2`
(`SetpriorityTrace.then_getpriority`); a closed `GetprioritySpec` at `s2` is not a second
observation of the nullary `utils.getpriority` in the same interpretation (idealisation I3). In the
Rust source this path does not read `errno` or log.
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

/-- boundary(utils::errno_clear, libc::setpriority, utils::errno_read): relates one call of
`utils::setpriority` to the shared current-thread state `ThreadPrioState` through the assumed
single-call contract `SetprioritySpec s0 s1 s2 prio canRaise`: `errno` is cleared, then
`libc::setpriority(PRIO_PROCESS, 0, prio)` fails (`s2.errno ≠ 0`), then `errno` is read from `s2`.
Single-call scope (idealisation I3): `SetprioritySpec` and `GetprioritySpec` instantiate the same
nullary `utils.errno_read`. This statement observes `utils.errno_read = ok s2.errno` with
`s2.errno ≠ 0`, so in one interpretation it cannot apply together with `getpriority_ok` (which
needs `utils.errno_read = ok 0#i32`); a successful `getpriority` followed by a failed `setpriority`
(a failing path of `self_renice`) needs separate `readFn` parameters through the open
`GetpriorityAssumption` and `SetpriorityAssumption`, or separate interpretations.
conditional: when `s2.errno ≠ 0`, every normally returning best-effort invocation of
`utils::setpriority prio` executes `SetpriorityTrace s0 s1 s2 prio (-1)#i32 canRaise` leaving the
thread's priority unchanged (`s2.nice = s0.nice`), and reads `errno` after the failed libc call:
`∃ e, utils.errno_read = ok e ∧ e = s2.errno ∧ e ≠ 0#i32`. This read holds on every returning
failure path, also when `Warn` logging is disabled. Separately, when `Warn` logging is enabled
(`ExternalsMore.LogLevelEnabled log.Level.Warn`), the invocation executes
`log::__private_api::log` at target `"keystore2::utils"` and level `Warn`, and the assumed
`ExternalsMore.LogDispatchSpec` records the warning log, without a total `LogPrivateApiLogSpec`
premise.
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
      (∃ e : Std.I32, utils.errno_read = ok e ∧ e = s2.errno ∧ e ≠ 0#i32) ∧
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
