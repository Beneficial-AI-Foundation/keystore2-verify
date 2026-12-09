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
Single-call scope (idealisation I3): `SetprioritySpec` does not mention `utils.errno_read`, so in
one interpretation this statement can apply together with `getpriority_ok` (which needs
`utils.errno_read = ok 0#i32`).
conditional: when the post-call `errno` is 0 (`s2.errno = 0`, a condition on the modelled state:
the wrapper skips `errno_read` on success), every normally returning invocation of
`utils::setpriority prio` executes `SetpriorityTrace s0 s1 s2 prio 0#i32 canRaise`, updating the
thread's nice value to `clampNice prio.val` (in `[-20, 19]`, respecting `canRaise` when raising
priority above the nice value `s1.nice` at the libc call). Another thread or process may change
the nice value between entry `s0` and the libc call `s1` (utils.rs:871-872); when none does
(`EnvNiceUnchanged s0 s1`), the raise condition is the one on the entry value `s0.nice`. The
post-state `s2` can start a subsequent `GetpriorityTrace s2 g1 g2`
(`SetpriorityTrace.then_getpriority`, under `EnvNiceUnchanged s2 g1`); a closed `GetprioritySpec`
at `s2` is not a second observation of the nullary `utils.getpriority` in the same interpretation
(idealisation I3). In the Rust source this path does not read `errno` or log. The forward
statement is `setpriority_ok_returns`.
Intent: the doc comment utils.rs:852-855 (a best-effort wrapper around `setpriority` for the
current thread: failures are logged, not returned) and the caller `self_renice`
(utils.rs:873-879). -/
theorem setpriority_ok (s0 s1 s2 : ThreadPrioState) (prio : Std.I32)
    (canRaise : Int → Int → Prop)
    (hprio : SetprioritySpec s0 s1 s2 prio canRaise)
    (hsuc : s2.errno = 0#i32) :
    utils.setpriority prio = ok () →
      SetpriorityTrace s0 s1 s2 prio 0#i32 canRaise ∧
      (clampNice prio.val < s1.nice → canRaise s1.nice (clampNice prio.val)) ∧
      s2.nice = clampNice prio.val ∧ ValidNice s2.nice ∧
      (EnvNiceUnchanged s0 s1 →
        clampNice prio.val < s0.nice → canRaise s0.nice (clampNice prio.val)) := by
  sorry

/-- boundary(utils::errno_clear, libc::setpriority, utils::errno_read): forward statement for one
call of `utils::setpriority` under the assumed single-call contract
`SetprioritySpec s0 s1 s2 prio canRaise`.
Single-call scope (idealisation I3), as `setpriority_ok`.
conditional: when `errno_clear` returns, `PRIO_PROCESS` is `p` and `libc::setpriority(p, 0, prio)`
returns 0, `utils::setpriority prio` returns `()` without reading `errno` or logging, with
`SetpriorityTrace s0 s1 s2 prio 0#i32 canRaise`, the raise condition on the nice value `s1.nice`
at the libc call, `s2.nice = clampNice prio.val`, `s2.errno = 0`, `ValidNice s2.nice`, and the
raise condition on the entry value `s0.nice` when no other actor changes the nice value between
entry and the libc call (`EnvNiceUnchanged s0 s1`). A stub of `setpriority` that always fails
does not satisfy it. Hypotheses: `hcl`, `hp`, `hr`.
Intent: the doc comment utils.rs:852-855 (a best-effort wrapper around `setpriority` for the
current thread: failures are logged, not returned) and the caller `self_renice`
(utils.rs:873-879). -/
theorem setpriority_ok_returns (s0 s1 s2 : ThreadPrioState) (prio : Std.I32)
    (canRaise : Int → Int → Prop)
    (hprio : SetprioritySpec s0 s1 s2 prio canRaise)
    (p : Std.U32)
    (hcl : utils.errno_clear = ok ()) (hp : prioProcess = ok p)
    (hr : libcSetpriority p 0#u32 prio = ok 0#i32) :
    utils.setpriority prio = ok () ∧
      SetpriorityTrace s0 s1 s2 prio 0#i32 canRaise ∧
      (clampNice prio.val < s1.nice → canRaise s1.nice (clampNice prio.val)) ∧
      s2.nice = clampNice prio.val ∧ s2.errno = 0#i32 ∧ ValidNice s2.nice ∧
      (EnvNiceUnchanged s0 s1 →
        clampNice prio.val < s0.nice → canRaise s0.nice (clampNice prio.val)) := by
  sorry

/-- boundary(utils::errno_clear, libc::setpriority, utils::errno_read): relates one call of
`utils::setpriority` to the shared current-thread state `ThreadPrioState` through the assumed
single-call contract `SetprioritySpec s0 s1 s2 prio canRaise`: `errno` is cleared, then
`libc::setpriority(PRIO_PROCESS, 0, prio)` fails (`s2.errno ≠ 0`), then `errno` is read.
Single-call scope (idealisation I3). The read value reaches only the `warn!` text, which the model
does not specify (idealisations I6, I10), so neither `SetprioritySpec` nor this statement equates
it with `s2.errno`. This statement is therefore not vacuous on the failing path of `self_renice`
(utils.rs:873-879): its premises hold together with those of `getpriority_ok`
(`utils.errno_read = ok 0#i32`) in one Lean interpretation of the closed symbols (witness
`WitnessB7.thread_priority_shared_read_satisfiable`).
conditional: when `s2.errno ≠ 0`, every normally returning best-effort invocation of
`utils::setpriority prio` executes `SetpriorityTrace s0 s1 s2 prio (-1)#i32 canRaise`: the failed
libc call writes no nice value (`s2.nice = s1.nice`, the value at the libc call; another thread or
process may change it between entry and the libc call, utils.rs:871-872, and when none does,
`EnvNiceUnchanged s0 s1`, `s2.nice = s0.nice`), and the wrapper reads `errno` after the failed
libc call (`∃ e, utils.errno_read = ok e`). This read holds on every returning failure path, also
when `Warn` logging is disabled. Separately, when `Warn` logging is enabled
(`ExternalsMore.LogLevelEnabled log.Level.Warn`), the invocation executes
`log::__private_api::log` at target `"keystore2::utils"` and level `Warn`, and the assumed
`ExternalsMore.LogDispatchSpec` records the warning log, without a total `LogPrivateApiLogSpec`
premise. The forward statement is `setpriority_failed_returns`.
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
      s2.nice = s1.nice ∧ (EnvNiceUnchanged s0 s1 → s2.nice = s0.nice) ∧
      (∃ e : Std.I32, utils.errno_read = ok e) ∧
      (ExternalsMore.LogLevelEnabled log.Level.Warn →
        logged (toStr "keystore2::utils") log.Level.Warn = true) := by
  sorry

/-- boundary(utils::errno_clear, libc::setpriority, utils::errno_read): forward statement for one
best-effort call of `utils::setpriority` under the assumed single-call contract
`SetprioritySpec s0 s1 s2 prio canRaise`, the shared `ExternalsMore.LogDispatchSpec` and the
returning-log assumption `ExternalsMore.LogCallReturnsSpec` at target `"keystore2::utils"` and
level `Warn` (logging is disabled, or enabled and `loc` and `log` return).
Single-call scope (idealisation I3). The value `e` that `errno_read` returns reaches only the
`warn!` text, which the model does not specify (idealisations I6, I10), so the statement does not
equate it with `s2.errno`.
conditional: when `errno_clear` returns, `PRIO_PROCESS` is `p`, `libc::setpriority(p, 0, prio)`
returns `r ≠ 0` and `errno_read` returns, `utils::setpriority prio` returns `()` (a failure is
logged, not returned), with `SetpriorityTrace s0 s1 s2 prio (-1)#i32 canRaise`, `s2.errno ≠ 0`,
`s2.nice = s1.nice` (and `s2.nice = s0.nice` under `EnvNiceUnchanged s0 s1`), and, when `Warn`
logging is enabled, the warning log dispatched. A stub of `setpriority` that always fails does not
satisfy it. Hypotheses: `hlogRet`, `hcl`, `hp`, `hr`, `hne`, `he`.
Intent: the doc comment utils.rs:852-855 (a best-effort wrapper around `setpriority` for the
current thread: failures are logged, not returned) and the caller `self_renice`
(utils.rs:873-879). -/
theorem setpriority_failed_returns (s0 s1 s2 : ThreadPrioState) (prio : Std.I32)
    (canRaise : Int → Int → Prop)
    (hprio : SetprioritySpec s0 s1 s2 prio canRaise)
    (logged : Str → log.Level → Bool) (hdispatch : ExternalsMore.LogDispatchSpec logged)
    (hlogRet : ExternalsMore.LogCallReturnsSpec (toStr "keystore2::utils") log.Level.Warn)
    (p : Std.U32) (r e : Std.I32)
    (hcl : utils.errno_clear = ok ()) (hp : prioProcess = ok p)
    (hr : libcSetpriority p 0#u32 prio = ok r) (hne : r ≠ 0#i32)
    (he : utils.errno_read = ok e) :
    utils.setpriority prio = ok () ∧
      SetpriorityTrace s0 s1 s2 prio (-1)#i32 canRaise ∧
      s2.errno ≠ 0#i32 ∧ s2.nice = s1.nice ∧
      (EnvNiceUnchanged s0 s1 → s2.nice = s0.nice) ∧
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
