import Keystore2Verify.Specs.Defs.Utils

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open libc.unix.linux_like.linux.gnu renaming PRIO_PROCESS → prioProcess,
  getpriority → libcGetpriority

/-- boundary(utils::errno_clear, libc::getpriority, utils::errno_read): relates one call of
`utils::getpriority` to the shared current-thread state `ThreadPrioState` through the assumed
single-call contract `GetprioritySpec s0 s1 s2`: `errno` is cleared (`s0 → s1`), then
`libc::getpriority(PRIO_PROCESS, 0)` runs (`s1 → s2`), then `errno` is read from `s2`.
Single-call scope (idealisation I3): `utils.getpriority` is a nullary constant of the translation,
so this statement describes the one observation of it in an interpretation. `SetprioritySpec` does
not constrain `utils.errno_read`, so in one interpretation the premises of this statement hold
together with those of `setpriority_ok` and with those of `setpriority_failed` (a successful
`getpriority` followed by a failed `setpriority`, the failing path of `self_renice`; witness
`WitnessB7.thread_priority_shared_read_satisfiable`).
conditional: whenever `utils::getpriority` returns `Some r`, inverting the returning call establishes
`GetpriorityTrace s0 s1 s2 r 0#i32`, `s2.errno = 0`, `r.val = s1.nice` and `s2.nice = s1.nice`
(the nice value at the libc call, admitting `Some (-1)` when it is `-1` and `errno` is 0), and
`ValidNice r.val` (`-20 ≤ r.val ≤ 19`). Another thread or process may change the nice value
between entry `s0` and the libc call `s1` (utils.rs:871-872); when none does
(`EnvNiceUnchanged s0 s1`), `r.val` and `s2.nice` equal the entry value `s0.nice`. In the Rust
source this path does not log. The forward statement is `getpriority_ok_returns`.
Intent: the doc comment utils.rs:834-836 (a safe wrapper around `getpriority` for the current
thread; `errno` is cleared before the call and checked after it, utils.rs:840) and the caller
`self_renice` (utils.rs:873-879), which needs a value of -1 with `errno` 0 to count as a
priority. -/
theorem getpriority_ok (s0 s1 s2 : ThreadPrioState)
    (hprio : GetprioritySpec s0 s1 s2) (r : Std.I32) :
    utils.getpriority = ok (some r) →
      GetpriorityTrace s0 s1 s2 r 0#i32 ∧ s2.errno = 0#i32 ∧
      r.val = s1.nice ∧ s2.nice = s1.nice ∧ ValidNice r.val ∧
      (EnvNiceUnchanged s0 s1 → r.val = s0.nice ∧ s2.nice = s0.nice) := by
  sorry

/-- boundary(utils::errno_clear, libc::getpriority, utils::errno_read): forward statement for one
call of `utils::getpriority` under the assumed single-call contract `GetprioritySpec s0 s1 s2`.
Single-call scope (idealisation I3), as `getpriority_ok`.
conditional: when `errno_clear` returns, `PRIO_PROCESS` is `p`, `libc::getpriority(p, 0)` returns
`r` and the `errno` read after it is 0, `utils::getpriority` returns `Some r` (also `Some (-1)`),
with `GetpriorityTrace s0 s1 s2 r 0#i32`, `s2.errno = 0`, `r.val = s1.nice`, `s2.nice = s1.nice`,
`ValidNice r.val`, and, when no other actor changes the nice value between entry and the libc
call (`EnvNiceUnchanged s0 s1`), `r.val = s0.nice` and `s2.nice = s0.nice`. A stub of
`getpriority` that always fails does not satisfy it. In the Rust source this path does not log.
Hypotheses: `hcl`, `hp`, `hr`, `he`.
Intent: the doc comment utils.rs:834-836 (a safe wrapper around `getpriority` for the current
thread; `errno` is cleared before the call and checked after it, utils.rs:840) and the caller
`self_renice` (utils.rs:873-879), which needs a value of -1 with `errno` 0 to count as a
priority. -/
theorem getpriority_ok_returns (s0 s1 s2 : ThreadPrioState)
    (hprio : GetprioritySpec s0 s1 s2)
    (p : Std.U32) (r : Std.I32)
    (hcl : utils.errno_clear = ok ()) (hp : prioProcess = ok p)
    (hr : libcGetpriority p 0#u32 = ok r) (he : utils.errno_read = ok 0#i32) :
    utils.getpriority = ok (some r) ∧
      GetpriorityTrace s0 s1 s2 r 0#i32 ∧ s2.errno = 0#i32 ∧
      r.val = s1.nice ∧ s2.nice = s1.nice ∧ ValidNice r.val ∧
      (EnvNiceUnchanged s0 s1 → r.val = s0.nice ∧ s2.nice = s0.nice) := by
  sorry

/-- boundary(utils::errno_clear, libc::getpriority, utils::errno_read): relates one call of
`utils::getpriority` to the shared current-thread state `ThreadPrioState` through the assumed
single-call contract `GetprioritySpec s0 s1 s2`: `errno` is cleared, then
`libc::getpriority(PRIO_PROCESS, 0)` runs, then `errno` is read from `s2`.
Single-call scope (idealisation I3): `utils.getpriority` and `utils.errno_read` are nullary
constants of the translation, so this statement describes the one observation of them in an
interpretation; relating distinct `errno` reads of separate `getpriority` calls needs separate
`readFn` parameters through the open `GetpriorityAssumption`. `SetprioritySpec` does not constrain
`utils.errno_read`.
conditional: whenever `utils::getpriority` returns `None`, inverting the returning call establishes
an `errno` `e ≠ 0` with `GetpriorityTrace s0 s1 s2 (-1)#i32 e` (`s2.nice = s1.nice`, the nice
value at the libc call, and `s2.errno = e ≠ 0`); when no other actor changes the nice value
between entry and the libc call (`EnvNiceUnchanged s0 s1`), `s2.nice = s0.nice`. Separately, when
`Warn` logging is enabled (`ExternalsMore.LogLevelEnabled log.Level.Warn`), the wrapper executes
`log::__private_api::log` at target `"keystore2::utils"` and level `Warn`, dispatching the warning
log without assuming a total `LogPrivateApiLogSpec` premise. The forward statement is
`getpriority_errno_returns`.
Intent: the doc comment utils.rs:834-836 (a safe wrapper around `getpriority` for the current
thread; `errno` is cleared before the call and checked after it, utils.rs:840) and the caller
`self_renice` (utils.rs:873-879), which needs a value of -1 with `errno` 0 to count as a
priority. -/
theorem getpriority_errno (s0 s1 s2 : ThreadPrioState)
    (hprio : GetprioritySpec s0 s1 s2)
    (logged : Str → log.Level → Bool) (hdispatch : ExternalsMore.LogDispatchSpec logged) :
    utils.getpriority = ok none →
      ∃ e, GetpriorityTrace s0 s1 s2 (-1)#i32 e ∧ s2.errno ≠ 0#i32 ∧
        s2.nice = s1.nice ∧ (EnvNiceUnchanged s0 s1 → s2.nice = s0.nice) ∧
        (ExternalsMore.LogLevelEnabled log.Level.Warn →
          logged (toStr "keystore2::utils") log.Level.Warn = true) := by
  sorry

/-- boundary(utils::errno_clear, libc::getpriority, utils::errno_read): forward statement for one
call of `utils::getpriority` under the assumed single-call contract `GetprioritySpec s0 s1 s2`,
the shared `ExternalsMore.LogDispatchSpec` and the returning-log assumption
`ExternalsMore.LogCallReturnsSpec` at target `"keystore2::utils"` and level `Warn` (logging is
disabled, or enabled and `loc` and `log` return).
Single-call scope (idealisation I3), as `getpriority_errno`.
conditional: when `errno_clear` returns, `PRIO_PROCESS` is `p`, `libc::getpriority(p, 0)` returns
`r` and the `errno` read after it is `e ≠ 0`, `utils::getpriority` returns `None`, with
`GetpriorityTrace s0 s1 s2 (-1)#i32 e`, `s2.errno = e ≠ 0`, `s2.nice = s1.nice` (and
`s2.nice = s0.nice` under `EnvNiceUnchanged s0 s1`), and, when `Warn` logging is enabled, the
warning log dispatched. A stub of `getpriority` that always fails does not satisfy it.
Hypotheses: `hlogRet`, `hcl`, `hp`, `hr`, `he`, `hne`.
Intent: the doc comment utils.rs:834-836 (a safe wrapper around `getpriority` for the current
thread; `errno` is cleared before the call and checked after it, utils.rs:840) and the caller
`self_renice` (utils.rs:873-879), which needs a value of -1 with `errno` 0 to count as a
priority. -/
theorem getpriority_errno_returns (s0 s1 s2 : ThreadPrioState)
    (hprio : GetprioritySpec s0 s1 s2)
    (logged : Str → log.Level → Bool) (hdispatch : ExternalsMore.LogDispatchSpec logged)
    (hlogRet : ExternalsMore.LogCallReturnsSpec (toStr "keystore2::utils") log.Level.Warn)
    (p : Std.U32) (r e : Std.I32)
    (hcl : utils.errno_clear = ok ()) (hp : prioProcess = ok p)
    (hr : libcGetpriority p 0#u32 = ok r)
    (he : utils.errno_read = ok e) (hne : e ≠ 0#i32) :
    utils.getpriority = ok none ∧
      GetpriorityTrace s0 s1 s2 (-1)#i32 e ∧ s2.errno = e ∧ s2.errno ≠ 0#i32 ∧
      s2.nice = s1.nice ∧ (EnvNiceUnchanged s0 s1 → s2.nice = s0.nice) ∧
      (ExternalsMore.LogLevelEnabled log.Level.Warn →
        logged (toStr "keystore2::utils") log.Level.Warn = true) := by
  sorry

/-- boundary(utils::errno_clear, libc::getpriority, utils::errno_read): the statement pins the
outcomes of the calls, which run in this order on the calling thread: `errno` is cleared, then
`getpriority(PRIO_PROCESS, 0)` runs, then `errno` is read. The thread's `errno` and priority are
ambient state that the model does not represent (idealisation I9).
conditional: if `errno_clear` fails with `e`, `getpriority` fails with `e`. Hypothesis: the
outcome of the opaque call (`hcl`).
Intent: the doc comment utils.rs:834-836 (a safe wrapper around `getpriority` for the current
thread; `errno` is cleared before the call and checked after it, utils.rs:840) and the caller
`self_renice` (utils.rs:873-879), which needs a value of -1 with `errno` 0 to count as a
priority. -/
theorem getpriority_fail_clear (e : Error) (hcl : utils.errno_clear = fail e) :
    utils.getpriority = fail e := by
  sorry

/-- boundary(utils::errno_clear, libc::getpriority, utils::errno_read): the statement pins the
outcomes of the calls, which run in this order on the calling thread: `errno` is cleared, then
`getpriority(PRIO_PROCESS, 0)` runs, then `errno` is read. The thread's `errno` and priority are
ambient state that the model does not represent (idealisation I9).
conditional: if `errno_clear` returns `()` and the constant `PRIO_PROCESS` fails with `e`,
`getpriority` fails with `e`. Hypotheses: `hcl`, `hp`.
Intent: the doc comment utils.rs:834-836 (a safe wrapper around `getpriority` for the current
thread; `errno` is cleared before the call and checked after it, utils.rs:840) and the caller
`self_renice` (utils.rs:873-879), which needs a value of -1 with `errno` 0 to count as a
priority. -/
theorem getpriority_fail_prio (e : Error) (hcl : utils.errno_clear = ok ())
    (hp : prioProcess = fail e) : utils.getpriority = fail e := by
  sorry

/-- boundary(utils::errno_clear, libc::getpriority, utils::errno_read): the statement pins the
outcomes of the calls, which run in this order on the calling thread: `errno` is cleared, then
`getpriority(PRIO_PROCESS, 0)` runs, then `errno` is read. The thread's `errno` and priority are
ambient state that the model does not represent (idealisation I9).
conditional: if the first two calls return normally and the libc call `getpriority` fails with
`e`, `getpriority` fails with `e`. Hypotheses: `hcl`, `hp` (`PRIO_PROCESS` is `ok p`), `hr`.
Intent: the doc comment utils.rs:834-836 (a safe wrapper around `getpriority` for the current
thread; `errno` is cleared before the call and checked after it, utils.rs:840) and the caller
`self_renice` (utils.rs:873-879), which needs a value of -1 with `errno` 0 to count as a
priority. -/
theorem getpriority_fail_libc (p : Std.U32) (e : Error) (hcl : utils.errno_clear = ok ())
    (hp : prioProcess = ok p) (hr : libcGetpriority p 0#u32 = fail e) :
    utils.getpriority = fail e := by
  sorry

/-- boundary(utils::errno_clear, libc::getpriority, utils::errno_read): the statement pins the
outcomes of the calls, which run in this order on the calling thread: `errno` is cleared, then
`getpriority(PRIO_PROCESS, 0)` runs, then `errno` is read. The thread's `errno` and priority are
ambient state that the model does not represent (idealisation I9).
conditional: if the first three calls return normally and `errno_read` fails with `e`,
`getpriority` fails with `e`. Hypotheses: `hcl`, `hp`, `hr` (the libc call returns `ok r`), `he`.
Intent: the doc comment utils.rs:834-836 (a safe wrapper around `getpriority` for the current
thread; `errno` is cleared before the call and checked after it, utils.rs:840) and the caller
`self_renice` (utils.rs:873-879), which needs a value of -1 with `errno` 0 to count as a
priority. -/
theorem getpriority_fail_errno (p : Std.U32) (r : Std.I32) (e : Error)
    (hcl : utils.errno_clear = ok ()) (hp : prioProcess = ok p)
    (hr : libcGetpriority p 0#u32 = ok r) (he : utils.errno_read = fail e) :
    utils.getpriority = fail e := by
  sorry

end Keystore2Verify.Utils
