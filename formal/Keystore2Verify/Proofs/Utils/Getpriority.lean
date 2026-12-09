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
Single-call scope (idealisation I3): `GetprioritySpec` and `SetprioritySpec` instantiate the same
nullary `utils.errno_read`, and `utils.getpriority` is itself a nullary constant, so this statement
describes the one observation of `utils.getpriority` in an interpretation. In one interpretation it
can apply together with `setpriority_ok`, but not together with `setpriority_failed`, which observes
`utils.errno_read = ok s2.errno` with `s2.errno ≠ 0`; a successful `getpriority` followed by a
failed `setpriority` (a failing path of `self_renice`) needs separate `readFn` parameters through
the open `GetpriorityAssumption` and `SetpriorityAssumption`, or separate interpretations.
conditional: whenever `utils::getpriority` returns `Some r`, inverting the returning call establishes
`GetpriorityTrace s0 s1 s2 r 0#i32`, `s2.errno = 0`, `r.val = s0.nice` (admitting `Some (-1)` when
nice is `-1` and `errno` is 0), and `ValidNice r.val` (`-20 ≤ r.val ≤ 19`). In the Rust source
this path does not log.
Intent: the doc comment utils.rs:834-836 (a safe wrapper around `getpriority` for the current
thread; `errno` is cleared before the call and checked after it, utils.rs:840) and the caller
`self_renice` (utils.rs:873-879), which needs a value of -1 with `errno` 0 to count as a
priority. -/
theorem getpriority_ok (s0 s1 s2 : ThreadPrioState)
    (hprio : GetprioritySpec s0 s1 s2) (r : Std.I32) :
    utils.getpriority = ok (some r) →
      GetpriorityTrace s0 s1 s2 r 0#i32 ∧ s2.errno = 0#i32 ∧
      r.val = s0.nice ∧ ValidNice r.val := by
  sorry

/-- boundary(utils::errno_clear, libc::getpriority, utils::errno_read): relates one call of
`utils::getpriority` to the shared current-thread state `ThreadPrioState` through the assumed
single-call contract `GetprioritySpec s0 s1 s2`: `errno` is cleared, then
`libc::getpriority(PRIO_PROCESS, 0)` runs, then `errno` is read from `s2`.
Single-call scope (idealisation I3): `GetprioritySpec` and `SetprioritySpec` instantiate the same
nullary `utils.errno_read`, so the nonzero `errno` that this statement observes is the one value of
that read in an interpretation; relating distinct `errno` reads of separate calls needs separate
`readFn` parameters through the open `GetpriorityAssumption` and `SetpriorityAssumption`, or
separate interpretations.
conditional: whenever `utils::getpriority` returns `None`, inverting the returning call establishes
an `errno` `e ≠ 0` with `GetpriorityTrace s0 s1 s2 (-1)#i32 e` (`s2.nice = s0.nice` and
`s2.errno = e ≠ 0`), and separately when `Warn` logging is enabled
(`ExternalsMore.LogLevelEnabled log.Level.Warn`), the wrapper executes `log::__private_api::log` at
target `"keystore2::utils"` and level `Warn`, dispatching the warning log without assuming a total
`LogPrivateApiLogSpec` premise.
Intent: the doc comment utils.rs:834-836 (a safe wrapper around `getpriority` for the current
thread; `errno` is cleared before the call and checked after it, utils.rs:840) and the caller
`self_renice` (utils.rs:873-879), which needs a value of -1 with `errno` 0 to count as a
priority. -/
theorem getpriority_errno (s0 s1 s2 : ThreadPrioState)
    (hprio : GetprioritySpec s0 s1 s2)
    (logged : Str → log.Level → Bool) (hdispatch : ExternalsMore.LogDispatchSpec logged) :
    utils.getpriority = ok none →
      ∃ e, GetpriorityTrace s0 s1 s2 (-1)#i32 e ∧ s2.errno ≠ 0#i32 ∧ s2.nice = s0.nice ∧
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
