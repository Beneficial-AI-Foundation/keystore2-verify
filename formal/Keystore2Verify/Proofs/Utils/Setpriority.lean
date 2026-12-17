/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Specs.Defs.Utils

/-!
# Spec theorems for `keystore2::utils::setpriority`

`setpriority` is a best-effort wrapper around `libc::setpriority` for the current thread: a
failure is logged, not returned. The statements relate one call to the shared thread state
`ThreadPrioState` through the assumed single-call contract `SetprioritySpec`.

Source: "keystore2/src/utils.rs"
-/

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Utils
open libc.unix.linux_like.linux.gnu renaming PRIO_PROCESS → prioProcess,
  setpriority → libcSetpriority

/-- **Spec theorem for `keystore2::utils::setpriority`**

boundary(utils::errno_clear, libc::setpriority, utils::errno_read): forward statement for one
best-effort call of `utils::setpriority` under the assumed single-call contract
`SetprioritySpec s0 s1 s2 prio canRaise`; on the failure path also the shared
`ExternalsMore.LogDispatchSpec` and the returning-log assumption `ExternalsMore.LogCallReturnsSpec`
at target `"keystore2::utils"` and level `Warn` (logging is disabled, or enabled and `loc` and
`log` return). Single-call scope (idealisation I3), as `setpriority_ok` and `setpriority_failed`.
The value that `errno_read` returns reaches only the `warn!` text, which the model does not specify
(idealisations I6, I10), so the statement does not equate it with `s2.errno`.
conditional: when `errno_clear` returns, `PRIO_PROCESS` is `p` and `libc::setpriority(p, 0, prio)`
returns `r`, `utils::setpriority prio` returns `()` (a failure is logged, not returned), and:
if `r` is 0, it does not read `errno` or log, with `SetpriorityTrace s0 s1 s2 prio 0#i32 canRaise`,
the raise condition on the nice value `s1.nice` at the libc call, `s2.nice = clampNice prio.val`,
`s2.errno = 0`, `ValidNice s2.nice`, and the raise condition on the entry value `s0.nice` when no
other actor changes the nice value between entry and the libc call (`EnvNiceUnchanged s0 s1`);
if `r` is not 0 and `errno_read` returns, `SetpriorityTrace s0 s1 s2 prio (-1)#i32 canRaise`,
`s2.errno ≠ 0`, `s2.nice = s1.nice` (and `s2.nice = s0.nice` under `EnvNiceUnchanged s0 s1`), and,
when `Warn` logging is enabled, the warning log dispatched.
A stub of `setpriority` that always fails does not satisfy it. Hypotheses: `hcl`, `hp`, `hr`; only
when `r` is not 0: `he`, `hdispatch` and `hlogRet`.
Intent: the doc comment utils.rs:852-855 (a best-effort wrapper around `setpriority` for the
current thread: failures are logged, not returned) and the caller `self_renice`
(utils.rs:873-879). -/
@[step]
theorem setpriority_spec (prio : Std.I32) (s0 s1 s2 : ThreadPrioState)
    (canRaise : Int → Int → Prop)
    (hprio : SetprioritySpec s0 s1 s2 prio canRaise)
    (p : Std.U32) (r : Std.I32)
    (hcl : errno_clear = ok ()) (hp : prioProcess = ok p)
    (hr : libcSetpriority p 0#u32 prio = ok r)
    (he : r ≠ 0#i32 → errno_read ⦃ fun _ => True ⦄)
    (logged : Str → log.Level → Bool)
    (hdispatch : r ≠ 0#i32 → ExternalsMore.LogDispatchSpec logged)
    (hlogRet : r ≠ 0#i32 →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::utils") log.Level.Warn) :
    setpriority prio ⦃ (result : Unit) =>
      result = () ∧
      (r = 0#i32 →
        SetpriorityTrace s0 s1 s2 prio 0#i32 canRaise ∧
        (clampNice prio.val < s1.nice → canRaise s1.nice (clampNice prio.val)) ∧
        s2.nice = clampNice prio.val ∧ s2.errno = 0#i32 ∧ ValidNice s2.nice ∧
        (EnvNiceUnchanged s0 s1 →
          clampNice prio.val < s0.nice → canRaise s0.nice (clampNice prio.val))) ∧
      (r ≠ 0#i32 →
        SetpriorityTrace s0 s1 s2 prio (-1)#i32 canRaise ∧
        s2.errno ≠ 0#i32 ∧ s2.nice = s1.nice ∧
        (EnvNiceUnchanged s0 s1 → s2.nice = s0.nice) ∧
        (ExternalsMore.LogLevelEnabled log.Level.Warn →
          logged (toStr "keystore2::utils") log.Level.Warn = true)) ⦄ := by
  have ht := (hprio p r hcl hp hr).2
  unfold setpriority
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hcl
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hp as ⟨p', hp'⟩
  subst p'
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hr as ⟨r', hr'⟩
  subst r'
  rcases ht.libc_outcome with ⟨rfl, hraise, hnice, hs⟩ | ⟨rfl, hnice, hs⟩
  · step*
    have hv : ValidNice s2.nice := by
      rw [hnice]
      unfold ValidNice clampNice
      omega
    exact ⟨fun _ => ⟨ht, hraise, hnice, hs, hv, fun h => by
      have hq : s1.nice = s0.nice := h
      rw [← hq]
      exact hraise⟩, fun h => (h rfl).elim⟩
  · have hn : (-1)#i32 ≠ 0#i32 := by decide
    have hdisp : ExternalsMore.LogLevelEnabled log.Level.Warn →
        logged (toStr "keystore2::utils") log.Level.Warn = true := by
      rintro ⟨hstatic, lf, hlevel, hdyn⟩
      rcases hlogRet hn with (h0 | ⟨_, lf', hl', hf⟩) | ⟨_, _, _, _, hlog⟩
      · simp only [h0, ok.injEq, Bool.false_eq_true] at hstatic
      · have hlEq : lf' = lf := by simpa only [hlevel, ok.injEq] using hl'.symm
        subst lf'
        simp only [hf, ok.injEq, Bool.false_eq_true] at hdyn
      · exact hdispatch hn () () _ _ (hlog () ())
    simp only [show ((-1)#i32 != 0#i32) = true by decide, ↓reduceIte]
    step with he hn as ⟨errno⟩
    rcases hlogRet hn with (h0 | ⟨h0, lf, hl, hf⟩) | ⟨h0, ⟨lf, hl, hf⟩, l, hloc, hlog⟩
    · step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h0 as ⟨b, hb⟩
      subst b; step*
      exact ⟨fun h => (hn h).elim, fun _ => ⟨ht, hs, hnice, fun h => hnice.trans h, hdisp⟩⟩
    · step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h0 as ⟨b, hb⟩
      subst b; simp only [↓reduceIte]
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hl as ⟨lf', hlf⟩
      subst lf'
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hf as ⟨b1, hb1⟩
      subst b1; step*
      exact ⟨fun h => (hn h).elim, fun _ => ⟨ht, hs, hnice, fun h => hnice.trans h, hdisp⟩⟩
    · step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h0 as ⟨b, hb⟩
      subst b; simp only [↓reduceIte]
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hl as ⟨lf', hlf⟩
      subst lf'
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hf as ⟨b1, hb1⟩
      subst b1; simp only [↓reduceIte]
      step; step
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hloc as ⟨l', hl'⟩
      subst l'
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hlog () _)
      exact ⟨fun h => (hn h).elim, fun _ => ⟨ht, hs, hnice, fun h => hnice.trans h, hdisp⟩⟩

end keystore2.utils

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open libc.unix.linux_like.linux.gnu renaming PRIO_PROCESS → prioProcess,
  setpriority → libcSetpriority

private lemma returningBind {A B : Type} {x : Result A} {f : A → Result B} {y : B}
    (h : Std.bind x f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x <;> simp_all

/-- boundary(utils::errno_clear, libc::setpriority, utils::errno_read): `utils::errno_clear` and
`libc::setpriority` are left opaque by extraction, so the `SetpriorityTrace` and updated nice-value
postconditions come directly from their assumed single-call contract
`SetprioritySpec s0 s1 s2 prio canRaise` on the shared current-thread state `ThreadPrioState`:
`errno` is cleared (`s0 → s1`), then `libc::setpriority(PRIO_PROCESS, 0, prio)` runs (`s1 → s2`).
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
statement is `keystore2.utils.setpriority_spec`.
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
  intro h
  unfold keystore2.utils.setpriority at h
  obtain ⟨u, hcl, h⟩ := returningBind h
  cases u
  obtain ⟨p, hp, h⟩ := returningBind h
  obtain ⟨r', hr, h⟩ := returningBind h
  clear h
  have ht := (hprio p r' hcl hp hr).2
  rcases ht.libc_outcome with ⟨rfl, hraise, hnice, _⟩ | ⟨_, _, hne⟩
  · refine ⟨ht, hraise, hnice, ?_, ?_⟩
    · rw [hnice]
      unfold ValidNice clampNice
      omega
    · intro h
      have hq : s1.nice = s0.nice := h
      rw [← hq]
      exact hraise
  · exact (hne hsuc).elim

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
premise. The forward statement is `keystore2.utils.setpriority_spec`.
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
  intro h
  unfold keystore2.utils.setpriority at h
  obtain ⟨u, hcl, h⟩ := returningBind h
  cases u
  obtain ⟨p, hp, h⟩ := returningBind h
  obtain ⟨r', hr, h⟩ := returningBind h
  have ht := (hprio p r' hcl hp hr).2
  rcases ht.libc_outcome with ⟨_, _, _, hzero⟩ | ⟨rfl, hnice, _⟩
  · exact (hfail hzero).elim
  simp only [show ((-1)#i32 != 0#i32) = true by decide, ite_true] at h
  obtain ⟨e, he, h⟩ := returningBind h
  refine ⟨ht, hnice, ht.fail_nice_eq_entry_of_no_env, ⟨e, he⟩, ?_⟩
  intro he
  obtain ⟨hs, lf, hl, hf⟩ := he
  simp only [hs, hl, hf, bind_ok, ite_true] at h
  obtain ⟨_, -, h⟩ := returningBind h
  obtain ⟨_, -, h⟩ := returningBind h
  obtain ⟨l, -, h⟩ := returningBind h
  exact hdispatch _ _ _ _ h

end Keystore2Verify.Utils
