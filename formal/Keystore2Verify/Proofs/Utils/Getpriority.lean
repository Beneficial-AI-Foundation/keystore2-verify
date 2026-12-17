/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Specs.Defs.Utils

/-!
# Spec theorems for `keystore2::utils::getpriority`

`getpriority` is a safe wrapper around `libc::getpriority` for the current thread. It clears
`errno` before the call and reads it after, so that it can tell the nice value -1 from a failure.
The statements relate one call to the shared thread state `ThreadPrioState` through the assumed
single-call contract `GetprioritySpec`.

Source: "keystore2/src/utils.rs"
-/

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Utils
open libc.unix.linux_like.linux.gnu renaming PRIO_PROCESS → prioProcess,
  getpriority → libcGetpriority

/-- **Spec theorem for `keystore2::utils::getpriority`**

boundary(utils::errno_clear, libc::getpriority, utils::errno_read): forward statement for one
call of `utils::getpriority` under the assumed single-call contract `GetprioritySpec s0 s1 s2`;
on the failure path also the shared `ExternalsMore.LogDispatchSpec` and the returning-log
assumption `ExternalsMore.LogCallReturnsSpec` at target `"keystore2::utils"` and level `Warn`
(logging is disabled, or enabled and `loc` and `log` return). Single-call scope (idealisation I3),
as `getpriority_ok` and `getpriority_errno`.
conditional: when `errno_clear` returns, `PRIO_PROCESS` is `p`, `libc::getpriority(p, 0)` returns
`r` and the `errno` read after it is `e`, then:
if `e` is 0, `utils::getpriority` returns `Some r` (also `Some (-1)`), with
`GetpriorityTrace s0 s1 s2 r 0#i32`, `s2.errno = 0`, `r.val = s1.nice`, `s2.nice = s1.nice`,
`ValidNice r.val`, and, when no other actor changes the nice value between entry and the libc
call (`EnvNiceUnchanged s0 s1`), `r.val = s0.nice` and `s2.nice = s0.nice`; in the Rust source
this path does not log;
if `e` is not 0, `utils::getpriority` returns `None`, with `GetpriorityTrace s0 s1 s2 (-1)#i32 e`,
`s2.errno = e ≠ 0`, `s2.nice = s1.nice` (and `s2.nice = s0.nice` under `EnvNiceUnchanged s0 s1`),
and, when `Warn` logging is enabled, the warning log dispatched.
A stub of `getpriority` that always fails does not satisfy it. Hypotheses: `hcl`, `hp`, `hr`, `he`;
only when `e` is not 0: `hdispatch` and `hlogRet`.
Intent: the doc comment utils.rs:834-836 (a safe wrapper around `getpriority` for the current
thread; `errno` is cleared before the call and checked after it, utils.rs:840) and the caller
`self_renice` (utils.rs:873-879), which needs a value of -1 with `errno` 0 to count as a
priority. -/
@[step]
theorem getpriority_spec (s0 s1 s2 : ThreadPrioState)
    (hprio : GetprioritySpec s0 s1 s2)
    (p : Std.U32) (r e : Std.I32)
    (hcl : errno_clear = ok ()) (hp : prioProcess = ok p)
    (hr : libcGetpriority p 0#u32 = ok r) (he : errno_read = ok e)
    (logged : Str → log.Level → Bool)
    (hdispatch : e ≠ 0#i32 → ExternalsMore.LogDispatchSpec logged)
    (hlogRet : e ≠ 0#i32 →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::utils") log.Level.Warn) :
    getpriority ⦃ (result : Option Std.I32) =>
      (e = 0#i32 → result = some r ∧
        GetpriorityTrace s0 s1 s2 r 0#i32 ∧ s2.errno = 0#i32 ∧
        r.val = s1.nice ∧ s2.nice = s1.nice ∧ ValidNice r.val ∧
        (EnvNiceUnchanged s0 s1 → r.val = s0.nice ∧ s2.nice = s0.nice)) ∧
      (e ≠ 0#i32 → result = none ∧
        GetpriorityTrace s0 s1 s2 (-1)#i32 e ∧ s2.errno = e ∧ s2.errno ≠ 0#i32 ∧
        s2.nice = s1.nice ∧ (EnvNiceUnchanged s0 s1 → s2.nice = s0.nice) ∧
        (ExternalsMore.LogLevelEnabled log.Level.Warn →
          logged (toStr "keystore2::utils") log.Level.Warn = true)) ⦄ := by
  have ht := (hprio p r e hcl hp hr he).2
  unfold getpriority
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hcl
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hp as ⟨p', hp'⟩
  subst p'
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hr as ⟨r', hr'⟩
  subst r'
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr he as ⟨e', he'⟩
  subst e'
  split
  · rename_i hz
    subst e
    step*
    have hs := ht.read_after_libc.symm
    rcases ht.libc_outcome with ⟨_, hv⟩ | ⟨hne, -⟩
    · exact ⟨fun _ => ⟨ht, hs, hv, ht.libc_nice, hv ▸ ht.valid_libc_nice,
        fun h => ⟨hv.trans h, ht.libc_nice.trans h⟩⟩, fun h => (h rfl).elim⟩
    · exact (hne hs).elim
  · rename_i hz
    have hs : s2.errno ≠ 0#i32 := ht.read_after_libc ▸ hz
    rcases ht.libc_outcome with ⟨h, -⟩ | ⟨_, rfl⟩
    · exact (hs h).elim
    · have hdisp : ExternalsMore.LogLevelEnabled log.Level.Warn →
          logged (toStr "keystore2::utils") log.Level.Warn = true := by
        rintro ⟨hstatic, lf, hlevel, hdyn⟩
        rcases hlogRet hz with (h0 | ⟨_, lf', hl', hf⟩) | ⟨_, _, _, _, hlog⟩
        · simp only [h0, ok.injEq, Bool.false_eq_true] at hstatic
        · have hlEq : lf' = lf := by simpa only [hlevel, ok.injEq] using hl'.symm
          subst lf'
          simp only [hf, ok.injEq, Bool.false_eq_true] at hdyn
        · exact hdispatch hz () () _ _ (hlog () ())
      rcases hlogRet hz with (h0 | ⟨h0, lf, hl, hf⟩) | ⟨h0, ⟨lf, hl, hf⟩, l, hloc, hlog⟩
      · step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h0 as ⟨b, hb⟩
        subst b; step*
        exact ⟨fun h => (hz h).elim, fun _ =>
          ⟨ht, ht.read_after_libc.symm, hs, ht.libc_nice,
            fun h => ht.libc_nice.trans h, hdisp⟩⟩
      · step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h0 as ⟨b, hb⟩
        subst b; simp only [↓reduceIte]
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hl as ⟨lf', hlf⟩
        subst lf'
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hf as ⟨b1, hb1⟩
        subst b1; step*
        exact ⟨fun h => (hz h).elim, fun _ =>
          ⟨ht, ht.read_after_libc.symm, hs, ht.libc_nice,
            fun h => ht.libc_nice.trans h, hdisp⟩⟩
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
        exact ⟨fun h => (hz h).elim, fun _ =>
          ⟨ht, ht.read_after_libc.symm, hs, ht.libc_nice,
            fun h => ht.libc_nice.trans h, hdisp⟩⟩

end keystore2.utils

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open libc.unix.linux_like.linux.gnu renaming PRIO_PROCESS → prioProcess,
  getpriority → libcGetpriority

private lemma returningBind {A B : Type} {x : Result A} {f : A → Result B} {y : B}
    (h : Std.bind x f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x <;> simp_all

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
conditional: whenever `utils::getpriority` returns `Some r`, inverting the returning call
establishes `GetpriorityTrace s0 s1 s2 r 0#i32`, `s2.errno = 0`, `r.val = s1.nice` and
`s2.nice = s1.nice` (the nice value at the libc call, admitting `Some (-1)` when it is `-1` and
`errno` is 0), and
`ValidNice r.val` (`-20 ≤ r.val ≤ 19`). Another thread or process may change the nice value
between entry `s0` and the libc call `s1` (utils.rs:871-872); when none does
(`EnvNiceUnchanged s0 s1`), `r.val` and `s2.nice` equal the entry value `s0.nice`. In the Rust
source this path does not log. The forward statement is `keystore2.utils.getpriority_spec`.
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
  intro h
  unfold keystore2.utils.getpriority at h
  obtain ⟨u, hcl, h⟩ := returningBind h
  cases u
  obtain ⟨p, hp, h⟩ := returningBind h
  obtain ⟨r', hr, h⟩ := returningBind h
  obtain ⟨e, he, h⟩ := returningBind h
  have ht := (hprio p r' e hcl hp hr he).2
  split at h
  · rename_i hz
    have hret : r' = r := by simpa using h
    subst r'
    subst e
    have hs := ht.read_after_libc.symm
    rcases ht.libc_outcome with ⟨_, hv⟩ | ⟨hne, -⟩
    · exact ⟨ht, hs, hv, ht.libc_nice, hv ▸ ht.valid_libc_nice,
        ht.nice_eq_entry_of_no_env⟩
    · exact (hne hs).elim
  · obtain ⟨b, -, h⟩ := returningBind h
    cases b
    · simp at h
    · simp only [ite_true] at h
      obtain ⟨lf, -, h⟩ := returningBind h
      obtain ⟨b, -, h⟩ := returningBind h
      cases b
      · simp at h
      · simp only [ite_true] at h
        obtain ⟨_, -, h⟩ := returningBind h
        obtain ⟨_, -, h⟩ := returningBind h
        obtain ⟨_, -, h⟩ := returningBind h
        obtain ⟨_, -, h⟩ := returningBind h
        simp at h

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
`keystore2.utils.getpriority_spec`.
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
  intro h
  unfold keystore2.utils.getpriority at h
  obtain ⟨u, hcl, h⟩ := returningBind h
  cases u
  obtain ⟨p, hp, h⟩ := returningBind h
  obtain ⟨r', hr, h⟩ := returningBind h
  obtain ⟨e, he, h⟩ := returningBind h
  have ht := (hprio p r' e hcl hp hr he).2
  by_cases hz : e = 0#i32
  · simp [hz] at h
  have hs : s2.errno ≠ 0#i32 := ht.read_after_libc ▸ hz
  rcases ht.libc_outcome with ⟨hzero, -⟩ | ⟨_, rfl⟩
  · exact (hs hzero).elim
  simp only [ite_eq_right hz] at h
  refine ⟨e, ht, hs, ht.libc_nice, fun h => ht.libc_nice.trans h, ?_⟩
  intro he
  obtain ⟨hs, lf, hl, hf⟩ := he
  simp only [hs, hl, hf, bind_ok, ite_true] at h
  obtain ⟨_, -, h⟩ := returningBind h
  obtain ⟨_, -, h⟩ := returningBind h
  obtain ⟨l, -, h⟩ := returningBind h
  obtain ⟨u, hlog, -⟩ := returningBind h
  cases u
  exact hdispatch _ _ _ _ hlog

end Keystore2Verify.Utils
