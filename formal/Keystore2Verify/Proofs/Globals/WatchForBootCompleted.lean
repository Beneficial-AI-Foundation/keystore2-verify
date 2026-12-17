/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Globals
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `keystore2::globals::watch_for_boot_completed`

`watch_for_boot_completed` makes a watcher of the system property `sys.boot_completed` and waits,
with no timeout, until the property has the value `1`. It returns `Ok(())` when the wait ends, and
an error when the watcher cannot be made or the wait fails.

Source: "keystore2/src/globals.rs"
-/

/-! `watch_for_boot_completed` makes a watcher of the system property `sys.boot_completed` and
waits, with no timeout, until the property has the value `1`. The property store is ambient state
that the model does not represent (idealisation I9): the spec theorem pins the property, the value
waited for and the timeout, and names the outcomes of the two calls (idealisation I3). A wait in
which the property never takes the value blocks forever; such a run does not return, and nothing is
stated about it (idealisation I7): the spec theorem assumes that the two calls return. The root
cause of a property watcher error is not a class that the model knows (`ErrRoot.other`). The
context texts of the Rust source are `keystore2/src/globals.rs:486: PropertyWatcher::new failed`
and `keystore2/src/globals.rs:487: Failed to wait for sys.boot_completed`; they are not specified
(idealisation I6). -/

namespace keystore2.globals
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Globals
open Keystore2Verify.SpecStyle Keystore2Verify.StepAdapters
open keystore2.rustutils.android.system_properties

/-- **Spec theorem for `keystore2::globals::watch_for_boot_completed`**

boundary(PropertyWatcher::new, PropertyWatcher::wait_for_value): the statement pins the
property, the value and the timeout, and the outcomes of the two calls.
conditional: if `PropertyWatcher::new("sys.boot_completed")` returns a watcher `w` and
`w.wait_for_value("1", None)` returns `Ok(())` (the watcher saw the property with the value `1`),
the function returns `Ok(())`. If `PropertyWatcher::new("sys.boot_completed")` returns an error,
the function returns an error; in the Rust source this path returns before `wait_for_value` is
called. This error branch of `new` is counterfactual on Android 17: the name is the fixed literal
`"sys.boot_completed"`, which has no NUL byte, and Android 17's `PropertyWatcher::new` fails only
when `CString::new` finds an interior NUL; the property itself is looked up lazily, at the first
wait, so `new` returns a watcher even for a property that does not exist yet (system/librustutils,
rustutils/src/android/system_properties.rs:44, tag android-17.0.0_r1). The branch is kept only
because `PropertyWatcher.new` is opaque in the extraction, so the model does not exclude it.
If `new` returns a watcher `w` and `w.wait_for_value("1", None)` returns an error, the
function returns an error. The root cause of each error is not a class that the model knows.
Hypotheses: `new` returns, the assumptions for `format` and `from_str_nonconst`, and the assumption
for `Result::context` at the first call; on the path where `new` returns a watcher, `wait_for_value`
returns and the assumption for `Result::context` at the second call.
Intent: the doc comment globals.rs:463-464 (the wait blocks, so it runs on its own thread) and the
caller `await_boot_completed` (globals.rs:470-477), which sets the boot flag only after this
returns `Ok`; the `?` at globals.rs:485-487 and the caller `await_boot_completed`
(globals.rs:470-473), which logs the error and tries again after 5 seconds. -/
@[step]
theorem watch_for_boot_completed_spec (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx1 : WatcherCtxSpec root PropertyWatcher)
    (h_new : PropertyWatcher.new (toStr "sys.boot_completed") ⦃ fun _ => True ⦄)
    (h_wait : ∀ w, PropertyWatcher.new (toStr "sys.boot_completed") = ok (.Ok w) →
      PropertyWatcher.wait_for_value w (toStr "1") none ⦃ fun _ => True ⦄ ∧
        WatcherCtxSpec root Unit) :
    watch_for_boot_completed ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok _ => ∃ w w', PropertyWatcher.new (toStr "sys.boot_completed") = ok (.Ok w) ∧
          PropertyWatcher.wait_for_value w (toStr "1") none = ok (.Ok (), w')
      | .Err e => root e = ErrRoot.other ∧
          ((∃ x, PropertyWatcher.new (toStr "sys.boot_completed") = ok (.Err x)) ∨
            ∃ w w' x, PropertyWatcher.new (toStr "sys.boot_completed") = ok (.Ok w) ∧
              PropertyWatcher.wait_for_value w (toStr "1") none = ok (.Err x, w')) ⦄ := by
  unfold watch_for_boot_completed
  step with spec_with_eq h_new as ⟨r, hr⟩
  step*
  cases r with
  | Err x =>
    have herr1 := (hctx1.2 x s1).elim fun e ⟨he, hroot⟩ =>
      spec_of_ok (p := fun r => ∃ e, r = core.result.Result.Err e ∧ root e = ErrRoot.other)
        he ⟨e, rfl, hroot⟩
    step as ⟨r1, e, hr1, hroot⟩
    subst hr1
    step as ⟨cf, hcf⟩
    subst hcf
    step*
    · exact e
    · rfl
    · subst result_post
      exact ⟨hroot, Or.inl ⟨x, hr⟩⟩
  | Ok w =>
    have hok1 : _ ⦃ (r1 : core.result.Result PropertyWatcher anyhow.Error) => r1 = .Ok w ⦄ :=
      spec_eq_iff_ok.mpr (hctx1.1 w s1)
    step as ⟨r1, hr1⟩
    subst hr1
    step as ⟨cf, hcf⟩
    subst hcf
    obtain ⟨hwait_spec, hctx2⟩ := h_wait w hr
    step with spec_with_eq hwait_spec as ⟨r2, w', hr2⟩
    step*
    cases r2 with
    | Ok u =>
      have hok2 : _ ⦃ (r3 : core.result.Result Unit anyhow.Error) => r3 = .Ok u ⦄ :=
        spec_eq_iff_ok.mpr (hctx2.1 u s3)
      step as ⟨r3, hr3⟩
      subst hr3
      step as ⟨cf1, hcf1⟩
      subst hcf1
      step*
    | Err x =>
      have herr2 := (hctx2.2 x s3).elim fun e ⟨he, hroot⟩ =>
        spec_of_ok (p := fun r => ∃ e, r = core.result.Result.Err e ∧ root e = ErrRoot.other)
          he ⟨e, rfl, hroot⟩
      step as ⟨r3, e, hr3, hroot⟩
      subst hr3
      step as ⟨cf1, hcf1⟩
      subst hcf1
      step*
      · exact e
      · rfl
      · subst result_post
        exact ⟨hroot, Or.inr ⟨w, w', x, hr, hr2⟩⟩

end keystore2.globals
