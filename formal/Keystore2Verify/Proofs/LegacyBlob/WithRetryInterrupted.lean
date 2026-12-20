/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::with_retry_interrupted`

`with_retry_interrupted` calls a closure that does a file system call, and calls it again while it
fails with `Interrupted`. It returns the first result that is not an `Interrupted` error.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.LegacyBlob

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::with_retry_interrupted`**

conditional: if the closure `f` returns `r`, and `r` is `Ok` or an error whose kind is not
`Interrupted`, `with_retry_interrupted` returns `r` after that one call: `Ok v` for `Ok v`, and
`Err e` for `Err e`. The closure is dropped when the call returns, which is stated only for a
closure type in `DropSafe` (the closures that keystore2 passes capture `&PathBuf` or two of them:
`DropSafe.pathBuf`, `DropSafe.pathBufPair`). Hypotheses: the outcome of the call of the closure
`f`; on an error, its kind, taken only on that path because only that path reads the kind. The
case of the kind `Interrupted` has no statement: the Rust source calls the closure again, and in
the model a second call returns what the first returned (idealisation I4).
Domain: first attempts that are final (`CallReturns`, idealisation I4); call sites:
legacy_blob.rs:839, 994, 1015, 1170, 1233, 1349, 1352.
Intent: the callers of `with_retry_interrupted` (for example legacy_blob.rs:839-845, 1170-1173),
which use its result as the result of the file system call.
Intent: the code legacy_blob.rs:1089-1095 (an error whose kind is not `Interrupted` is returned)
and its callers (legacy_blob.rs:839-845, 1170-1173), which look at the kind of the error. -/
@[step]
theorem with_retry_interrupted_spec {F T : Type}
    (inst : RetryFn F T) (hds : ExternalsMore.DropSafe F)
    (f : F) (r : core.result.Result T IoError) (h : inst.call f () = ok r)
    (hk : ∀ e, r = .Err e → ∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted) :
    with_retry_interrupted inst f ⦃ (result : core.result.Result T core.io.error.Error) =>
      result = r ⦄ := by
  have _ := hds
  unfold with_retry_interrupted with_retry_interrupted_loop
  rw [loop]
  unfold with_retry_interrupted_loop.body
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h as ⟨r', hr'⟩
  subst hr'
  cases r' with
  | Ok v => step*
  | Err e =>
    obtain ⟨k, hek, hne⟩ := hk e rfl
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hek as ⟨ek, hek'⟩
    subst hek'
    cases ek <;> first
      | exact absurd rfl hne
      | step*

private theorem loop_cont_not_ok {β : Type} (y : β) :
    loop (fun () => ok (ControlFlow.cont () : ControlFlow Unit β)) () ≠ ok y := by
  have hfix : ∀ (u : Unit),
      WP.dspec (loop (fun () => ok (ControlFlow.cont () : ControlFlow Unit β)) u)
        (fun _ => False) := by
    apply loop.fixpoint_induct (motive := fun f => ∀ u, WP.dspec (f u) (fun _ => False))
    · apply Lean.Order.admissible_pi
      intro u
      exact WP.dspec_func_admissible u (fun _ => False)
    · intro f ih u
      simp only [bind_ok]
      exact ih ()
  intro h
  have hd := hfix ()
  rw [h, WP.dspec_ok] at hd
  exact hd

private theorem loop_const_ok {β : Type} (body : Result (ControlFlow Unit β)) (y : β)
    (h : loop (fun () => body) () = ok y) :
    body = ok (ControlFlow.done y) := by
  cases hbody : body with
  | vis eff k =>
    rw [loop, hbody, bind_vis] at h
    exact absurd h vis_not_ok
  | div =>
    rw [loop, hbody, bind_div] at h
    exact absurd h div_not_ok
  | ret cf =>
    cases cf with
    | cont u' =>
      cases u'
      rw [hbody] at h
      exact absurd h (loop_cont_not_ok y)
    | done z =>
      rw [loop, hbody, bind_ok] at h
      cases Result.ok_injective h
      rfl

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::with_retry_interrupted`**

exact: over every closure instance `inst` and state `f`, with no premise on the error kind, if
`with_retry_interrupted inst f` returns `ok y`, then `y` is either `Ok v` or an error `Err e`
whose kind `ioErrorKind e` returns `ok k` with `k ≠ ioInterrupted`. An interrupted first call
never returns in the model (idealisation I4), so the function can never return an `Interrupted`
error.
Intent: legacy_blob.rs:1084-1097 (`with_retry_interrupted` retries on `ErrorKind::Interrupted`
and returns only non-`Interrupted` results); callers such as `read_generic_blob`
(legacy_blob.rs:779) rely on `Interrupted` never escaping. -/
theorem with_retry_interrupted_not_interrupted {F T : Type}
    (inst : RetryFn F T) (f : F) (y : core.result.Result T IoError)
    (h : with_retry_interrupted inst f = ok y) :
    (∃ v, y = .Ok v) ∨
      ∃ e k, y = .Err e ∧ ioErrorKind e = ok k ∧ k ≠ ioInterrupted := by
  unfold with_retry_interrupted with_retry_interrupted_loop at h
  have hbody := loop_const_ok (with_retry_interrupted_loop.body inst f) y h
  unfold with_retry_interrupted_loop.body at hbody
  cases hr : inst.call f () with
  | vis eff k =>
    simp only [hr, bind_vis] at hbody
    exact absurd hbody vis_not_ok
  | div =>
    simp only [hr, bind_div] at hbody
    exact absurd hbody div_not_ok
  | ret r =>
    simp only [hr, bind_ok] at hbody
    cases r with
    | Ok v =>
      have hzv : ControlFlow.done (core.result.Result.Ok v : core.result.Result T IoError) =
          ControlFlow.done y := Result.ok_injective hbody
      injection hzv with hzv
      exact Or.inl ⟨v, hzv.symm⟩
    | Err e =>
      cases hk : core.io.error.Error.kind e with
      | vis eff k =>
        simp only [hk, bind_vis] at hbody
        exact absurd hbody vis_not_ok
      | div =>
        simp only [hk, bind_div] at hbody
        exact absurd hbody div_not_ok
      | ret k =>
        simp only [hk, bind_ok] at hbody
        cases k <;> (
          dsimp only at hbody
          have hcf := Result.ok_injective hbody
          first
            | (cases hcf; done)
            | (cases hcf
               exact Or.inr ⟨e, _, rfl, hk, by intro hne; cases hne⟩))

end keystore2.legacy_blob.LegacyBlobLoader
