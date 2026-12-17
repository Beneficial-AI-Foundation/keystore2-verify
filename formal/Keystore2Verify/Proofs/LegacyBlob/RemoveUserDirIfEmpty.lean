/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.LegacyBlob.IsEmptyUser
import Keystore2Verify.Proofs.LegacyBlob.MakeUserPathName
import Keystore2Verify.Proofs.LegacyBlob.WithRetryInterrupted

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::remove_user_dir_if_empty`

`remove_user_dir_if_empty` removes the directory of a user when it is empty. It returns an error
when the test for an empty directory fails.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob

private lemma retry_callReturns_spec {F T : Type}
    (inst : RetryFn F T) (hds : ExternalsMore.DropSafe F) (f : F)
    (h : CallReturns (inst.call f ())) :
    with_retry_interrupted inst f ⦃ _ => True ⦄ := by
  rcases h with ⟨v, hv⟩ | ⟨e, k, hv, hk, hne⟩
  · exact Aeneas.Std.WP.spec_mono
      (with_retry_interrupted_spec inst hds f (.Ok v) hv (fun _ h => by cases h))
      (fun _ _ => trivial)
  · exact Aeneas.Std.WP.spec_mono
      (with_retry_interrupted_spec inst hds f (.Err e) hv
        (fun e' he' => by cases he'; exact ⟨k, hk, hne⟩))
      (fun _ _ => trivial)

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::remove_user_dir_if_empty`**

boundary(std::fs::remove_dir): the statement pins the path `<root>/user_<user>`
(`userDirBytes`) and requires only that the removal returns (`CallReturns`); whether the directory
is removed is file system state that the model does not represent.
conditional: `is_empty_user` returns `r`. If the user directory is empty (`r` is `Ok true`),
`remove_user_dir_if_empty` tries to remove it and returns `Ok ()`, whatever the removal returns.
If the directory is not empty (`Ok false`: a first iterator item, which can be an entry or an
error), it returns `Ok ()` before the directory is removed. If `is_empty_user` returns an error
`e`, it returns an error with the same root cause, before the directory is removed; the cause
chain of the observed error `e` returns the same root on every walk.
Hypotheses: the outcome of `is_empty_user`; the `context` assumption for an `anyhow::Error`; and
the message assumptions. Only on the path of an empty directory: the call `fs::remove_dir` that
the retry loop makes returns, with `Ok` or with an error whose kind is not `Interrupted`, on every
path with the bytes of the directory; the assumptions about the external functions that build and
view paths (`PathSpecs`), with twice the bytes of the directory at most `isize::MAX` bytes
(idealisation I5). Only on the error path: `walks e`.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:1233.
Intent: the doc comment of the caller `remove_keystore_entry` (legacy_blob.rs:1099-1100: "Also
removes the user_<uid> directory on the last migration"): an empty directory of the user is
removed, and a failed removal is not an error of the caller.
Intent: legacy_blob.rs:1230-1235 skips removal and returns `Ok(())` when `is_empty_user` returns
`Ok false`. A first iterator item can be an entry or an error. Failure to open the directory
follows the separate error path (legacy_blob.rs:988-997).
Intent: legacy_blob.rs:1231-1233 propagates the directory-check error before attempting removal. -/
@[step]
theorem remove_user_dir_if_empty_spec (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Bool)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (r : core.result.Result Bool anyhow.Error) (his : is_empty_user self user = ok r)
    (hwalk : ∀ e, r = .Err e → walks e)
    (hps : r = .Ok true → PathSpecs pview view)
    (hlen : r = .Ok true → 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (hr : r = .Ok true →
      ∀ q, pview q = userDirBytes (view self.path) user → CallReturns (removeDirCall q)) :
    remove_user_dir_if_empty self user ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok _ => ∃ b, r = .Ok b
      | .Err e' => ∃ e, r = .Err e ∧ root e' = root e ⦄ := by
  obtain ⟨hfmt, hfrom⟩ := hmsg
  unfold remove_user_dir_if_empty
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr his as ⟨r', hr'⟩
  subst r'
  cases r with
  | Err x =>
    have := fun s => (hctx.2 x s (hwalk x rfl)).elim fun e h =>
      Keystore2Verify.SpecStyle.spec_of_ok
        (p := fun res => ∃ e, res = core.result.Result.Err e ∧ root e = root x)
        h.1 ⟨e, rfl, h.2⟩
    step; step; step; step
    subst r1_post
    step*
  | Ok b =>
    have := fun s => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hctx.1 (Or.inl rfl) b s)
    step; step; step; step
    subst r1_post
    cases b
    · step*
    · have hps' := hps rfl
      have hlen' := hlen rfl
      step
      subst cf_post
      simp only [↓reduceIte]
      step with make_user_path_name_spec pview view hps' self user hlen' as ⟨path, hvp⟩
      obtain ⟨pp, hpp, hvpp⟩ := hps'.2.2.2.2.1 path
      have hcr : CallReturns
          (remove_user_dir_if_empty.closure.Insts.CoreOpsFunctionFnTupleResultTupleError.call
            path ()) := by
        unfold remove_user_dir_if_empty.closure.Insts.CoreOpsFunctionFnTupleResultTupleError.call
        simp only [hpp, bind_ok]
        exact hr rfl pp (by rw [hvpp, hvp])
      step with retry_callReturns_spec
        remove_user_dir_if_empty.closure.Insts.CoreOpsFunctionFnTupleResultTupleError
        ExternalsMore.DropSafe.pathBuf path hcr
      step*

end keystore2.legacy_blob.LegacyBlobLoader
