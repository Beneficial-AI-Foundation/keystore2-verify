/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Permission
import Keystore2Verify.Proofs.Lemmas.BootLevelKeysBind
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-! `check_keystore_permission` calls `getcon`, adds a message to its error, and then checks the
permission of the caller against that context. The theorems below name the outcome of each call.
`contextCStr ctx = ok c` says that the context `ctx` has the view `c` as a `CStr`. -/

namespace Keystore2Verify.Permission
open Aeneas Aeneas.Std Result keystore2
open core.ffi.c_str
open Keystore2Verify.Externals
open core.result.Result.Insts.CoreOpsTry renaming branch → tryBranch
open core.result.Result.Insts.CoreOpsTry_traitFromResidualResult
  renaming from_residual → fromResidual
open core.fmt.rt.Argument renaming new_debug → argNewDebug
open Aeneas.Std.core.fmt.Arguments renaming «new» → argumentsNew
open core.result.Result.Insts.AnyhowContext renaming context → resultContext
open anyhow.Error.Insts renaming AnyhowContextExtStdError → AnyhowExtStdError
open anyhow.context.ext.StdError renaming Blanket → StdBlanket
open keystore2_selinux.Error.Insts renaming CoreErrorError → SelinuxErrorError
open permission.KeyPermSet.Insts renaming CoreConvertFromKeyPerm → keyPermIntoSet
open permission.KeyPermSet.Insts.CoreIterTraitsCollectIntoIteratorKeyPermIntoIter
  renaming into_iter → setIntoIter
open permission.KeystorePerm.Insts
open Keystore2Verify.BootLevelKeys

/-- conditional: if `getcon` returns the context `ctx`, and the check of `perm` against it returns
`Ok`, then the function returns `Ok`. Hypotheses: the `context` assumption for an `anyhow::Error`
result with a `&str` message (`AnyhowStrCtxSpec`, it keeps an `Ok`), and the outcomes of `getcon`,
of the view of `ctx` as a `CStr`, and of `check_permission` for the class `keystore2` and `perm`. -/
theorem check_keystore_permission_ok (root : anyhow.Error → ErrRoot)
    (hctx : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (caller_ctx : CStr) (perm : permission.KeystorePerm)
    (ctx : keystore2_selinux.Context) (c : CStr)
    (hget : keystore2_selinux.getcon = ok (.Ok ctx)) (hc : contextCStr ctx = ok c)
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      perm = ok (.Ok ())) :
    permission.check_keystore_permission caller_ctx perm = ok (.Ok ()) := by
  have hc' : contextCStr ctx = ok c := hc
  unfold permission.check_keystore_permission
  simp [hget, hctx.1, tryBranch, hc', hcheck]

/-- conditional: if `getcon` returns an error `e`, the function returns an error with the same
root cause as `e`. In the Rust source this path returns before `check_permission` is called.
Hypotheses: the `context` assumption of
`check_keystore_permission_ok`, and the outcome of `getcon`. -/
theorem check_keystore_permission_getcon_err (root : anyhow.Error → ErrRoot)
    (hctx : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (caller_ctx : CStr) (perm : permission.KeystorePerm)
    (e : anyhow.Error) (hget : keystore2_selinux.getcon = ok (.Err e)) :
    ∃ e', permission.check_keystore_permission caller_ctx perm = ok (.Err e') ∧
      root e' = root e := by
  choose f hf1 hf2 using hctx.2
  unfold permission.check_keystore_permission
  simp [hget, hf1, tryBranch, fromResidual, hf2]

/-- conditional: if `getcon` returns the context `ctx` and the check of `perm` returns an error
`e`, the function returns the same error `e`. Hypotheses: the `context` assumption of
`check_keystore_permission_ok` (the `context` call of `getcon` keeps the `Ok`), and the outcomes
of `getcon`, of the view of `ctx`, and of `check_permission`. -/
theorem check_keystore_permission_check_err (root : anyhow.Error → ErrRoot)
    (hctx : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (caller_ctx : CStr) (perm : permission.KeystorePerm)
    (ctx : keystore2_selinux.Context) (c : CStr) (e : anyhow.Error)
    (hget : keystore2_selinux.getcon = ok (.Ok ctx)) (hc : contextCStr ctx = ok c)
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      perm = ok (.Err e)) :
    permission.check_keystore_permission caller_ctx perm = ok (.Err e) := by
  have hc' : contextCStr ctx = ok c := hc
  unfold permission.check_keystore_permission
  simp [hget, hctx.1, tryBranch, hc', hcheck]

/-- Successful authorization used the returned context and a successful check of this permission. -/
theorem check_keystore_permission_ok_of_result (root : anyhow.Error → ErrRoot)
    (hctx : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (caller_ctx : CStr) (perm : permission.KeystorePerm)
    (h : permission.check_keystore_permission caller_ctx perm = ok (.Ok ())) :
    ∃ ctx c, keystore2_selinux.getcon = ok (.Ok ctx) ∧ contextCStr ctx = ok c ∧
      keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c perm =
        ok (.Ok ()) := by
  choose f hf1 hf2 using hctx.2
  unfold permission.check_keystore_permission at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨r, hr, r1, hr1, cf, hcf, h⟩ := h
  cases r with
  | Ok ctx =>
    rw [hctx.1] at hr1
    simp only [Result.ok.injEq] at hr1; subst hr1
    simp only [tryBranch, ok.injEq] at hcf
    subst hcf
    simp only [bind_eq_ok_iff] at h
    obtain ⟨c, hc, h⟩ := h
    exact ⟨ctx, c, hr, hc, h⟩
  | Err e =>
    rw [hf1] at hr1
    simp only [Result.ok.injEq] at hr1; subst hr1
    simp only [tryBranch, ok.injEq] at hcf
    subst hcf
    simp [fromResidual] at h

end Keystore2Verify.Permission

namespace keystore2.permission
open Aeneas Aeneas.Std Result Keystore2Verify.Externals Keystore2Verify.Permission
open core.ffi.c_str
open permission.KeystorePerm.Insts

/-- **Spec theorem for `keystore2::permission::check_keystore_permission`**

boundary(keystore2_selinux::getcon, keystore2_selinux::Context::deref,
keystore2_selinux::check_permission): the result comes from the opaque SELinux calls `getcon`,
`Context::deref`, and `check_permission` together with `AnyhowStrCtxSpec` for `.context(..)`.
conditional: on returning runs of `getcon`, `Context::deref`, and `check_permission` for `perm` in
class `keystore2`, `check_keystore_permission` returns `Ok ()` iff `getcon` returned a target
context `ctx` (view `c`) and `check_permission` authorized `caller_ctx` for `perm` against `c`;
otherwise it returns `Err e` where either `getcon` returned an error with the same root cause as
`e` or `check_permission` returned `Err e`.
Intent: permission.rs:267-270. -/
@[step]
theorem check_keystore_permission_spec
    (root : anyhow.Error → ErrRoot)
    (h_ctx : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (caller_ctx : CStr) (perm : permission.KeystorePerm)
    (h_getcon : keystore2_selinux.getcon ⦃ fun _ => True ⦄)
    (h_deref : ∀ ctx, keystore2_selinux.getcon = ok (.Ok ctx) → ∃ c, contextCStr ctx = ok c)
    (h_check : ∀ ctx c, keystore2_selinux.getcon = ok (.Ok ctx) → contextCStr ctx = ok c →
      ∃ r, keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c perm =
        ok r) :
    check_keystore_permission caller_ctx perm ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok () =>
        ∃ ctx c, keystore2_selinux.getcon = ok (.Ok ctx) ∧ contextCStr ctx = ok c ∧
          keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c perm =
            ok (.Ok ())
      | .Err e =>
        (∃ e_get, keystore2_selinux.getcon = ok (.Err e_get) ∧ root e = root e_get) ∨
        (∃ ctx c, keystore2_selinux.getcon = ok (.Ok ctx) ∧ contextCStr ctx = ok c ∧
          keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c perm =
            ok (.Err e)) ⦄ := by
  unfold check_keystore_permission
  step with Keystore2Verify.StepAdapters.spec_with_eq h_getcon as ⟨r, hr⟩
  cases r with
  | Ok ctx =>
    step with Keystore2Verify.SpecStyle.of_eq_ok (h_ctx.1 ctx _) as ⟨r1, hr1⟩
    subst r1
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨c, hc⟩ := h_deref ctx hr
    have hc' : keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref ctx = ok c := hc
    step with Keystore2Verify.SpecStyle.of_eq_ok hc' as ⟨c', hc_eq⟩
    subst c'
    obtain ⟨r_chk, hr_chk⟩ := h_check ctx c hr hc
    step with Keystore2Verify.SpecStyle.of_eq_ok hr_chk as ⟨res, hres⟩
    subst res
    cases r_chk with
    | Ok u =>
      cases u
      exact ⟨ctx, c, hr, hc, hr_chk⟩
    | Err e =>
      exact Or.inr ⟨ctx, c, hr, hc, hr_chk⟩
  | Err e_get =>
    obtain ⟨e', he', hroot⟩ := h_ctx.2 e_get _
    step with Keystore2Verify.SpecStyle.of_eq_ok he' as ⟨r1, hr1⟩
    subst r1
    step*

end keystore2.permission
