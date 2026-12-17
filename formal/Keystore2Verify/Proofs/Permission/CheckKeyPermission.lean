/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Permission
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.Error.Sys
import Keystore2Verify.Proofs.Permission.Includes
import Keystore2Verify.Proofs.Permission.KeyPermSet

/-! `check_key_permission` works in this order, and a failing step returns at once:

0. If the access vector is `some av` and `av` includes `perm`, the result is `Ok`. In the Rust
   source this path returns before the domain is looked at.
1. Otherwise, by the domain of the key, it computes the target context. `APP`: the caller uid must
   equal the namespace, and the target is the context of `getcon`. `SELINUX`: the target is the
   lookup of the namespace. `BLOB`: the same lookup, and the caller must also hold `ManageBlob` for
   it. `GRANT`, `KEY_ID` and every other number: an error.
2. The caller must hold `perm` for the target, and the result of that check is the result.

`Covers perm access_vector` says that step 0 applies. The theorems about steps 1 and 2 assume that
it does not (`¬ Covers perm access_vector`): this includes `access_vector = none`.
In the theorems, `contextCStr ctx = ok c` says that the context `ctx` has the view `c` as a
`CStr`.
A hypothesis about a call of `check_permission` is a hypothesis about that call only. The
translation models a repeated call with the same arguments as one pure function, so two calls with
the same arguments have the same outcome in every statement. For the domain `BLOB` with
`perm = ManageBlob`, step 1 and step 2 make the same call. The success statement covers this case:
it covers the runs in which the repeated check gives the same answer each time (`Ok`). A run in
which the policy answer changes between the two calls is outside the model. The final-check error
and failure statements need no separate `perm ≠ ManageBlob` hypothesis: when `perm = ManageBlob`,
the same call cannot both succeed and return the later error or failure.
Where a statement says that an outcome is `fail x`, the generated function returns `fail x` at
once. The statements about `fail` for the lookup and for `getcon` need no assumption: the
generated body binds these results first. -/

namespace Keystore2Verify.Permission
open Aeneas Aeneas.Std Result keystore2
open core.ffi.c_str
open Keystore2Verify.Externals
open core.result.Result.Insts core.convert core.fmt.rt
open Aeneas.Std.core.fmt.Arguments renaming new → argumentsNew
open permission.KeyPermSet.Insts
open permission.KeyPerm.Insts
open permission.KeyPermSet.Insts.CoreConvertFromKeyPerm renaming «from» → setFromKeyPerm

/-- exact: the access vector is `some av` and `av` includes the bit set of `perm`. The result is
`Ok`, for every domain (`GRANT`, `KEY_ID` and unknown numbers included), every caller uid and
every caller context. In the Rust source this path returns before any external function is
called. -/
theorem check_key_permission_covered
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hcov : Covers perm access_vector) :
    permission.check_key_permission caller_uid caller_ctx perm key access_vector = ok (.Ok ()) := by
  obtain ⟨s, o, rfl, ho, hinc⟩ := hcov
  have hb : (s &&& o = o) = True := eq_true hinc
  unfold permission.check_key_permission
  simp [permission.KeyPermSet.includes, ho, lift, hb]

/-- exact: `perm` is `KeyPerm::None` and the access vector is `some av`, for any `av`. The result is
`Ok`, for every domain. This is the case where `perm` has the empty bit set. -/
theorem check_key_permission_none_perm
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (key : KeyDesc)
    (av : permission.KeyPermSet) :
    permission.check_key_permission caller_uid caller_ctx permission.KeyPerm.None key (some av) =
      ok (.Ok ()) := by
  have hz : setFromKeyPerm permission.KeyPerm.None = ok 0#i32 := by
    simp [setFromKeyPerm, lift]; rfl
  unfold permission.check_key_permission
  have hz2 : av &&& 0#i32 = 0#i32 := I32.bv_eq_imp_eq _ _ (by simp)
  simp [permission.KeyPermSet.includes, hz, lift, hz2]

/-- Peel the first step off a successful `do` block: the bound computation succeeded. -/
private theorem bind_ok_inv {α β : Type} {c : Result α} {f : α → Result β} {y : β}
    (h : (do let a ← c; f a) = ok y) : ∃ a, c = ok a ∧ f a = ok y := by
  cases c with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-- `ok` is injective. -/
private theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  simpa using h

/-- A `context` call that satisfies the assumption and receives an `Err` does not return `Ok`. -/
private theorem ctx_err_not_ok {T E Er C : Type} {rE : E → ErrRoot} {rt : Er → ErrRoot}
    {ctx : core.result.Result T E → C → Result (core.result.Result T Er)}
    (hl : ResultContextAssumption rE rt ctx) (x : E) (c : C) (v : T) :
    ctx (.Err x) c ≠ ok (.Ok v) := by
  obtain ⟨e, he, -⟩ := hl.2 x c
  rw [he]; simp

/-- If `s` does not cover `perm`, `includes` of the `KeyPerm` conversion returns `false`. -/
private theorem includes_false (perm : permission.KeyPerm) (s : permission.KeyPermSet)
    (hnc : ¬ Covers perm (some s)) :
    permission.KeyPermSet.includes
        (core.convert.IntoFrom CoreConvertFromKeyPerm) s perm =
      ok false := by
  obtain ⟨o, ho⟩ : ∃ o, setFromKeyPerm perm = ok o :=
    ⟨IScalar.cast .I32 (read_discriminant perm), by simp [setFromKeyPerm, lift]⟩
  have hn : ¬ s &&& o = o := fun h => hnc ⟨s, o, rfl, ho, h⟩
  simp [permission.KeyPermSet.includes, ho, lift, hn]

/-- conditional: the access vector does not cover `perm`, the domain is `APP`, and the caller uid
differs from the namespace. The result is an error whose root cause is
`selinux::Error::PermissionDenied`. Hypothesis: the `context` assumption for a SELinux error with a
`&str` message (`SelinuxStrCtxSpec`). -/
theorem check_key_permission_foreign_app (root : anyhow.Error → ErrRoot)
    (hctx : SelinuxStrCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector)
    (hdom : key.domain = domainApp) (hne : caller_uid ≠ key.nspace) :
    ∃ e, permission.check_key_permission caller_uid caller_ctx perm key access_vector =
        ok (.Err e) ∧ root e = deniedRoot := by
  obtain ⟨e, he, hr⟩ := hctx.2 keystore2_selinux.Error.PermissionDenied
    (toStr "Trying to access key without ownership.")
  refine ⟨e, ?_, by rw [hr]; rfl⟩
  have hne' : (caller_uid != key.nspace) = true := by simpa using hne
  have hd : key.domain = (0#iscalar : Std.I32) := hdom
  rcases access_vector with _ | s
  · unfold permission.check_key_permission
    simp [hd, hne', keystore2_selinux.Error.perm, he]
  · have hn := includes_false perm s hnc
    unfold permission.check_key_permission
    simp [hn, hd, hne', keystore2_selinux.Error.perm, he]

/-- conditional: the access vector does not cover `perm`, the domain is `APP`, the caller uid
equals the namespace, and `getcon` returns an error `e`. The result is an error with the same root
cause as `e`. Hypotheses: the `from_str_nonconst` and `format` assumptions
(`CoreFmtArgumentsFromStrNonconstSpec`, `AllocFmtFormatSpec`), the `context` assumption for an
`anyhow::Error` result with a `String` message and a context value (`AnyhowStringCtxSpec`), and the
outcome of `getcon`. -/
theorem check_key_permission_app_getcon_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AnyhowStringCtxSpec walks root keystore2_selinux.Context)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector)
    (hdom : key.domain = domainApp) (heq : caller_uid = key.nspace)
    (e : anyhow.Error) (hwe : walks e) (hget : keystore2_selinux.getcon = ok (.Err e)) :
    ∃ e', permission.check_key_permission caller_uid caller_ctx perm key access_vector =
        ok (.Err e') ∧ root e' = root e := by
  obtain ⟨a1, h1⟩ := hargs (toStr "keystore2/src/permission.rs:367: getcon failed.")
  obtain ⟨s1, f1⟩ := hfmt a1
  obtain ⟨e', he', hr⟩ := hctx.2 e s1 hwe
  refine ⟨e', ?_, hr⟩
  have hd : key.domain = (0#iscalar : Std.I32) := hdom
  have hne : (caller_uid != key.nspace) = false := by simp [heq]
  rcases access_vector with _ | s <;> unfold permission.check_key_permission <;>
    simp [includes_false, hnc, hd, hne, hget, h1, f1, he',
      core.hint.must_use, CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from]

/-- conditional: the access vector does not cover `perm`, the domain is `SELINUX` or `BLOB`, and
the lookup of the namespace returns an error `e`. The result is an error with the same root cause
as `e`. In the Rust source this path returns before the uid is compared (`SELINUX`, `BLOB`) and
before `check_permission` is called for `BLOB`. Hypotheses:
the assumptions of `check_key_permission_app_getcon_err`, and the outcome of the lookup. -/
theorem check_key_permission_lookup_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AnyhowStringCtxSpec walks root keystore2_selinux.Context)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector)
    (hdom : key.domain = domainSelinux ∨ key.domain = domainBlob)
    (e : anyhow.Error) (hwe : walks e)
    (hlook : permission.lookup_keystore2_key_context key.nspace = ok (.Err e)) :
    ∃ e', permission.check_key_permission caller_uid caller_ctx perm key access_vector =
        ok (.Err e') ∧ root e' = root e := by
  obtain ⟨a1, h1⟩ :=
    hargs (toStr "keystore2/src/permission.rs:370: Domain::SELINUX: Failed to \
      lookup namespace.")
  obtain ⟨a2, h2⟩ :=
    hargs (toStr "keystore2/src/permission.rs:394: Domain::BLOB: Failed to \
      lookup namespace.")
  obtain ⟨s1, f1⟩ := hfmt a1
  obtain ⟨s2, f2⟩ := hfmt a2
  obtain ⟨e1, he1, hr1⟩ := hctx.2 e s1 hwe
  obtain ⟨e2, he2, hr2⟩ := hctx.2 e s2 hwe
  have hd' : key.domain = (2#iscalar : Std.I32) ∨ key.domain = (3#iscalar : Std.I32) := hdom
  rcases hd' with hd | hd
  · refine ⟨e1, ?_, hr1⟩
    rcases access_vector with _ | s <;> unfold permission.check_key_permission <;>
    simp [includes_false, hnc, hd, hlook, h1, f1, he1,
      core.hint.must_use, CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from]
  · refine ⟨e2, ?_, hr2⟩
    rcases access_vector with _ | s <;> unfold permission.check_key_permission <;>
    simp [includes_false, hnc, hd, hlook, h2, f2, he2,
      core.hint.must_use, CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from]

/-- conditional: the access vector does not cover `perm`, the domain is `SELINUX` or `BLOB`, and
the namespace lookup returns `fail x`. The caller returns the same `fail x`; the statement does
not identify the cause of the opaque lookup failure. Hypothesis: the outcome of the lookup.
No shared assumption is needed. -/
theorem check_key_permission_lookup_fail
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector)
    (hdom : key.domain = domainSelinux ∨ key.domain = domainBlob)
    (x : Error) (hlook : permission.lookup_keystore2_key_context key.nspace = fail x) :
    permission.check_key_permission caller_uid caller_ctx perm key access_vector = fail x := by
  have hd' : key.domain = (2#iscalar : Std.I32) ∨ key.domain = (3#iscalar : Std.I32) := hdom
  rcases hd' with hd | hd <;>
  · rcases access_vector with _ | s <;> unfold permission.check_key_permission <;>
    simp [includes_false, hnc, hd, hlook,
      core.hint.must_use, CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from]

/-- conditional: the access vector does not cover `perm`, the domain is `GRANT`, and the access
vector is `some av`. The result is an error whose root cause is
`selinux::Error::PermissionDenied`. Hypotheses: the `format` assumption (`AllocFmtFormatSpec`), and
the `context` assumption for a SELinux error with a `String` message (`SelinuxStringCtxSpec`). -/
theorem check_key_permission_grant_not_granted (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hctx : SelinuxStringCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (av : permission.KeyPermSet)
    (hnc : ¬ Covers perm (some av)) (hdom : key.domain = domainGrant) :
    ∃ e, permission.check_key_permission caller_uid caller_ctx perm key (some av) =
        ok (.Err e) ∧ root e = deniedRoot := by
  obtain ⟨s1, f1⟩ := hfmt ()
  obtain ⟨e', he', hr⟩ := hctx.2 keystore2_selinux.Error.PermissionDenied s1
  refine ⟨e', ?_, hr⟩
  obtain ⟨n, hn⟩ : ∃ n, Keystore2_selinuxClassPermission.name perm =
      ok n := by cases perm <;> exact ⟨_, rfl⟩
  have hd : key.domain = (1#iscalar : Std.I32) := hdom
  unfold permission.check_key_permission
  simp [includes_false, hnc, hd, hn, f1, he', core.fmt.Arguments, Argument,
      keystore2_selinux.Error.perm,
      core.hint.must_use, argumentsNew, Argument.new_display,
      ]

/-- conditional: the domain is `GRANT` and there is no access vector. The result is an error whose
root cause is the keystore2 error with the response code `SYSTEM_ERROR`. Hypotheses: the
`from_str_nonconst` and `format` assumptions, and the `context` assumption for a keystore2 error
with a `String` message (`KsStringCtxSpec`). -/
theorem check_key_permission_grant_no_vector (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (hdom : key.domain = domainGrant) :
    ∃ e, permission.check_key_permission caller_uid caller_ctx perm key none = ok (.Err e) ∧
      root e = .ks sysError := by
  obtain ⟨a1, h1⟩ :=
    hargs (toStr "keystore2/src/permission.rs:379: Cannot check permission \
      for Domain::GRANT without access vector.")
  obtain ⟨s1, f1⟩ := hfmt a1
  obtain ⟨e', he', hr⟩ := hctx.2 sysError s1
  refine ⟨e', ?_, hr⟩
  simp only [sysError] at he'
  have hd : key.domain = (1#iscalar : Std.I32) := hdom
  unfold permission.check_key_permission
  simp [hd, h1, f1, he', error.Error.sys,
      core.hint.must_use, ]

/-- conditional: the access vector does not cover `perm` and the domain is `KEY_ID`. The result is
an error whose root cause is the keystore2 error with the response code `SYSTEM_ERROR`.
Hypotheses: the assumptions of `check_key_permission_grant_no_vector`. -/
theorem check_key_permission_key_id (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector) (hdom : key.domain = domainKeyId) :
    ∃ e, permission.check_key_permission caller_uid caller_ctx perm key access_vector =
        ok (.Err e) ∧ root e = .ks sysError := by
  obtain ⟨a1, h1⟩ :=
    hargs (toStr "keystore2/src/permission.rs:390: Cannot check permission \
      for Domain::KEY_ID.")
  obtain ⟨s1, f1⟩ := hfmt a1
  obtain ⟨e', he', hr⟩ := hctx.2 sysError s1
  refine ⟨e', ?_, hr⟩
  simp only [sysError] at he'
  have hd : key.domain = (4#iscalar : Std.I32) := hdom
  rcases access_vector with _ | s <;> unfold permission.check_key_permission <;>
    simp [includes_false, hnc, hd, h1, f1, he', error.Error.sys,
      core.hint.must_use, ]

/-- conditional: the access vector does not cover `perm` and the domain is not one of the five
named numbers 0 to 4 (a negative number, or 5 and above). The result is an error whose root cause
is the keystore2 error with the response code `INVALID_ARGUMENT`. Hypotheses: the `format`
assumption (`AllocFmtFormatSpec`), and the `context` assumption for a keystore2 error with a
`String` message (`KsStringCtxSpec`). -/
theorem check_key_permission_unknown_domain (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hctx : KsStringCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector)
    (h0 : key.domain ≠ domainApp) (h1 : key.domain ≠ domainGrant)
    (h2 : key.domain ≠ domainSelinux) (h3 : key.domain ≠ domainBlob)
    (h4 : key.domain ≠ domainKeyId) :
    ∃ e, permission.check_key_permission caller_uid caller_ctx perm key access_vector =
        ok (.Err e) ∧ root e = .ks invalidArgumentError := by
  obtain ⟨s1, f1⟩ := hfmt ()
  obtain ⟨e', he', hr⟩ := hctx.2 invalidArgumentError s1
  refine ⟨e', ?_, hr⟩
  simp only [invalidArgumentError] at he'
  rcases access_vector with _ | s
  · unfold permission.check_key_permission
    simp only [bne_iff_ne, ne_eq, IScalar.neq_to_neq_val, core.fmt.Arguments, f1,
      core.hint.must_use, CoreOpsTry.branch, CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from, bind_tc_ok, bind_ok, ite_not, Argument, Argument.new_debug, argumentsNew, he']
    split <;> first
      | exact absurd (by assumption) h0
      | exact absurd (by assumption) h1
      | exact absurd (by assumption) h2
      | exact absurd (by assumption) h3
      | exact absurd (by assumption) h4
      | simp []
  · unfold permission.check_key_permission
    simp only [hnc, not_false_eq_true, includes_false, bne_iff_ne, ne_eq, IScalar.neq_to_neq_val,
      core.fmt.Arguments, f1, core.hint.must_use, CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual, FromSame.from, bind_tc_ok, bind_ok,
      ite_not, Argument, Argument.new_display, argumentsNew, Argument.new_debug, he',
      Bool.false_eq_true, ↓reduceIte]
    split <;> first
      | exact absurd (by assumption) h0
      | exact absurd (by assumption) h1
      | exact absurd (by assumption) h2
      | exact absurd (by assumption) h3
      | exact absurd (by assumption) h4
      | simp []

/-- conditional: the access vector does not cover `perm`, the domain is `BLOB`, the lookup returns
the context `ctx`, and the check of `ManageBlob` returns an error `e`. The function returns the
same error `e`. In the Rust source this path returns before the check of `perm`. Hypotheses: the
assumptions of `check_key_permission_app_getcon_err` (the `context` call of the lookup keeps the
`Ok`), and the outcomes of the lookup, of the view of `ctx`, and of `check_permission` for
`ManageBlob`. -/
theorem check_key_permission_blob_manage_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AnyhowStringCtxSpec walks root keystore2_selinux.Context)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector) (hdom : key.domain = domainBlob)
    (ctx : keystore2_selinux.Context) (c : CStr) (e : anyhow.Error)
    (hlook : permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx))
    (hc : contextCStr ctx = ok c)
    (hmanage : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      permission.KeyPerm.ManageBlob = ok (.Err e)) :
    permission.check_key_permission caller_uid caller_ctx perm key access_vector =
      ok (.Err e) := by
  obtain ⟨a1, h1⟩ :=
    hargs (toStr "keystore2/src/permission.rs:394: Domain::BLOB: Failed to \
      lookup namespace.")
  obtain ⟨s1, f1⟩ := hfmt a1
  have hd : key.domain = (3#iscalar : Std.I32) := hdom
  rcases access_vector with _ | s <;> unfold permission.check_key_permission <;>
    simp [includes_false, hnc, hd, hlook, h1, f1, hctx.1, hc, hmanage,
      core.hint.must_use, CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from]

/-- conditional: the access vector does not cover `perm`, the domain is `APP` (the uid equals the
namespace and `getcon` returns `ctx`) or `SELINUX` (the lookup returns `ctx`), and the check of
`perm` against the view `c` of `ctx` returns `Ok`. The result is `Ok`. Hypotheses: the
`from_str_nonconst` and `format` assumptions, the `context` assumption of
`check_key_permission_app_getcon_err`, and the outcomes of `getcon` or the lookup, of the view of
`ctx`, and of the check of `perm`. -/
theorem check_key_permission_app_selinux_check_ok (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AnyhowStringCtxSpec walks root keystore2_selinux.Context)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector) (c : CStr)
    (ctx : keystore2_selinux.Context) (hc : contextCStr ctx = ok c)
    (htarget : (key.domain = domainApp ∧ caller_uid = key.nspace ∧
        keystore2_selinux.getcon = ok (.Ok ctx)) ∨
      (key.domain = domainSelinux ∧
        permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx)))
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      perm = ok (.Ok ())) :
    permission.check_key_permission caller_uid caller_ctx perm key access_vector =
      ok (.Ok ()) := by
  obtain ⟨a1, h1⟩ := hargs (toStr "keystore2/src/permission.rs:367: getcon failed.")
  obtain ⟨a2, h2⟩ :=
    hargs (toStr "keystore2/src/permission.rs:370: Domain::SELINUX: Failed to \
      lookup namespace.")
  obtain ⟨s1, f1⟩ := hfmt a1
  obtain ⟨s2, f2⟩ := hfmt a2
  rcases htarget with ⟨hd0, heq, hget⟩ | ⟨hd2, hlook⟩
  · have hd : key.domain = (0#iscalar : Std.I32) := hd0
    have hne : (caller_uid != key.nspace) = false := by simp [heq]
    rcases access_vector with _ | s <;> unfold permission.check_key_permission <;>
    simp [includes_false, hnc, hd, hne, hget, h1, f1, hctx.1, hc, hcheck,
      core.hint.must_use, CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from]
  · have hd : key.domain = (2#iscalar : Std.I32) := hd2
    rcases access_vector with _ | s <;> unfold permission.check_key_permission <;>
    simp [includes_false, hnc, hd, hlook, h2, f2, hctx.1, hc, hcheck,
      core.hint.must_use, CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from]

/-- conditional: the same as `check_key_permission_app_selinux_check_ok`, but the check of `perm`
returns an error `e`. The function returns the same error `e`. Hypotheses: the same. -/
theorem check_key_permission_app_selinux_check_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AnyhowStringCtxSpec walks root keystore2_selinux.Context)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector) (c : CStr)
    (ctx : keystore2_selinux.Context) (hc : contextCStr ctx = ok c)
    (htarget : (key.domain = domainApp ∧ caller_uid = key.nspace ∧
        keystore2_selinux.getcon = ok (.Ok ctx)) ∨
      (key.domain = domainSelinux ∧
        permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx)))
    (e : anyhow.Error)
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      perm = ok (.Err e)) :
    permission.check_key_permission caller_uid caller_ctx perm key access_vector =
      ok (.Err e) := by
  obtain ⟨a1, h1⟩ := hargs (toStr "keystore2/src/permission.rs:367: getcon failed.")
  obtain ⟨a2, h2⟩ :=
    hargs (toStr "keystore2/src/permission.rs:370: Domain::SELINUX: Failed to \
      lookup namespace.")
  obtain ⟨s1, f1⟩ := hfmt a1
  obtain ⟨s2, f2⟩ := hfmt a2
  rcases htarget with ⟨hd0, heq, hget⟩ | ⟨hd2, hlook⟩
  · have hd : key.domain = (0#iscalar : Std.I32) := hd0
    have hne : (caller_uid != key.nspace) = false := by simp [heq]
    rcases access_vector with _ | s <;> unfold permission.check_key_permission <;>
    simp [includes_false, hnc, hd, hne, hget, h1, f1, hctx.1, hc, hcheck,
      core.hint.must_use, CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from]
  · have hd : key.domain = (2#iscalar : Std.I32) := hd2
    rcases access_vector with _ | s <;> unfold permission.check_key_permission <;>
    simp [includes_false, hnc, hd, hlook, h2, f2, hctx.1, hc, hcheck,
      core.hint.must_use, CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from]

/-- conditional: the access vector does not cover `perm`, the domain is `BLOB`, the lookup returns
`ctx`, the check of `ManageBlob` against the view `c` of `ctx` returns `Ok`, and the check of
`perm` against `c` returns `Ok`. The result is `Ok`. For `perm = ManageBlob` the two checks are the
same call: the statement covers the runs in which it gives the same answer (`Ok`) both times. A
run in which the policy answer changes between the two calls is outside the model. Hypotheses: the
assumptions of `check_key_permission_app_selinux_check_ok`, and the outcomes of the lookup, of the
view of `ctx`, and of the two checks. -/
theorem check_key_permission_blob_check_ok (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AnyhowStringCtxSpec walks root keystore2_selinux.Context)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector) (hdom : key.domain = domainBlob)
    (ctx : keystore2_selinux.Context) (c : CStr)
    (hlook : permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx))
    (hc : contextCStr ctx = ok c)
    (hmanage : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      permission.KeyPerm.ManageBlob = ok (.Ok ()))
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      perm = ok (.Ok ())) :
    permission.check_key_permission caller_uid caller_ctx perm key access_vector =
      ok (.Ok ()) := by
  obtain ⟨a1, h1⟩ :=
    hargs (toStr "keystore2/src/permission.rs:394: Domain::BLOB: Failed to \
      lookup namespace.")
  obtain ⟨s1, f1⟩ := hfmt a1
  have hd : key.domain = (3#iscalar : Std.I32) := hdom
  rcases access_vector with _ | s <;> unfold permission.check_key_permission <;>
    simp [includes_false, hnc, hd, hlook, h1, f1, hctx.1, hc, hmanage, hcheck,
      core.hint.must_use, CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from]

/-- conditional: the same as `check_key_permission_blob_check_ok`, but the check of `perm` returns
an error `e`. The function returns the same error `e`. `perm` is not `ManageBlob`: for
`perm = ManageBlob` the hypotheses `hmanage` and `hcheck` would contradict each other (one call,
two outcomes). Hypotheses: the same. -/
theorem check_key_permission_blob_check_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AnyhowStringCtxSpec walks root keystore2_selinux.Context)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector) (hdom : key.domain = domainBlob)
    (ctx : keystore2_selinux.Context) (c : CStr)
    (hlook : permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx))
    (hc : contextCStr ctx = ok c)
    (hmanage : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      permission.KeyPerm.ManageBlob = ok (.Ok ()))
    (e : anyhow.Error)
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      perm = ok (.Err e)) :
    permission.check_key_permission caller_uid caller_ctx perm key access_vector =
      ok (.Err e) := by
  obtain ⟨a1, h1⟩ :=
    hargs (toStr "keystore2/src/permission.rs:394: Domain::BLOB: Failed to \
      lookup namespace.")
  obtain ⟨s1, f1⟩ := hfmt a1
  have hd : key.domain = (3#iscalar : Std.I32) := hdom
  rcases access_vector with _ | s <;> unfold permission.check_key_permission <;>
    simp [includes_false, hnc, hd, hlook, h1, f1, hctx.1, hc, hmanage, hcheck,
      core.hint.must_use, CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from]

/-- conditional: the function returns `Ok`. Then the access vector covers `perm`, or the target is
`ctx`, the view of `ctx` is `c`, the check of `perm` against `c` returned `Ok`, and one of three
paths was taken: `APP` with the uid equal to the namespace and `getcon` returning `ctx`, `SELINUX`
with the lookup returning `ctx`, or `BLOB` with the lookup returning `ctx` and the check of
`ManageBlob` against `c` returning `Ok`. The access vector may cover `perm` for every domain, so
the first case says nothing about the domain. Every other branch of the body ends in an error
under the assumptions: the `GRANT`, `KEY_ID` and unknown-domain branches and the foreign `APP`
branch build an error through `context`, and a failed `getcon`, lookup or `ManageBlob` check goes to
`from_residual`. Hypotheses: the `context` assumptions for a context value with a `String` message
(`AnyhowStringCtxSpec`), for a SELinux error with a `&str` and with a `String` message
(`SelinuxStrCtxSpec`, `SelinuxStringCtxSpec`) and for a keystore2 error with a `String` message
(`KsStringCtxSpec`), and the outcome of the call. -/
theorem check_key_permission_of_ok (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (hctx : AnyhowStringCtxSpec walks root keystore2_selinux.Context)
    (herr : ExternalsMore.AnyCtxPreservesErrSpec keystore2_selinux.Context)
    (hselStr : SelinuxStrCtxSpec root) (hselString : SelinuxStringCtxSpec root)
    (hks : KsStringCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hok : permission.check_key_permission caller_uid caller_ctx perm key access_vector =
      ok (.Ok ())) :
    Covers perm access_vector ∨
      ∃ ctx c, contextCStr ctx = ok c ∧
        keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c perm =
          ok (.Ok ()) ∧
        ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
            keystore2_selinux.getcon = ok (.Ok ctx)) ∨
          (key.domain = domainSelinux ∧
            permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx)) ∨
          (key.domain = domainBlob ∧
            permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx) ∧
            keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
              permission.KeyPerm.ManageBlob = ok (.Ok ()))) := by
  by_cases hcov : Covers perm access_vector
  · exact Or.inl hcov
  right
  rcases access_vector with _ | s
  · unfold permission.check_key_permission at hok
    simp only [bne_iff_ne, ne_eq, IScalar.neq_to_neq_val, core.hint.must_use, bind_ok, ite_not,
      Argument.new_debug, argumentsNew] at hok
    split at hok
    · rename_i _ hdm
      split at hok
      · rename_i hq
        obtain ⟨r, hr, hok⟩ := bind_ok_inv hok
        obtain ⟨_, _, hok⟩ := bind_ok_inv hok
        obtain ⟨s1, _, hok⟩ := bind_ok_inv hok
        obtain ⟨r1, hr1, hok⟩ := bind_ok_inv hok
        obtain ⟨cf, hcf, hok⟩ := bind_ok_inv hok
        rcases r with ctx | e
        · rw [hctx.1 (Or.inl rfl)] at hr1
          obtain rfl := ok_inj hr1
          simp only [CoreOpsTry.branch, ok.injEq] at hcf
          obtain rfl := hcf
          simp only at hok
          obtain ⟨c, hc, hok⟩ := bind_ok_inv hok
          exact ⟨ctx, c, hc, hok, Or.inl ⟨hdm, IScalar.val_eq_imp _ _ hq, hr⟩⟩
        · rcases r1 with ctx' | e'
          · exact absurd hr1 (herr e s1 ctx')
          · simp only [CoreOpsTry.branch, ok.injEq] at hcf
            obtain rfl := hcf
            simp [CoreOpsTry_traitFromResidualResult.from_residual,
              FromSame.from] at hok
      · obtain ⟨_, _, hok⟩ := bind_ok_inv hok
        exact absurd hok (ctx_err_not_ok hselStr _ _ _)
    · rename_i _ hdm
      obtain ⟨r, hr, hok⟩ := bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      obtain ⟨s1, _, hok⟩ := bind_ok_inv hok
      obtain ⟨r1, hr1, hok⟩ := bind_ok_inv hok
      obtain ⟨cf, hcf, hok⟩ := bind_ok_inv hok
      rcases r with ctx | e
      · rw [hctx.1 (Or.inl rfl)] at hr1
        obtain rfl := ok_inj hr1
        simp only [CoreOpsTry.branch, ok.injEq] at hcf
        obtain rfl := hcf
        simp only at hok
        obtain ⟨c, hc, hok⟩ := bind_ok_inv hok
        exact ⟨ctx, c, hc, hok, Or.inr (Or.inl ⟨hdm, hr⟩)⟩
      · rcases r1 with ctx' | e'
        · exact absurd hr1 (herr e s1 ctx')
        · simp only [CoreOpsTry.branch, ok.injEq] at hcf
          obtain rfl := hcf
          simp [CoreOpsTry_traitFromResidualResult.from_residual,
            FromSame.from] at hok
    · rename_i _ hdm
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      exact absurd hok (ctx_err_not_ok hks _ _ _)
    · rename_i _ hdm
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      exact absurd hok (ctx_err_not_ok hks _ _ _)
    · rename_i _ hdm
      obtain ⟨r, hr, hok⟩ := bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      obtain ⟨s1, _, hok⟩ := bind_ok_inv hok
      obtain ⟨r1, hr1, hok⟩ := bind_ok_inv hok
      obtain ⟨cf, hcf, hok⟩ := bind_ok_inv hok
      rcases r with ctx | e
      · rw [hctx.1 (Or.inl rfl)] at hr1
        obtain rfl := ok_inj hr1
        simp only [CoreOpsTry.branch, ok.injEq] at hcf
        obtain rfl := hcf
        simp only at hok
        obtain ⟨c, hc, hok⟩ := bind_ok_inv hok
        obtain ⟨r2, hr2, hok⟩ := bind_ok_inv hok
        obtain ⟨cf1, hcf1, hok⟩ := bind_ok_inv hok
        rcases r2 with u | e2
        · cases u
          simp only [CoreOpsTry.branch, ok.injEq] at hcf1
          obtain rfl := hcf1
          simp only at hok
          exact ⟨ctx, c, hc, hok, Or.inr (Or.inr ⟨hdm, hr, hr2⟩)⟩
        · simp only [CoreOpsTry.branch, ok.injEq] at hcf1
          obtain rfl := hcf1
          simp [CoreOpsTry_traitFromResidualResult.from_residual,
            FromSame.from] at hok
      · rcases r1 with ctx' | e'
        · exact absurd hr1 (herr e s1 ctx')
        · simp only [CoreOpsTry.branch, ok.injEq] at hcf
          obtain rfl := hcf
          simp [CoreOpsTry_traitFromResidualResult.from_residual,
            FromSame.from] at hok
    · obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      exact absurd hok (ctx_err_not_ok hks _ _ _)
  · unfold permission.check_key_permission at hok
    simp only [hcov, not_false_eq_true, includes_false, bne_iff_ne, ne_eq, IScalar.neq_to_neq_val,
      core.hint.must_use, bind_ok, ite_not, Argument.new_display, argumentsNew, Argument.new_debug,
      Bool.false_eq_true, ↓reduceIte] at hok
    split at hok
    · rename_i _ hdm
      split at hok
      · rename_i hq
        obtain ⟨r, hr, hok⟩ := bind_ok_inv hok
        obtain ⟨_, _, hok⟩ := bind_ok_inv hok
        obtain ⟨s1, _, hok⟩ := bind_ok_inv hok
        obtain ⟨r1, hr1, hok⟩ := bind_ok_inv hok
        obtain ⟨cf, hcf, hok⟩ := bind_ok_inv hok
        rcases r with ctx | e
        · rw [hctx.1 (Or.inl rfl)] at hr1
          obtain rfl := ok_inj hr1
          simp only [CoreOpsTry.branch, ok.injEq] at hcf
          obtain rfl := hcf
          simp only at hok
          obtain ⟨c, hc, hok⟩ := bind_ok_inv hok
          exact ⟨ctx, c, hc, hok, Or.inl ⟨hdm, IScalar.val_eq_imp _ _ hq, hr⟩⟩
        · rcases r1 with ctx' | e'
          · exact absurd hr1 (herr e s1 ctx')
          · simp only [CoreOpsTry.branch, ok.injEq] at hcf
            obtain rfl := hcf
            simp [CoreOpsTry_traitFromResidualResult.from_residual,
              FromSame.from] at hok
      · obtain ⟨_, _, hok⟩ := bind_ok_inv hok
        exact absurd hok (ctx_err_not_ok hselStr _ _ _)
    · rename_i _ hdm
      obtain ⟨r, hr, hok⟩ := bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      obtain ⟨s1, _, hok⟩ := bind_ok_inv hok
      obtain ⟨r1, hr1, hok⟩ := bind_ok_inv hok
      obtain ⟨cf, hcf, hok⟩ := bind_ok_inv hok
      rcases r with ctx | e
      · rw [hctx.1 (Or.inl rfl)] at hr1
        obtain rfl := ok_inj hr1
        simp only [CoreOpsTry.branch, ok.injEq] at hcf
        obtain rfl := hcf
        simp only at hok
        obtain ⟨c, hc, hok⟩ := bind_ok_inv hok
        exact ⟨ctx, c, hc, hok, Or.inr (Or.inl ⟨hdm, hr⟩)⟩
      · rcases r1 with ctx' | e'
        · exact absurd hr1 (herr e s1 ctx')
        · simp only [CoreOpsTry.branch, ok.injEq] at hcf
          obtain rfl := hcf
          simp [CoreOpsTry_traitFromResidualResult.from_residual,
            FromSame.from] at hok
    · rename_i _ hdm
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      exact absurd hok (ctx_err_not_ok hselString _ _ _)
    · rename_i _ hdm
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      exact absurd hok (ctx_err_not_ok hks _ _ _)
    · rename_i _ hdm
      obtain ⟨r, hr, hok⟩ := bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      obtain ⟨s1, _, hok⟩ := bind_ok_inv hok
      obtain ⟨r1, hr1, hok⟩ := bind_ok_inv hok
      obtain ⟨cf, hcf, hok⟩ := bind_ok_inv hok
      rcases r with ctx | e
      · rw [hctx.1 (Or.inl rfl)] at hr1
        obtain rfl := ok_inj hr1
        simp only [CoreOpsTry.branch, ok.injEq] at hcf
        obtain rfl := hcf
        simp only at hok
        obtain ⟨c, hc, hok⟩ := bind_ok_inv hok
        obtain ⟨r2, hr2, hok⟩ := bind_ok_inv hok
        obtain ⟨cf1, hcf1, hok⟩ := bind_ok_inv hok
        rcases r2 with u | e2
        · cases u
          simp only [CoreOpsTry.branch, ok.injEq] at hcf1
          obtain rfl := hcf1
          simp only at hok
          exact ⟨ctx, c, hc, hok, Or.inr (Or.inr ⟨hdm, hr, hr2⟩)⟩
        · simp only [CoreOpsTry.branch, ok.injEq] at hcf1
          obtain rfl := hcf1
          simp [CoreOpsTry_traitFromResidualResult.from_residual,
            FromSame.from] at hok
      · rcases r1 with ctx' | e'
        · exact absurd hr1 (herr e s1 ctx')
        · simp only [CoreOpsTry.branch, ok.injEq] at hcf
          obtain rfl := hcf
          simp [CoreOpsTry_traitFromResidualResult.from_residual,
            FromSame.from] at hok
    · obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := bind_ok_inv hok
      exact absurd hok (ctx_err_not_ok hks _ _ _)

end Keystore2Verify.Permission

namespace keystore2.permission
open Aeneas Aeneas.Std Result Keystore2Verify.Externals Keystore2Verify.Permission
open core.ffi.c_str
open permission.KeyPerm.Insts

private theorem sysError_eq_rc4 : sysError = error.Error.Rc 4#i32 := by
  open android_system_keystore2.aidl.android.system.keystore2.ResponseCode in
  unfold sysError ResponseCode.SYSTEM_ERROR
  rfl

private theorem key_perm_name_total (perm : permission.KeyPerm) :
    ∃ n, Keystore2_selinuxClassPermission.name perm = ok n := by
  cases perm <;> exact ⟨_, rfl⟩

/-- **Spec theorem for `keystore2::permission::check_key_permission`**

boundary(keystore2_selinux::getcon, permission::lookup_keystore2_key_context,
keystore2_selinux::Context::deref, keystore2_selinux::check_permission): when `access_vector` does
not cover `perm`, target resolution and permission checks come from those opaque SELinux calls
together with `CoreFmtArgumentsFromStrNonconstSpec`, `AllocFmtFormatSpec`, `AnyhowStringCtxSpec`,
`SelinuxStrCtxSpec`, `SelinuxStringCtxSpec`, and `KsStringCtxSpec`.
conditional: on returning runs of the SELinux calls along the taken path, `check_key_permission`
returns `Ok ()` iff either `access_vector` covers `perm`, or `check_permission` authorizes `perm`
against a resolved target context `ctx` (from `getcon` on `APP` with `caller_uid = key.nspace`,
from `lookup` on `SELINUX`, or from `lookup` plus a passing `ManageBlob` check on `BLOB`).
Otherwise `access_vector` does not cover `perm` and it returns `Err e` with the matching cause:
`PermissionDenied` on foreign `APP` ownership or `GRANT` with `some _`, `SYSTEM_ERROR` on `GRANT`
with `none` or on `KEY_ID`, `INVALID_ARGUMENT` on any unknown domain, the root cause of a failing
`getcon` or namespace lookup, or the exact error returned by a failing `ManageBlob` or `perm`
SELinux check.
Intent: permission.rs:340-408. -/
@[step]
theorem check_key_permission_spec
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (h_fmt : AllocFmtFormatSpec)
    (h_ctx : AnyhowStringCtxSpec walks root keystore2_selinux.Context)
    (h_selStr : SelinuxStrCtxSpec root)
    (h_selString : SelinuxStringCtxSpec root)
    (h_ks : KsStringCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (h_getcon : ¬ Covers perm access_vector → key.domain = domainApp → caller_uid = key.nspace →
      ∃ r, keystore2_selinux.getcon = ok r ∧ ∀ e, r = .Err e → walks e)
    (h_lookup : ¬ Covers perm access_vector →
      (key.domain = domainSelinux ∨ key.domain = domainBlob) →
      ∃ r, lookup_keystore2_key_context key.nspace = ok r ∧ ∀ e, r = .Err e → walks e)
    (h_deref : ¬ Covers perm access_vector → ∀ ctx,
      ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
          keystore2_selinux.getcon = ok (.Ok ctx)) ∨
        ((key.domain = domainSelinux ∨ key.domain = domainBlob) ∧
          lookup_keystore2_key_context key.nspace = ok (.Ok ctx))) →
      ∃ c, contextCStr ctx = ok c)
    (h_manage : ¬ Covers perm access_vector → key.domain = domainBlob → ∀ ctx c,
      lookup_keystore2_key_context key.nspace = ok (.Ok ctx) → contextCStr ctx = ok c →
      ∃ r, keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
        KeyPerm.ManageBlob = ok r)
    (h_check : ¬ Covers perm access_vector → ∀ ctx c, contextCStr ctx = ok c →
      ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
          keystore2_selinux.getcon = ok (.Ok ctx)) ∨
        (key.domain = domainSelinux ∧
          lookup_keystore2_key_context key.nspace = ok (.Ok ctx)) ∨
        (key.domain = domainBlob ∧
          lookup_keystore2_key_context key.nspace = ok (.Ok ctx) ∧
          keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
            KeyPerm.ManageBlob = ok (.Ok ()))) →
      ∃ r, keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c perm =
        ok r) :
    check_key_permission caller_uid caller_ctx perm key access_vector
      ⦃ (result : core.result.Result Unit anyhow.Error) =>
        match result with
        | .Ok () =>
          Covers perm access_vector ∨
          ∃ ctx c, contextCStr ctx = ok c ∧
            keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c perm =
              ok (.Ok ()) ∧
            ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
                keystore2_selinux.getcon = ok (.Ok ctx)) ∨
              (key.domain = domainSelinux ∧
                lookup_keystore2_key_context key.nspace = ok (.Ok ctx)) ∨
              (key.domain = domainBlob ∧
                lookup_keystore2_key_context key.nspace = ok (.Ok ctx) ∧
                keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
                  KeyPerm.ManageBlob = ok (.Ok ())))
        | .Err e =>
          ¬ Covers perm access_vector ∧
          ((key.domain = domainApp ∧ caller_uid ≠ key.nspace ∧ root e = deniedRoot) ∨
            (key.domain = domainApp ∧ caller_uid = key.nspace ∧
              ∃ e_get, keystore2_selinux.getcon = ok (.Err e_get) ∧ root e = root e_get) ∨
            ((key.domain = domainSelinux ∨ key.domain = domainBlob) ∧
              ∃ e_look, lookup_keystore2_key_context key.nspace = ok (.Err e_look) ∧
                root e = root e_look) ∨
            (key.domain = domainGrant ∧
              ((access_vector.isSome ∧ root e = deniedRoot) ∨
                (access_vector = none ∧ root e = .ks sysError))) ∨
            (key.domain = domainKeyId ∧ root e = .ks sysError) ∨
            (key.domain ≠ domainApp ∧ key.domain ≠ domainGrant ∧
              key.domain ≠ domainSelinux ∧ key.domain ≠ domainBlob ∧
              key.domain ≠ domainKeyId ∧ root e = .ks invalidArgumentError) ∨
            (key.domain = domainBlob ∧
              ∃ ctx c, lookup_keystore2_key_context key.nspace = ok (.Ok ctx) ∧
                contextCStr ctx = ok c ∧
                keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
                  KeyPerm.ManageBlob = ok (.Err e)) ∨
            ∃ ctx c, contextCStr ctx = ok c ∧
              keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
                perm = ok (.Err e) ∧
              ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
                  keystore2_selinux.getcon = ok (.Ok ctx)) ∨
                (key.domain = domainSelinux ∧
                  lookup_keystore2_key_context key.nspace = ok (.Ok ctx)) ∨
                (key.domain = domainBlob ∧
                  lookup_keystore2_key_context key.nspace = ok (.Ok ctx) ∧
                  keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
                    KeyPerm.ManageBlob = ok (.Ok ())))) ⦄ := by
  unfold check_key_permission
  rcases access_vector with _ | av
  · have hnc : ¬ Covers perm none := by
      rintro ⟨_, _, h, _, _⟩
      cases h
    dsimp only
    split
    · rename_i hdom
      have hdom' : key.domain = domainApp := hdom
      split
      · rename_i hne
        have hne' : caller_uid ≠ key.nspace := by
          intro heq
          simp only [heq, bne_self_eq_false, Bool.false_eq_true] at hne
        have hperm :
            keystore2_selinux.Error.perm = ok keystore2_selinux.Error.PermissionDenied := rfl
        step with Keystore2Verify.SpecStyle.of_eq_ok hperm as ⟨e0, he0⟩
        subst e0
        obtain ⟨e', he', hroot⟩ := h_selStr.2 keystore2_selinux.Error.PermissionDenied _
        step with Keystore2Verify.SpecStyle.of_eq_ok he' as ⟨res, hres⟩
        subst res
        exact ⟨hnc, Or.inl ⟨hdom', hne', hroot⟩⟩
      · rename_i hneq
        have heq : caller_uid = key.nspace := by
          simp only [bne_iff_ne, ne_eq, not_not] at hneq
          exact hneq
        obtain ⟨r, hr, hwr⟩ := h_getcon hnc hdom' heq
        step with Keystore2Verify.SpecStyle.of_eq_ok hr as ⟨r0, hr0⟩
        subst r0
        step*
        cases r with
        | Err e_get =>
          obtain ⟨e', he', hroot⟩ := h_ctx.2 e_get s1 (hwr e_get rfl)
          step with Keystore2Verify.SpecStyle.of_eq_ok he' as ⟨r1, hr1⟩
          subst r1
          step*
        | Ok ctx =>
          step with Keystore2Verify.SpecStyle.of_eq_ok (h_ctx.1 (Or.inl rfl) ctx s1) as ⟨r1, hr1⟩
          subst r1
          simp only [core.result.Result.Insts.CoreOpsTry.branch]
          obtain ⟨c, hc⟩ := h_deref hnc ctx (Or.inl ⟨hdom', heq, hr⟩)
          have hc' : keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref ctx = ok c := hc
          step with Keystore2Verify.SpecStyle.of_eq_ok hc' as ⟨c', hc_eq⟩
          subst c'
          obtain ⟨r_chk, hr_chk⟩ := h_check hnc ctx c hc (Or.inl ⟨hdom', heq, hr⟩)
          step with Keystore2Verify.SpecStyle.of_eq_ok hr_chk as ⟨res, hres⟩
          subst res
          cases r_chk with
          | Ok u =>
            cases u
            exact Or.inr ⟨ctx, c, hc, hr_chk, Or.inl ⟨hdom', heq, hr⟩⟩
          | Err e =>
            exact ⟨hnc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨ctx, c, hc, hr_chk, Or.inl ⟨hdom', heq, hr⟩⟩))))))⟩
    · rename_i hdom
      have hdom' : key.domain = domainSelinux := hdom
      obtain ⟨r, hr, hwr⟩ := h_lookup hnc (Or.inl hdom')
      step with Keystore2Verify.SpecStyle.of_eq_ok hr as ⟨r0, hr0⟩
      subst r0
      step*
      cases r with
      | Err e_look =>
        obtain ⟨e', he', hroot⟩ := h_ctx.2 e_look s1 (hwr e_look rfl)
        step with Keystore2Verify.SpecStyle.of_eq_ok he' as ⟨r1, hr1⟩
        subst r1
        step*
      | Ok ctx =>
        step with Keystore2Verify.SpecStyle.of_eq_ok (h_ctx.1 (Or.inl rfl) ctx s1) as ⟨r1, hr1⟩
        subst r1
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        obtain ⟨c, hc⟩ := h_deref hnc ctx (Or.inr ⟨Or.inl hdom', hr⟩)
        have hc' : keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref ctx = ok c := hc
        step with Keystore2Verify.SpecStyle.of_eq_ok hc' as ⟨c', hc_eq⟩
        subst c'
        obtain ⟨r_chk, hr_chk⟩ := h_check hnc ctx c hc (Or.inr (Or.inl ⟨hdom', hr⟩))
        step with Keystore2Verify.SpecStyle.of_eq_ok hr_chk as ⟨res, hres⟩
        subst res
        cases r_chk with
        | Ok u =>
          cases u
          exact Or.inr ⟨ctx, c, hc, hr_chk, Or.inr (Or.inl ⟨hdom', hr⟩)⟩
        | Err e =>
          exact ⟨hnc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨ctx, c, hc, hr_chk, Or.inr (Or.inl ⟨hdom', hr⟩)⟩))))))⟩
    · rename_i hdom
      have hdom' : key.domain = domainGrant := hdom
      step*
      obtain ⟨e', he', hroot⟩ := h_ks.2 sysError s1
      have he'' : core.result.Result.Insts.AnyhowContext.context (T := Unit)
          (anyhow.context.ext.StdError.Blanket error.Error.Insts.CoreErrorError)
          alloc.string.String.Insts.CoreFmtDisplay (.Err e) s1 = ok (.Err e') := by
        rw [e_post, ← sysError_eq_rc4]
        exact he'
      step with Keystore2Verify.SpecStyle.of_eq_ok he'' as ⟨res, hres⟩
      subst res
      exact ⟨hnc, Or.inr (Or.inr (Or.inr (Or.inl ⟨hdom', Or.inr hroot⟩)))⟩
    · rename_i hdom
      have hdom' : key.domain = domainKeyId := hdom
      step*
      obtain ⟨e', he', hroot⟩ := h_ks.2 sysError s1
      have he'' : core.result.Result.Insts.AnyhowContext.context (T := Unit)
          (anyhow.context.ext.StdError.Blanket error.Error.Insts.CoreErrorError)
          alloc.string.String.Insts.CoreFmtDisplay (.Err e) s1 = ok (.Err e') := by
        rw [e_post, ← sysError_eq_rc4]
        exact he'
      step with Keystore2Verify.SpecStyle.of_eq_ok he'' as ⟨res, hres⟩
      subst res
      exact ⟨hnc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdom', hroot⟩))))⟩
    · rename_i hdom
      have hdom' : key.domain = domainBlob := hdom
      obtain ⟨r, hr, hwr⟩ := h_lookup hnc (Or.inr hdom')
      step with Keystore2Verify.SpecStyle.of_eq_ok hr as ⟨r0, hr0⟩
      subst r0
      step*
      cases r with
      | Err e_look =>
        obtain ⟨e', he', hroot⟩ := h_ctx.2 e_look s1 (hwr e_look rfl)
        step with Keystore2Verify.SpecStyle.of_eq_ok he' as ⟨r1, hr1⟩
        subst r1
        step*
      | Ok ctx =>
        step with Keystore2Verify.SpecStyle.of_eq_ok (h_ctx.1 (Or.inl rfl) ctx s1) as ⟨r1, hr1⟩
        subst r1
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        obtain ⟨c, hc⟩ := h_deref hnc ctx (Or.inr ⟨Or.inr hdom', hr⟩)
        have hc' : keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref ctx = ok c := hc
        step with Keystore2Verify.SpecStyle.of_eq_ok hc' as ⟨c', hc_eq⟩
        subst c'
        obtain ⟨r_m, hr_m⟩ := h_manage hnc hdom' ctx c hr hc
        step with Keystore2Verify.SpecStyle.of_eq_ok hr_m as ⟨r2, hr2⟩
        subst r2
        cases r_m with
        | Err e_m =>
          step*
          · exact e_m
          · rfl
          · subst result
            exact ⟨hnc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hdom', ctx, c, hr, hc, hr_m⟩))))))⟩
        | Ok u =>
          cases u
          obtain ⟨r_chk, hr_chk⟩ := h_check hnc ctx c hc (Or.inr (Or.inr ⟨hdom', hr, hr_m⟩))
          step with Keystore2Verify.SpecStyle.of_eq_ok hr_chk as ⟨res, hres⟩
          subst res
          cases r_chk with
          | Ok u =>
            cases u
            exact Or.inr ⟨ctx, c, hc, hr_chk, Or.inr (Or.inr ⟨hdom', hr, hr_m⟩)⟩
          | Err e =>
            exact ⟨hnc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨ctx, c, hc, hr_chk, Or.inr (Or.inr ⟨hdom', hr, hr_m⟩)⟩))))))⟩
    · rename_i h0 h2 h1 h4 h3
      have h0' : key.domain ≠ domainApp := h0
      have h1' : key.domain ≠ domainGrant := h1
      have h2' : key.domain ≠ domainSelinux := h2
      have h3' : key.domain ≠ domainBlob := h3
      have h4' : key.domain ≠ domainKeyId := h4
      step*
      obtain ⟨e', he', hroot⟩ := h_ks.2 invalidArgumentError s1
      unfold invalidArgumentError at he'
      step with Keystore2Verify.SpecStyle.of_eq_ok he' as ⟨res, hres⟩
      subst res
      exact ⟨hnc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨h0', h1', h2', h3', h4', hroot⟩)))))⟩
  · obtain ⟨o, b, ho, hb, hiff⟩ := includes_key_perm av perm
    step with Keystore2Verify.SpecStyle.of_eq_ok hb as ⟨b', hb_eq⟩
    subst b'
    split
    · rename_i hbt
      step*
      exact Or.inl ⟨av, o, rfl, ho, hiff.mp hbt⟩
    · rename_i hbf
      have hnc : ¬ Covers perm (some av) := by
        rintro ⟨s, o', hs, ho', hinc⟩
        obtain rfl := Option.some.inj hs
        rw [ho] at ho'
        obtain rfl := Result.ok_injective ho'
        exact hbf (hiff.mpr hinc)
      split
      · rename_i hdom
        have hdom' : key.domain = domainApp := hdom
        split
        · rename_i hne
          have hne' : caller_uid ≠ key.nspace := by
            intro heq
            simp only [heq, bne_self_eq_false, Bool.false_eq_true] at hne
          have hperm :
              keystore2_selinux.Error.perm = ok keystore2_selinux.Error.PermissionDenied := rfl
          step with Keystore2Verify.SpecStyle.of_eq_ok hperm as ⟨e0, he0⟩
          subst e0
          obtain ⟨e', he', hroot⟩ := h_selStr.2 keystore2_selinux.Error.PermissionDenied _
          step with Keystore2Verify.SpecStyle.of_eq_ok he' as ⟨res, hres⟩
          subst res
          exact ⟨hnc, Or.inl ⟨hdom', hne', hroot⟩⟩
        · rename_i hneq
          have heq : caller_uid = key.nspace := by
            simp only [bne_iff_ne, ne_eq, not_not] at hneq
            exact hneq
          obtain ⟨r, hr, hwr⟩ := h_getcon hnc hdom' heq
          step with Keystore2Verify.SpecStyle.of_eq_ok hr as ⟨r0, hr0⟩
          subst r0
          step*
          cases r with
          | Err e_get =>
            obtain ⟨e', he', hroot⟩ := h_ctx.2 e_get s1 (hwr e_get rfl)
            step with Keystore2Verify.SpecStyle.of_eq_ok he' as ⟨r1, hr1⟩
            subst r1
            step*
          | Ok ctx =>
            step with Keystore2Verify.SpecStyle.of_eq_ok (h_ctx.1 (Or.inl rfl) ctx s1) as ⟨r1, hr1⟩
            subst r1
            simp only [core.result.Result.Insts.CoreOpsTry.branch]
            obtain ⟨c, hc⟩ := h_deref hnc ctx (Or.inl ⟨hdom', heq, hr⟩)
            have hc' : keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref ctx = ok c := hc
            step with Keystore2Verify.SpecStyle.of_eq_ok hc' as ⟨c', hc_eq⟩
            subst c'
            obtain ⟨r_chk, hr_chk⟩ := h_check hnc ctx c hc (Or.inl ⟨hdom', heq, hr⟩)
            step with Keystore2Verify.SpecStyle.of_eq_ok hr_chk as ⟨res, hres⟩
            subst res
            cases r_chk with
            | Ok u =>
              cases u
              exact Or.inr ⟨ctx, c, hc, hr_chk, Or.inl ⟨hdom', heq, hr⟩⟩
            | Err e =>
              exact ⟨hnc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨ctx, c, hc, hr_chk, Or.inl ⟨hdom', heq, hr⟩⟩))))))⟩
      · rename_i hdom
        have hdom' : key.domain = domainSelinux := hdom
        obtain ⟨r, hr, hwr⟩ := h_lookup hnc (Or.inl hdom')
        step with Keystore2Verify.SpecStyle.of_eq_ok hr as ⟨r0, hr0⟩
        subst r0
        step*
        cases r with
        | Err e_look =>
          obtain ⟨e', he', hroot⟩ := h_ctx.2 e_look s1 (hwr e_look rfl)
          step with Keystore2Verify.SpecStyle.of_eq_ok he' as ⟨r1, hr1⟩
          subst r1
          step*
        | Ok ctx =>
          step with Keystore2Verify.SpecStyle.of_eq_ok (h_ctx.1 (Or.inl rfl) ctx s1) as ⟨r1, hr1⟩
          subst r1
          simp only [core.result.Result.Insts.CoreOpsTry.branch]
          obtain ⟨c, hc⟩ := h_deref hnc ctx (Or.inr ⟨Or.inl hdom', hr⟩)
          have hc' : keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref ctx = ok c := hc
          step with Keystore2Verify.SpecStyle.of_eq_ok hc' as ⟨c', hc_eq⟩
          subst c'
          obtain ⟨r_chk, hr_chk⟩ := h_check hnc ctx c hc (Or.inr (Or.inl ⟨hdom', hr⟩))
          step with Keystore2Verify.SpecStyle.of_eq_ok hr_chk as ⟨res, hres⟩
          subst res
          cases r_chk with
          | Ok u =>
            cases u
            exact Or.inr ⟨ctx, c, hc, hr_chk, Or.inr (Or.inl ⟨hdom', hr⟩)⟩
          | Err e =>
            exact ⟨hnc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨ctx, c, hc, hr_chk, Or.inr (Or.inl ⟨hdom', hr⟩)⟩))))))⟩
      · rename_i hdom
        have hdom' : key.domain = domainGrant := hdom
        have hperm :
            keystore2_selinux.Error.perm = ok keystore2_selinux.Error.PermissionDenied := rfl
        step with Keystore2Verify.SpecStyle.of_eq_ok hperm as ⟨e0, he0⟩
        subst e0
        obtain ⟨n, hn⟩ := key_perm_name_total perm
        step with Keystore2Verify.SpecStyle.of_eq_ok hn as ⟨n', hn'⟩
        subst n'
        step*
        obtain ⟨e', he', hroot⟩ := h_selString.2 keystore2_selinux.Error.PermissionDenied s1
        step with Keystore2Verify.SpecStyle.of_eq_ok he' as ⟨res, hres⟩
        subst res
        exact ⟨hnc, Or.inr (Or.inr (Or.inr (Or.inl ⟨hdom', Or.inl ⟨rfl, hroot⟩⟩)))⟩
      · rename_i hdom
        have hdom' : key.domain = domainKeyId := hdom
        step*
        obtain ⟨e', he', hroot⟩ := h_ks.2 sysError s1
        have he'' : core.result.Result.Insts.AnyhowContext.context (T := Unit)
            (anyhow.context.ext.StdError.Blanket error.Error.Insts.CoreErrorError)
            alloc.string.String.Insts.CoreFmtDisplay (.Err e) s1 = ok (.Err e') := by
          rw [e_post, ← sysError_eq_rc4]
          exact he'
        step with Keystore2Verify.SpecStyle.of_eq_ok he'' as ⟨res, hres⟩
        subst res
        exact ⟨hnc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdom', hroot⟩))))⟩
      · rename_i hdom
        have hdom' : key.domain = domainBlob := hdom
        obtain ⟨r, hr, hwr⟩ := h_lookup hnc (Or.inr hdom')
        step with Keystore2Verify.SpecStyle.of_eq_ok hr as ⟨r0, hr0⟩
        subst r0
        step*
        cases r with
        | Err e_look =>
          obtain ⟨e', he', hroot⟩ := h_ctx.2 e_look s1 (hwr e_look rfl)
          step with Keystore2Verify.SpecStyle.of_eq_ok he' as ⟨r1, hr1⟩
          subst r1
          step*
        | Ok ctx =>
          step with Keystore2Verify.SpecStyle.of_eq_ok (h_ctx.1 (Or.inl rfl) ctx s1) as ⟨r1, hr1⟩
          subst r1
          simp only [core.result.Result.Insts.CoreOpsTry.branch]
          obtain ⟨c, hc⟩ := h_deref hnc ctx (Or.inr ⟨Or.inr hdom', hr⟩)
          have hc' : keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref ctx = ok c := hc
          step with Keystore2Verify.SpecStyle.of_eq_ok hc' as ⟨c', hc_eq⟩
          subst c'
          obtain ⟨r_m, hr_m⟩ := h_manage hnc hdom' ctx c hr hc
          step with Keystore2Verify.SpecStyle.of_eq_ok hr_m as ⟨r2, hr2⟩
          subst r2
          cases r_m with
          | Err e_m =>
            step*
            · exact e_m
            · rfl
            · subst result
              exact ⟨hnc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨hdom', ctx, c, hr, hc, hr_m⟩))))))⟩
          | Ok u =>
            cases u
            obtain ⟨r_chk, hr_chk⟩ := h_check hnc ctx c hc (Or.inr (Or.inr ⟨hdom', hr, hr_m⟩))
            step with Keystore2Verify.SpecStyle.of_eq_ok hr_chk as ⟨res, hres⟩
            subst res
            cases r_chk with
            | Ok u =>
              cases u
              exact Or.inr ⟨ctx, c, hc, hr_chk, Or.inr (Or.inr ⟨hdom', hr, hr_m⟩)⟩
            | Err e =>
              exact ⟨hnc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨ctx, c, hc, hr_chk, Or.inr (Or.inr ⟨hdom', hr, hr_m⟩)⟩))))))⟩
      · rename_i h0 h2 h1 h4 h3
        have h0' : key.domain ≠ domainApp := h0
        have h1' : key.domain ≠ domainGrant := h1
        have h2' : key.domain ≠ domainSelinux := h2
        have h3' : key.domain ≠ domainBlob := h3
        have h4' : key.domain ≠ domainKeyId := h4
        step*
        obtain ⟨e', he', hroot⟩ := h_ks.2 invalidArgumentError s1
        unfold invalidArgumentError at he'
        step with Keystore2Verify.SpecStyle.of_eq_ok he' as ⟨res, hres⟩
        subst res
        exact ⟨hnc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h0', h1', h2', h3', h4', hroot⟩)))))⟩

end keystore2.permission
