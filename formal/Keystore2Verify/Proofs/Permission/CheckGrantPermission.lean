/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Permission
import Keystore2Verify.Proofs.Lemmas.PermissionGrantTail
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.Error.Sys
import Keystore2Verify.Proofs.Permission.Includes
import Keystore2Verify.Proofs.Permission.IntoIter
import Keystore2Verify.Proofs.Permission.KeyPermSet

/-! `check_grant_permission` works in this order, and a failing step returns at once:

1. By the domain of the key, it computes the target context. `APP`: the caller uid must equal the
   namespace, and the target is the context of `getcon`. `SELINUX`: the target is the lookup of
   the namespace. Any other domain is an error.
2. The caller must hold the permission `Grant` for the target.
3. The set `access_vec` must not contain `Grant` (bit 3).
4. The caller must hold every permission of `access_vec`, checked from the lowest bit up. A bit that
   is no `KeyPerm` is checked as `KeyPerm::None`.

In the theorems, `contextCStr ctx = ok c` says that the context `ctx` has the view `c` as a
`CStr`. `htarget` says that step 1 succeeded: for `APP` the uid equals the namespace and `getcon`
returned `ctx`, for `SELINUX` the lookup returned `ctx`.
A hypothesis about a call of `check_permission` for the permission `p` is a hypothesis about that
call only. The translation models a repeated call with the same arguments as one pure function, so
two calls with the same arguments have the same outcome in every statement. The loop checks bits
that are no `KeyPerm` as `KeyPerm::None`, so two such bits make two identical calls. The success
statements cover these access vectors too: they cover the runs in which the repeated check gives the
same answer each time. A run in which the policy answer changes between the two calls is outside
the model.

In the generated loop, the message of `check_permission failed` is built (`alloc.fmt.format`)
before `context` is applied, in every iteration, also when the check returns `Ok`. So the
statements that run the loop at least once take the `format` assumption (`AllocFmtFormatSpec`).
Where a statement says that an outcome is `fail x`, the generated function returns `fail x` at
once. -/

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
open permission.KeyPerm.Insts
open CoreConvertFromI32 renaming «from» → keyPermFromI32

/-- conditional: the domain is `APP` and the caller uid differs from the namespace. The result is
an error whose root cause is `selinux::Error::PermissionDenied`. Hypothesis: the `context`
assumption for a SELinux error with a `&str` message (`SelinuxStrCtxSpec`). -/
theorem check_grant_permission_foreign_app (root : anyhow.Error → ErrRoot)
    (hctx : SelinuxStrCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc)
    (hdom : key.domain = domainApp) (hne : caller_uid ≠ key.nspace) :
    ∃ e, permission.check_grant_permission caller_uid caller_ctx access_vec key = ok (.Err e) ∧
      root e = deniedRoot := by
  have hd' : key.domain = 0#iscalar := hdom
  choose f hf1 hf2 using hctx.2
  unfold permission.check_grant_permission
  simp [hd', hne, keystore2_selinux.Error.perm, hf1, hf2, deniedRoot]

/-- conditional: the domain is `APP`, the caller uid equals the namespace, and `getcon` returns an
error `e`. The result is an error with the same root cause as `e`. Hypotheses: the `context`
assumption for an `anyhow::Error` result with a `&str` message and a context value
(`AnyhowStrCtxSpec`), and the outcome of `getcon`. -/
theorem check_grant_permission_app_getcon_err (root : anyhow.Error → ErrRoot)
    (hctx : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc)
    (hdom : key.domain = domainApp) (heq : caller_uid = key.nspace)
    (e : anyhow.Error) (hget : keystore2_selinux.getcon = ok (.Err e)) :
    ∃ e', permission.check_grant_permission caller_uid caller_ctx access_vec key =
        ok (.Err e') ∧ root e' = root e := by
  have hd' : key.domain = 0#iscalar := hdom
  choose f hf1 hf2 using hctx.2
  unfold permission.check_grant_permission
  simp [hd', heq, hget, hf1, tryBranch, fromResidual, hf2]

/-- conditional: the domain is `SELINUX` and the lookup of the namespace returns an error `e`. The
result is an error with the same root cause as `e`. The uid is not compared. Hypotheses: the same
`context` assumption as `check_grant_permission_app_getcon_err`, and the outcome of the lookup. -/
theorem check_grant_permission_selinux_lookup_err (root : anyhow.Error → ErrRoot)
    (hctx : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc)
    (hdom : key.domain = domainSelinux)
    (e : anyhow.Error) (hlook : permission.lookup_keystore2_key_context key.nspace = ok (.Err e)) :
    ∃ e', permission.check_grant_permission caller_uid caller_ctx access_vec key =
        ok (.Err e') ∧ root e' = root e := by
  have hd' : key.domain = 2#iscalar := hdom
  choose f hf1 hf2 using hctx.2
  unfold permission.check_grant_permission
  simp [hd', hlook, hf1, tryBranch, fromResidual, hf2]

/-- conditional: the domain is `SELINUX` and the lookup of the namespace fails with `x`.
The result is `fail x`; this equation does not identify the cause of the opaque failure.
Hypothesis: the outcome of the lookup. No shared assumption is needed. -/
theorem check_grant_permission_selinux_lookup_fail
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc)
    (hdom : key.domain = domainSelinux)
    (x : Error) (hlook : permission.lookup_keystore2_key_context key.nspace = fail x) :
    permission.check_grant_permission caller_uid caller_ctx access_vec key = fail x := by
  have hd' : key.domain = 2#iscalar := hdom
  unfold permission.check_grant_permission
  simp [hd', hlook]

/-- conditional: the domain is neither `APP` nor `SELINUX` (`GRANT`, `BLOB`, `KEY_ID` and every
other number). The result is an error whose root cause is the keystore2 error with the response
code `SYSTEM_ERROR`. In the Rust source this path returns before the uid is compared and before
`check_permission` is called. Hypotheses: the `format`
assumption (`AllocFmtFormatSpec`), and the `context` assumption for a keystore2 error with a
`String` message (`KsStringCtxSpec`). -/
theorem check_grant_permission_other_domain (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hctx : KsStringCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc)
    (happ : key.domain ≠ domainApp) (hsel : key.domain ≠ domainSelinux) :
    ∃ e, permission.check_grant_permission caller_uid caller_ctx access_vec key = ok (.Err e) ∧
      root e = .ks sysError := by
  have h0 : ¬ key.domain = 0#iscalar := happ
  have h2 : ¬ key.domain = 2#iscalar := hsel
  choose f hf1 hf2 using hctx.2
  obtain ⟨s, hs⟩ := hfmt (Unit.unit : core.fmt.Arguments)
  refine ⟨f sysError s, ?_, (hf2 _ _).trans rfl⟩
  unfold permission.check_grant_permission
  generalize key.domain = d at *
  dsimp only
  split
  · exact absurd rfl h0
  · exact absurd rfl h2
  · simp only [error.Error.sys, argNewDebug, argumentsNew, core.hint.must_use, bind_ok, sysError]
    erw [Std.bind_ok, Std.bind_ok, hs]
    simp [hf1]

/-- conditional: the target is `c` and the check of `Grant` returns an error `e`. The result is an
error with the same root cause as `e`, whatever `access_vec` is. Hypotheses: the `context`
assumptions for a context value and for `()` with a `&str` message (`AnyhowStrCtxSpec`), and the
outcomes that `htarget` names and the outcome of `check_permission` for `Grant`. -/
theorem check_grant_permission_grant_check_err (root : anyhow.Error → ErrRoot)
    (hctxC : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (hctxU : AnyhowStrCtxSpec root Unit)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc) (c : CStr)
    (ctx : keystore2_selinux.Context) (hc : contextCStr ctx = ok c)
    (htarget : (key.domain = domainApp ∧ caller_uid = key.nspace ∧
        keystore2_selinux.getcon = ok (.Ok ctx)) ∨
      (key.domain = domainSelinux ∧
        permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx))) (e : anyhow.Error)
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      permission.KeyPerm.Grant = ok (.Err e)) :
    ∃ e', permission.check_grant_permission caller_uid caller_ctx access_vec key =
        ok (.Err e') ∧ root e' = root e := by
  rw [grant_eq_tail root hctxC caller_uid caller_ctx access_vec key ctx htarget]
  exact grant_tail_check_err root hctxU caller_ctx access_vec ctx c hc e hcheck

/-- conditional: the target is `c`, the check of `Grant` returns `Ok`, and `access_vec` has bit 3
set (the value of `Grant`). The result is an error whose root cause is
`selinux::Error::PermissionDenied`. In the Rust source this path returns before the loop over the
permissions. Hypotheses: the `context`
of `check_grant_permission_grant_check_err`, the `context` assumption for a SELinux error
(`SelinuxStrCtxSpec`), and the outcomes `htarget` names and of `check_permission` for
`Grant`. -/
theorem check_grant_permission_grant_in_set (root : anyhow.Error → ErrRoot)
    (hctxC : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (hctxU : AnyhowStrCtxSpec root Unit) (hsel : SelinuxStrCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc) (c : CStr)
    (ctx : keystore2_selinux.Context) (hc : contextCStr ctx = ok c)
    (htarget : (key.domain = domainApp ∧ caller_uid = key.nspace ∧
        keystore2_selinux.getcon = ok (.Ok ctx)) ∨
      (key.domain = domainSelinux ∧
        permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx)))
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      permission.KeyPerm.Grant = ok (.Ok ()))
    (hbit : HasBit access_vec 3) :
    ∃ e, permission.check_grant_permission caller_uid caller_ctx access_vec key = ok (.Err e) ∧
      root e = deniedRoot := by
  rw [grant_eq_tail root hctxC caller_uid caller_ctx access_vec key ctx htarget]
  exact grant_tail_in_set root hctxU hsel caller_ctx access_vec ctx c hc hcheck hbit

/-- conditional: the target is `c`, the check of `Grant` returns `Ok`, `access_vec` has no bit set
(the empty set), and bit 3 is therefore not set. The result is `Ok`. The loop over the permissions
has no iteration, so the statement has no `format` hypothesis. Hypotheses: the `context` assumptions
of `check_grant_permission_grant_check_err`, and the outcomes `htarget` names and of the view of
`ctx` and of `check_permission` for `Grant`. -/
theorem check_grant_permission_ok_empty (root : anyhow.Error → ErrRoot)
    (hctxC : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (hctxU : AnyhowStrCtxSpec root Unit)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc) (c : CStr)
    (ctx : keystore2_selinux.Context) (hc : contextCStr ctx = ok c)
    (htarget : (key.domain = domainApp ∧ caller_uid = key.nspace ∧
        keystore2_selinux.getcon = ok (.Ok ctx)) ∨
      (key.domain = domainSelinux ∧
        permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx)))
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      permission.KeyPerm.Grant = ok (.Ok ()))
    (hempty : ∀ i, i < 32 → ¬ HasBit access_vec i) :
    permission.check_grant_permission caller_uid caller_ctx access_vec key = ok (.Ok ()) := by
  rw [grant_eq_tail root hctxC caller_uid caller_ctx access_vec key ctx htarget]
  have hbit : ¬ HasBit access_vec 3 := hempty 3 (by omega)
  rw [grant_tail_loop root hctxU caller_ctx access_vec ctx c hc hcheck hbit]
  exact grant_loop_done caller_ctx ctx _ _
    (grant_body_none caller_ctx ctx _ (by simp) (fun j _ hj32 hb => hempty j hj32 hb))

/-- conditional: the target is `c`, the check of `Grant` returns `Ok`, bit 3 of `access_vec` is not
set, and for every set bit `i` the check of the permission `KeyPerm::from(1 << i)` returns `Ok`.
The result is `Ok`. The set may be empty: the result is the same, and
`check_grant_permission_ok_empty` gives that case without the `format` assumption. Two set bits that
are no `KeyPerm` give two checks of `KeyPerm::None`: the statement covers the runs in which both
give the same answer (`Ok`). A run in which the policy answer changes between the two calls is
outside the model. Hypotheses: the `context` calls with a `&str` message at a context value and at
`()` keep an `Ok` (`AnyStrCtxPreservesOkSpec`), the `format` assumption (`AllocFmtFormatSpec`, the
loop builds a message in every iteration), the `context` call for `()` with a `String` message keeps
an `Ok` (`AnyStringCtxPreservesOkSpec`), and the outcomes `htarget` names and of the view of `ctx`
and of the calls of `check_permission`. No error reaches a `context` call on this path. -/
theorem check_grant_permission_ok
    (hfmt : AllocFmtFormatSpec)
    (hctxC : ExternalsMore.AnyStrCtxPreservesOkSpec keystore2_selinux.Context)
    (hctxU : ExternalsMore.AnyStrCtxPreservesOkSpec Unit)
    (hctxS : ExternalsMore.AnyStringCtxPreservesOkSpec Unit)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc) (c : CStr)
    (ctx : keystore2_selinux.Context) (hc : contextCStr ctx = ok c)
    (htarget : (key.domain = domainApp ∧ caller_uid = key.nspace ∧
        keystore2_selinux.getcon = ok (.Ok ctx)) ∨
      (key.domain = domainSelinux ∧
        permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx)))
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      permission.KeyPerm.Grant = ok (.Ok ()))
    (hbit : ¬ HasBit access_vec 3)
    (hloop : ∀ i, i < 32 → HasBit access_vec i → ∃ kp, keyPermFromI32 (bitVal i) = ok kp ∧
      keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c kp =
        ok (.Ok ())) :
    permission.check_grant_permission caller_uid caller_ctx access_vec key = ok (.Ok ()) := by
  rw [grant_eq_tail_ok hctxC caller_uid caller_ctx access_vec key ctx htarget]
  rw [grant_tail_loop_ok hctxU caller_ctx access_vec ctx c hc hcheck hbit]
  exact grant_loop_ok hfmt (fun _ => False) (fun _ => .other) (string_ok_walked _ hctxS) caller_ctx
    ctx c hc _ { vec := access_vec, pos := 0#u8 } rfl (by simp) (fun j _ hj32 hb => hloop j hj32 hb)

/-- conditional: the target is `c`, the check of `Grant` returns `Ok`, bit 3 of `access_vec` is not
set, `i` is a set bit, the checks of the permissions of the set bits below `i` return `Ok`, and the
check of the permission of bit `i` returns an error `e`. No earlier check is for the same
permission: otherwise the failing call would repeat an earlier call with the same
arguments, and the model gives both calls the same outcome, so `hlow` and `hbad` would contradict
each other. For a bit that is no `KeyPerm`, this says `i` is the
lowest such set bit. The result is an error with the same root
cause as `e`. In the Rust source this path returns at the first failing check, so the bits above
`i` do not matter to the result. Hypotheses: the `&str` `context` calls keep an `Ok`
(`AnyStrCtxPreservesOkSpec`, as in `check_grant_permission_ok`), the `context` assumption for `()`
with a `String` message on an error whose cause chain can be walked (`AnyhowStringCtxSpec`, used
for the error `e` with `walks e`), the `format` assumption (`AllocFmtFormatSpec`, the failing
iteration builds its message before `context`), and the outcomes that `htarget` names and of the
calls of `check_permission`. -/
theorem check_grant_permission_loop_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec)
    (hctxC : ExternalsMore.AnyStrCtxPreservesOkSpec keystore2_selinux.Context)
    (hctxU : ExternalsMore.AnyStrCtxPreservesOkSpec Unit)
    (hctxS : AnyhowStringCtxSpec walks root Unit)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc) (c : CStr)
    (ctx : keystore2_selinux.Context) (hc : contextCStr ctx = ok c)
    (htarget : (key.domain = domainApp ∧ caller_uid = key.nspace ∧
        keystore2_selinux.getcon = ok (.Ok ctx)) ∨
      (key.domain = domainSelinux ∧
        permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx)))
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      permission.KeyPerm.Grant = ok (.Ok ()))
    (hbit : ¬ HasBit access_vec 3)
    (i : Nat) (hi : i < 32) (hset : HasBit access_vec i)
    (hlow : ∀ j, j < i → HasBit access_vec j → ∃ kp, keyPermFromI32 (bitVal j) = ok kp ∧
      keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c kp =
        ok (.Ok ()))
    (kp : permission.KeyPerm) (hkp : keyPermFromI32 (bitVal i) = ok kp)
    (e : anyhow.Error) (hwe : walks e)
    (hbad : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c kp =
      ok (.Err e)) :
    ∃ e', permission.check_grant_permission caller_uid caller_ctx access_vec key =
        ok (.Err e') ∧ root e' = root e := by
  rw [grant_eq_tail_ok hctxC caller_uid caller_ctx access_vec key ctx htarget]
  rw [grant_tail_loop_ok hctxU caller_ctx access_vec ctx c hc hcheck hbit]
  exact grant_loop_first hfmt walks root hctxS caller_ctx ctx c hc
    (fun r => ∃ e', r = ok (.Err e') ∧ root e' = root e) access_vec i hi hset hlow
    (fun it _ hnb => by
      obtain ⟨e', hb, hr⟩ := grant_body_some_err (hfmt _) caller_ctx ctx c hc it i hnb kp hkp e hwe
        hbad root hctxS
      exact ⟨e', grant_loop_done caller_ctx ctx it _ hb, hr⟩)
    _ { vec := access_vec, pos := 0#u8 } rfl (by simp) rfl

/-- conditional: the function returns `Ok`. Then the access vector does not have bit 3 set (the
value of `Grant`), the key domain is `APP` with the caller uid equal to the namespace and `getcon`
returning the target `ctx`, or `SELINUX` with the lookup returning `ctx`, the view of `ctx` is
`c`, the check of `Grant` against `c` returned `Ok`, and for every set bit `i` the check of
`KeyPerm::from(1 << i)` against `c` returned `Ok`. Every other branch of the body ends in an error
under the assumptions: the foreign `APP` branch, the branch of an access vector with `Grant`, and
the other domains build an error through `context`, and a failed `getcon`, lookup, `Grant` check or
loop check goes to `from_residual`. Hypotheses: the `context` calls on an `anyhow::Error` result
keep an `Ok` (`AnyStrCtxPreservesOkSpec` for a context value and for `()` with a `&str` message,
`AnyStringCtxPreservesOkSpec` for `()` with a `String` message) and never turn an `Err` into an `Ok`
(`AnyStrCtxPreservesErrSpec`, `AnyCtxPreservesErrSpec`), the `context` assumptions for a SELinux
error with a `&str` message (`SelinuxStrCtxSpec`) and for a keystore2 error with a `String`
message (`KsStringCtxSpec`), and the outcome of the call. -/
theorem check_grant_permission_of_ok (root : anyhow.Error → ErrRoot)
    (hctxC : ExternalsMore.AnyStrCtxPreservesOkSpec keystore2_selinux.Context)
    (herrC : ExternalsMore.AnyStrCtxPreservesErrSpec keystore2_selinux.Context)
    (hctxU : ExternalsMore.AnyStrCtxPreservesOkSpec Unit)
    (herrU : ExternalsMore.AnyStrCtxPreservesErrSpec Unit)
    (hctxS : ExternalsMore.AnyStringCtxPreservesOkSpec Unit)
    (herr : ExternalsMore.AnyCtxPreservesErrSpec Unit)
    (hsel : SelinuxStrCtxSpec root) (hks : KsStringCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc)
    (hok : permission.check_grant_permission caller_uid caller_ctx access_vec key =
      ok (.Ok ())) :
    ¬ HasBit access_vec 3 ∧
      ∃ ctx c, contextCStr ctx = ok c ∧
        ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
            keystore2_selinux.getcon = ok (.Ok ctx)) ∨
          (key.domain = domainSelinux ∧
            permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx))) ∧
        keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
          permission.KeyPerm.Grant = ok (.Ok ()) ∧
        ∀ i, i < 32 → HasBit access_vec i → ∃ kp, keyPermFromI32 (bitVal i) = ok kp ∧
          keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c kp =
            ok (.Ok ()) := by
  obtain ⟨ctx, htarget⟩ := grant_front_inv root herrC hsel hks caller_uid caller_ctx access_vec
    key hok
  rw [grant_eq_tail_ok hctxC caller_uid caller_ctx access_vec key ctx htarget] at hok
  obtain ⟨hbit, c, hc, hcheck, hall⟩ :=
    grant_tail_inv root hctxU herrU hctxS herr hsel caller_ctx access_vec ctx hok
  exact ⟨hbit, ctx, c, hc, htarget, hcheck, hall⟩

end Keystore2Verify.Permission

namespace keystore2.permission
open Aeneas Aeneas.Std Result Keystore2Verify.Externals Keystore2Verify.Permission
open core.ffi.c_str
open permission.KeyPerm.Insts
open CoreConvertFromI32 renaming «from» → keyPermFromI32

private theorem key_perm_from_i32_total (x : Std.I32) : ∃ kp, keyPermFromI32 x = ok kp := by
  unfold keyPermFromI32
  split <;> exact ⟨_, rfl⟩

private theorem check_grant_permission_loop0_spec
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_fmt : AllocFmtFormatSpec) (h_ctxS : AnyhowStringCtxSpec walks root Unit)
    (caller_ctx : CStr) (access_vec : permission.KeyPermSet)
    (ctx : keystore2_selinux.Context) (c : CStr) (hc : contextCStr ctx = ok c)
    (h_loop_chk : ∀ i, i < 32 → HasBit access_vec i → ∀ kp, keyPermFromI32 (bitVal i) = ok kp →
      ∃ r, keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c kp =
        ok r ∧ ∀ e, r = .Err e → walks e) :
    check_grant_permission_loop0 { vec := access_vec, pos := 0#u8 } caller_ctx ctx
      ⦃ (result : core.result.Result Unit anyhow.Error) =>
        match result with
        | .Ok () =>
          ∀ i, i < 32 → HasBit access_vec i →
            ∃ kp, keyPermFromI32 (bitVal i) = ok kp ∧
              keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c kp =
                ok (.Ok ())
        | .Err e =>
          ∃ i kp e_p, i < 32 ∧ HasBit access_vec i ∧ keyPermFromI32 (bitVal i) = ok kp ∧
            (∀ j, j < i → HasBit access_vec j →
              ∃ kp_j, keyPermFromI32 (bitVal j) = ok kp_j ∧
                keystore2_selinux.check_permission Keystore2_selinuxClassPermission
                  caller_ctx c kp_j = ok (.Ok ())) ∧
            keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c kp =
              ok (.Err e_p) ∧
            root e = root e_p ⦄ := by
  classical
  by_cases hall : ∀ i, i < 32 → HasBit access_vec i →
      ∃ kp, keyPermFromI32 (bitVal i) = ok kp ∧
        keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c kp =
          ok (.Ok ())
  · have hok := grant_loop_ok h_fmt walks root h_ctxS caller_ctx ctx c hc
      32 { vec := access_vec, pos := 0#u8 } rfl (by scalar_tac)
      (fun j _ hj32 hbj => hall j hj32 hbj)
    exact Keystore2Verify.SpecStyle.spec_of_ok hok hall
  · have hex : ∃ i, i < 32 ∧ HasBit access_vec i ∧
        ¬ ∃ kp, keyPermFromI32 (bitVal i) = ok kp ∧
          keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c kp =
            ok (.Ok ()) := by
      by_contra hno
      apply hall
      intro i hi hbi
      by_contra hfail
      exact hno ⟨i, hi, hbi, hfail⟩
    let i := Nat.find hex
    have hspec := Nat.find_spec hex
    have hi : i < 32 := hspec.1
    have hbi : HasBit access_vec i := hspec.2.1
    have hlow : ∀ j, j < i → HasBit access_vec j →
        ∃ kp, keyPermFromI32 (bitVal j) = ok kp ∧
          keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c kp =
            ok (.Ok ()) := by
      intro j hj hbj
      by_contra hfail
      exact Nat.find_min hex hj ⟨by omega, hbj, hfail⟩
    obtain ⟨kp, hkp⟩ := key_perm_from_i32_total (bitVal i)
    obtain ⟨r, hr, hwr⟩ := h_loop_chk i hi hbi kp hkp
    cases r with
    | Ok u =>
      cases u
      exact absurd ⟨kp, hkp, hr⟩ hspec.2.2
    | Err e_p =>
      have hwe : walks e_p := hwr e_p rfl
      have herr : ∃ e', check_grant_permission_loop0 { vec := access_vec, pos := 0#u8 }
          caller_ctx ctx = ok (.Err e') ∧ root e' = root e_p :=
        grant_loop_first h_fmt walks root h_ctxS caller_ctx ctx c hc
          (fun res => ∃ e', res = ok (.Err e') ∧ root e' = root e_p) access_vec i hi hbi hlow
          (fun it _ hnb => by
            obtain ⟨e', hb, hrt⟩ := grant_body_some_err (h_fmt _) caller_ctx ctx c hc it i hnb
              kp hkp e_p hwe hr root h_ctxS
            exact ⟨e', grant_loop_done caller_ctx ctx it _ hb, hrt⟩)
          i { vec := access_vec, pos := 0#u8 } rfl (by scalar_tac) rfl
      obtain ⟨e', he', hroot⟩ := herr
      exact Keystore2Verify.SpecStyle.spec_of_ok he' ⟨i, kp, e_p, hi, hbi, hkp, hlow, hr, hroot⟩

/-- **Spec theorem for `keystore2::permission::check_grant_permission`**

boundary(keystore2_selinux::getcon, permission::lookup_keystore2_key_context,
keystore2_selinux::Context::deref, keystore2_selinux::check_permission): target resolution and
permission decisions come from those opaque SELinux calls together with `AllocFmtFormatSpec`,
`AnyhowStrCtxSpec`, `AnyhowStringCtxSpec`, `SelinuxStrCtxSpec`, and `KsStringCtxSpec`.
conditional: on returning runs of the SELinux calls along the taken path, `check_grant_permission`
returns `Ok ()` iff bit 3 (`Grant`) is clear in `access_vec`, the key domain is `APP` (with
`caller_uid = key.nspace` and `getcon` returning `ctx`) or `SELINUX` (with `lookup` returning
`ctx`), `Grant` is authorized against `ctx`, and every set bit `i < 32` of `access_vec` is
authorized as `KeyPerm::from(1 << i)`. Otherwise it returns `Err e` with the matching root cause:
`PermissionDenied` on foreign `APP` ownership or when `access_vec` includes `Grant`, `SYSTEM_ERROR`
on any domain other than `APP` or `SELINUX`, or the root cause of the first failing `getcon`,
namespace lookup, `Grant` check, or ascending-bit permission check.
Intent: permission.rs:285-319. -/
@[step]
theorem check_grant_permission_spec
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_fmt : AllocFmtFormatSpec)
    (h_ctxC : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (h_ctxU : AnyhowStrCtxSpec root Unit)
    (h_ctxS : AnyhowStringCtxSpec walks root Unit)
    (h_sel : SelinuxStrCtxSpec root)
    (h_ks : KsStringCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc)
    (h_getcon : key.domain = domainApp → caller_uid = key.nspace →
      keystore2_selinux.getcon ⦃ fun _ => True ⦄)
    (h_lookup : key.domain = domainSelinux →
      lookup_keystore2_key_context key.nspace ⦃ fun _ => True ⦄)
    (h_deref : ∀ ctx,
      ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
          keystore2_selinux.getcon = ok (.Ok ctx)) ∨
        (key.domain = domainSelinux ∧
          lookup_keystore2_key_context key.nspace = ok (.Ok ctx))) →
      ∃ c, contextCStr ctx = ok c)
    (h_grant_chk : ∀ ctx c,
      ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
          keystore2_selinux.getcon = ok (.Ok ctx)) ∨
        (key.domain = domainSelinux ∧
          lookup_keystore2_key_context key.nspace = ok (.Ok ctx))) →
      contextCStr ctx = ok c →
      ∃ r, keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
        KeyPerm.Grant = ok r)
    (h_loop_chk : ∀ ctx c,
      ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
          keystore2_selinux.getcon = ok (.Ok ctx)) ∨
        (key.domain = domainSelinux ∧
          lookup_keystore2_key_context key.nspace = ok (.Ok ctx))) →
      contextCStr ctx = ok c →
      keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
        KeyPerm.Grant = ok (.Ok ()) →
      ¬ HasBit access_vec 3 →
      ∀ i, i < 32 → HasBit access_vec i → ∀ kp, keyPermFromI32 (bitVal i) = ok kp →
        ∃ r, keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c kp =
          ok r ∧ ∀ e, r = .Err e → walks e) :
    check_grant_permission caller_uid caller_ctx access_vec key
      ⦃ (result : core.result.Result Unit anyhow.Error) =>
        match result with
        | .Ok () =>
          ¬ HasBit access_vec 3 ∧
          ∃ ctx c, contextCStr ctx = ok c ∧
            ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
                keystore2_selinux.getcon = ok (.Ok ctx)) ∨
              (key.domain = domainSelinux ∧
                lookup_keystore2_key_context key.nspace = ok (.Ok ctx))) ∧
            keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
              KeyPerm.Grant = ok (.Ok ()) ∧
            ∀ i, i < 32 → HasBit access_vec i →
              ∃ kp, keyPermFromI32 (bitVal i) = ok kp ∧
                keystore2_selinux.check_permission Keystore2_selinuxClassPermission
                  caller_ctx c kp = ok (.Ok ())
        | .Err e =>
          (key.domain = domainApp ∧ caller_uid ≠ key.nspace ∧ root e = deniedRoot) ∨
          (key.domain = domainApp ∧ caller_uid = key.nspace ∧
            ∃ e_get, keystore2_selinux.getcon = ok (.Err e_get) ∧ root e = root e_get) ∨
          (key.domain = domainSelinux ∧
            ∃ e_look, lookup_keystore2_key_context key.nspace = ok (.Err e_look) ∧
              root e = root e_look) ∨
          (key.domain ≠ domainApp ∧ key.domain ≠ domainSelinux ∧ root e = .ks sysError) ∨
          ∃ ctx c, contextCStr ctx = ok c ∧
            ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
                keystore2_selinux.getcon = ok (.Ok ctx)) ∨
              (key.domain = domainSelinux ∧
                lookup_keystore2_key_context key.nspace = ok (.Ok ctx))) ∧
            ((∃ e_g, keystore2_selinux.check_permission Keystore2_selinuxClassPermission
                caller_ctx c KeyPerm.Grant = ok (.Err e_g) ∧ root e = root e_g) ∨
              (keystore2_selinux.check_permission Keystore2_selinuxClassPermission
                caller_ctx c KeyPerm.Grant = ok (.Ok ()) ∧
                ((HasBit access_vec 3 ∧ root e = deniedRoot) ∨
                  (¬ HasBit access_vec 3 ∧
                    ∃ i kp e_p, i < 32 ∧ HasBit access_vec i ∧
                      keyPermFromI32 (bitVal i) = ok kp ∧
                      (∀ j, j < i → HasBit access_vec j →
                        ∃ kp_j, keyPermFromI32 (bitVal j) = ok kp_j ∧
                          keystore2_selinux.check_permission Keystore2_selinuxClassPermission
                            caller_ctx c kp_j = ok (.Ok ())) ∧
                      keystore2_selinux.check_permission Keystore2_selinuxClassPermission
                        caller_ctx c kp = ok (.Err e_p) ∧
                      root e = root e_p)))) ⦄ := by
  unfold check_grant_permission
  dsimp only
  split
  · rename_i hdom
    have hdom' : key.domain = domainApp := hdom
    split
    · rename_i hne
      have hne' : caller_uid ≠ key.nspace := by
        intro heq
        simp only [heq, bne_self_eq_false, Bool.false_eq_true] at hne
      have hperm : keystore2_selinux.Error.perm = ok keystore2_selinux.Error.PermissionDenied := rfl
      step with Keystore2Verify.SpecStyle.of_eq_ok hperm as ⟨e0, he0⟩
      subst e0
      obtain ⟨e', he', hroot⟩ := h_sel.2 keystore2_selinux.Error.PermissionDenied _
      step with Keystore2Verify.SpecStyle.of_eq_ok he' as ⟨res, hres⟩
      subst res
      exact Or.inl ⟨hdom', hne', hroot⟩
    · rename_i hneq
      have heq : caller_uid = key.nspace := by
        simp only [bne_iff_ne, ne_eq, not_not] at hneq
        exact hneq
      step with Keystore2Verify.StepAdapters.spec_with_eq (h_getcon hdom' heq) as ⟨r, hr⟩
      cases r with
      | Err e_get =>
        obtain ⟨e', he', hroot⟩ := h_ctxC.2 e_get _
        step with Keystore2Verify.SpecStyle.of_eq_ok he' as ⟨r1, hr1⟩
        subst r1
        step*
      | Ok ctx =>
        step with Keystore2Verify.SpecStyle.of_eq_ok (h_ctxC.1 ctx _) as ⟨r1, hr1⟩
        subst r1
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        have htarget : (key.domain = domainApp ∧ caller_uid = key.nspace ∧
            keystore2_selinux.getcon = ok (.Ok ctx)) ∨
          (key.domain = domainSelinux ∧
            lookup_keystore2_key_context key.nspace = ok (.Ok ctx)) :=
          Or.inl ⟨hdom', heq, hr⟩
        obtain ⟨c, hc⟩ := h_deref ctx htarget
        have hc' : keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref ctx = ok c := hc
        step with Keystore2Verify.SpecStyle.of_eq_ok hc' as ⟨c', hc_eq⟩
        subst c'
        obtain ⟨r_g, hr_g⟩ := h_grant_chk ctx c htarget hc
        step with Keystore2Verify.SpecStyle.of_eq_ok hr_g as ⟨r2, hr2⟩
        subst r2
        cases r_g with
        | Err e_g =>
          obtain ⟨e', he', hroot⟩ := h_ctxU.2 e_g _
          step with Keystore2Verify.SpecStyle.of_eq_ok he' as ⟨r3, hr3⟩
          subst r3
          step*
          · exact e'
          · rfl
          · subst result
            exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨ctx, c, hc, htarget, Or.inl ⟨e_g, hr_g, hroot⟩⟩)))
        | Ok u =>
          cases u
          step with Keystore2Verify.SpecStyle.of_eq_ok (h_ctxU.1 () _) as ⟨r3, hr3⟩
          subst r3
          obtain ⟨b, hb, hb_iff⟩ := grant_includes access_vec
          step with Keystore2Verify.SpecStyle.of_eq_ok hb as ⟨b', hb_eq⟩
          subst b'
          split
          · rename_i hbt
            have hbit : HasBit access_vec 3 := hb_iff.mp hbt
            have hperm :
                keystore2_selinux.Error.perm = ok keystore2_selinux.Error.PermissionDenied := rfl
            step with Keystore2Verify.SpecStyle.of_eq_ok hperm as ⟨e0, he0⟩
            subst e0
            obtain ⟨e', he', hroot⟩ := h_sel.2 keystore2_selinux.Error.PermissionDenied _
            step with Keystore2Verify.SpecStyle.of_eq_ok he' as ⟨res, hres⟩
            subst res
            exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨ctx, c, hc, htarget, Or.inr ⟨hr_g, Or.inl ⟨hbit, hroot⟩⟩⟩)))
          · rename_i hbf
            have hnbit : ¬ HasBit access_vec 3 := fun hb => hbf (hb_iff.mpr hb)
            step with Keystore2Verify.SpecStyle.of_eq_ok (key_perm_set_into_iter access_vec)
              as ⟨iter, hiter⟩
            subst iter
            step with check_grant_permission_loop0_spec walks root h_fmt h_ctxS caller_ctx
              access_vec ctx c hc (h_loop_chk ctx c htarget hc hr_g hnbit) as ⟨res, hres⟩
            cases res with
            | Ok u =>
              cases u
              exact ⟨hnbit, ctx, c, hc, htarget, hr_g, hres⟩
            | Err e =>
              exact Or.inr (Or.inr (Or.inr (Or.inr
                ⟨ctx, c, hc, htarget, Or.inr ⟨hr_g, Or.inr ⟨hnbit, hres⟩⟩⟩)))
  · rename_i hdom
    have hdom' : key.domain = domainSelinux := hdom
    step with Keystore2Verify.StepAdapters.spec_with_eq (h_lookup hdom') as ⟨r, hr⟩
    cases r with
    | Err e_look =>
      obtain ⟨e', he', hroot⟩ := h_ctxC.2 e_look _
      step with Keystore2Verify.SpecStyle.of_eq_ok he' as ⟨r1, hr1⟩
      subst r1
      step*
    | Ok ctx =>
      step with Keystore2Verify.SpecStyle.of_eq_ok (h_ctxC.1 ctx _) as ⟨r1, hr1⟩
      subst r1
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      have htarget : (key.domain = domainApp ∧ caller_uid = key.nspace ∧
          keystore2_selinux.getcon = ok (.Ok ctx)) ∨
        (key.domain = domainSelinux ∧
          lookup_keystore2_key_context key.nspace = ok (.Ok ctx)) :=
        Or.inr ⟨hdom', hr⟩
      obtain ⟨c, hc⟩ := h_deref ctx htarget
      have hc' : keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref ctx = ok c := hc
      step with Keystore2Verify.SpecStyle.of_eq_ok hc' as ⟨c', hc_eq⟩
      subst c'
      obtain ⟨r_g, hr_g⟩ := h_grant_chk ctx c htarget hc
      step with Keystore2Verify.SpecStyle.of_eq_ok hr_g as ⟨r2, hr2⟩
      subst r2
      cases r_g with
      | Err e_g =>
        obtain ⟨e', he', hroot⟩ := h_ctxU.2 e_g _
        step with Keystore2Verify.SpecStyle.of_eq_ok he' as ⟨r3, hr3⟩
        subst r3
        step*
        · exact e'
        · rfl
        · subst result
          exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨ctx, c, hc, htarget, Or.inl ⟨e_g, hr_g, hroot⟩⟩)))
      | Ok u =>
        cases u
        step with Keystore2Verify.SpecStyle.of_eq_ok (h_ctxU.1 () _) as ⟨r3, hr3⟩
        subst r3
        obtain ⟨b, hb, hb_iff⟩ := grant_includes access_vec
        step with Keystore2Verify.SpecStyle.of_eq_ok hb as ⟨b', hb_eq⟩
        subst b'
        split
        · rename_i hbt
          have hbit : HasBit access_vec 3 := hb_iff.mp hbt
          have hperm :
              keystore2_selinux.Error.perm = ok keystore2_selinux.Error.PermissionDenied := rfl
          step with Keystore2Verify.SpecStyle.of_eq_ok hperm as ⟨e0, he0⟩
          subst e0
          obtain ⟨e', he', hroot⟩ := h_sel.2 keystore2_selinux.Error.PermissionDenied _
          step with Keystore2Verify.SpecStyle.of_eq_ok he' as ⟨res, hres⟩
          subst res
          exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨ctx, c, hc, htarget, Or.inr ⟨hr_g, Or.inl ⟨hbit, hroot⟩⟩⟩)))
        · rename_i hbf
          have hnbit : ¬ HasBit access_vec 3 := fun hb => hbf (hb_iff.mpr hb)
          step with Keystore2Verify.SpecStyle.of_eq_ok (key_perm_set_into_iter access_vec)
            as ⟨iter, hiter⟩
          subst iter
          change check_grant_permission_loop0 { vec := access_vec, pos := 0#u8 } caller_ctx ctx
            ⦃ _ ⦄
          step with check_grant_permission_loop0_spec walks root h_fmt h_ctxS caller_ctx
            access_vec ctx c hc (h_loop_chk ctx c htarget hc hr_g hnbit) as ⟨res, hres⟩
          cases res with
          | Ok u =>
            cases u
            exact ⟨hnbit, ctx, c, hc, htarget, hr_g, hres⟩
          | Err e =>
            exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨ctx, c, hc, htarget, Or.inr ⟨hr_g, Or.inr ⟨hnbit, hres⟩⟩⟩)))
  · rename_i hnotapp hnotsel
    have happ : key.domain ≠ domainApp := hnotapp
    have hsel : key.domain ≠ domainSelinux := hnotsel
    step*
    obtain ⟨e', he', hroot⟩ := h_ks.2 sysError s1
    have he'' : core.result.Result.Insts.AnyhowContext.context (T := Unit)
        (anyhow.context.ext.StdError.Blanket error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay (.Err e) s1 = ok (.Err e') := by
      have hsys : sysError = error.Error.Rc 4#i32 := by
        open android_system_keystore2.aidl.android.system.keystore2.ResponseCode in
        unfold sysError ResponseCode.SYSTEM_ERROR
        rfl
      rw [e_post, ← hsys]
      exact he'
    step with Keystore2Verify.SpecStyle.of_eq_ok he'' as ⟨res, hres⟩
    subst res
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨happ, hsel, hroot⟩)))

end keystore2.permission
