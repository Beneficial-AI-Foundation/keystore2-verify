/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.Enforcements.AuthRequestGetAuthTokens

/-!
# Spec theorem for `AuthInfo::get_auth_tokens`

`get_auth_tokens` returns the tokens that an operation needs and, when the operation waited
for them, moves the auth info to the state `Token`. The spec theorem covers each state of the
auth info: no authorization required, tokens already held, a wait for a per-operation token or
for a timestamp token, and the two states that fail with `KEY_USER_NOT_AUTHENTICATED`.

Source: "keystore2/src/enforcements.rs"
-/

namespace keystore2.enforcements.AuthInfo
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Enforcements
open Keystore2Verify.SpecStyle
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open enforcements.DeferredAuthState

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::AuthInfo}::get_auth_tokens`**

boundary(Arc::deref): in the state `Waiting req`, the statement pins the request `ar` that the
`Arc` `req` gives (one access); the request is shared with the token receiver of the operation, and
which tokens it holds is ambient state (BD-117).
dropped write: `AuthRequest::get_auth_tokens` takes the token out of the slot of `ar` through its
`MutexGuard` (`take()`, enforcements.rs:89-95); the emptied slot is not written back to the request
(idealisation I2, BD-025), and the new state `Token` of the auth info is the extracted value only.
conditional: by the state of the auth info.
- No authorization required: `get_auth_tokens` returns `Ok (None, None)` and leaves the auth info
  unchanged.
- The auth info already holds the tokens `hat` and `tst`: it returns them (`Some hat` and `tst`)
  and leaves the auth info unchanged.
- The operation waits on the request `req`, whose `Arc` gives `ar`, for a per-operation token
  or for a timestamp token: if `AuthRequest::get_auth_tokens` on `ar` returns `Ok (hat, tst)`,
  the function returns `Some hat` and `tst`, and the new auth info holds them in the state
  `Token hat tst` (the returned tokens are clones; the stored ones are the originals); if it
  returns the error `e`, the function returns an error with the same root cause as `e`, and the
  outer state stays `Waiting req` (the extracted auth info is unchanged, idealisation I2). On a
  timestamp request that fails after the token was taken (a disconnected sender or an error from
  the worker), the token mutex inside the request has already had `take()` called and now holds
  `None`; that write inside the `Arc` is not in the extracted value.
- The operation needs a per-operation token that was never requested (`OpAuthRequired`) or a
  timestamp token that was never requested (`TimeStampRequired`): it returns an error whose root
  cause is `Error::Km(KEY_USER_NOT_AUTHENTICATED)` (-26), and leaves the auth info unchanged.
Hypotheses, each only in the state that reaches the call: the assumptions about `clone` of an
auth token and of an optional timestamp token (when the auth info holds the tokens, and when the
request returns them); the outcome of `deref` on the `Arc` of the request and of
`AuthRequest::get_auth_tokens` on it, with the pointwise `context` pre-condition
`StrCtxKeeps root r` on its result `r` (it follows from `AnyStrCtxPreservesOkSpec` on an `Ok`,
and from `AnyWalkedStrCtxSpec` on an error whose cause chain can be walked); and for
`OpAuthRequired` and `TimeStampRequired`, the assumption that the constant
`KEY_USER_NOT_AUTHENTICATED` is -26 (`KeyUserNotAuthenticatedSpec`), the shared assumptions about
`from_str_nonconst` and `format`, and the `context` assumption at the call that adds the message
to a keystore2 error.
message text not specified (idealisation I6)
Intent: the doc comment enforcements.rs:334-338 (the tokens of a deferred authorization are moved
into the state `Token` for future use; the function fails with
`ErrorCode::KEY_USER_NOT_AUTHENTICATED` when the tokens it needs are not there) and the code
enforcements.rs:339-357 (`auth_request.get_auth_tokens().context(..)?` returns the error at
once, before any assignment to the state). -/
@[step]
theorem get_auth_tokens_spec (root : anyhow.Error → ErrRoot) (self : AuthInfo)
    (htoken : ∀ hat tst, self.state = Token hat tst →
      AuthTokenCloneSpec ∧ OptionTimeStampCloneSpec)
    (hwait : ∀ req, self.state = Waiting req →
      ∃ ar r, arcDeref alloc.alloc.Global req = ok ar ∧ AuthRequest.get_auth_tokens ar = ok r ∧
        StrCtxKeeps root r ∧ (∀ v, r = .Ok v → AuthTokenCloneSpec ∧ OptionTimeStampCloneSpec))
    (hopreq : ∀ sids ty, self.state = OpAuthRequired sids ty →
      CoreFmtArgumentsFromStrNonconstSpec ∧ AllocFmtFormatSpec ∧
        KsStringCtxAssumption root (Option AuthToken × Option TimeStamp) ∧
        KeyUserNotAuthenticatedSpec)
    (htsreq : ∀ hat, self.state = TimeStampRequired hat →
      CoreFmtArgumentsFromStrNonconstSpec ∧ AllocFmtFormatSpec ∧
        KsStringCtxAssumption root (Option AuthToken × Option TimeStamp) ∧
        KeyUserNotAuthenticatedSpec) :
    get_auth_tokens self
      ⦃ (result : core.result.Result (Option AuthToken × Option TimeStamp) anyhow.Error ×
          AuthInfo) =>
      (self.state = NoAuthRequired → result = (.Ok (none, none), self)) ∧
      (∀ hat tst, self.state = Token hat tst → result = (.Ok (some hat, tst), self)) ∧
      (∀ req ar, self.state = Waiting req → arcDeref alloc.alloc.Global req = ok ar →
        (∀ hat tst, AuthRequest.get_auth_tokens ar = ok (.Ok (hat, tst)) →
          result = (.Ok (some hat, tst), { self with state := Token hat tst })) ∧
        (∀ e, AuthRequest.get_auth_tokens ar = ok (.Err e) →
          ∃ e', result = (.Err e', self) ∧ root e' = root e)) ∧
      (∀ sids ty, self.state = OpAuthRequired sids ty →
        ∃ e, result = (.Err e, self) ∧ root e = ErrRoot.ks (error.Error.Km (-26)#i32)) ∧
      (∀ hat, self.state = TimeStampRequired hat →
        ∃ e, result = (.Err e, self) ∧ root e = ErrRoot.ks (error.Error.Km (-26)#i32)) ⦄ := by
  unfold get_auth_tokens
  cases hst : self.state with
  | NoAuthRequired =>
    step*
    exact ⟨fun _ => trivial, fun _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | OpAuthRequired sids ty =>
    obtain ⟨hstr, hfmt, hctx, hec⟩ := hopreq sids ty hst
    dsimp only [KeyUserNotAuthenticatedSpec, ExternalsMore.AidlConstAssumption] at hec
    step with spec_eq_iff_ok.mpr hec as ⟨ec', hec'⟩
    subst hec'
    step*
    subst s1_post
    obtain ⟨e, he, hroot⟩ := hctx.2 (error.Error.Km (-26)#i32) s1
    step with spec_eq_iff_ok.mpr he
    exact ⟨fun h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ _ => ⟨e, r_post, hroot⟩, fun _ h => (by cases h)⟩
  | TimeStampRequired hat =>
    obtain ⟨hstr, hfmt, hctx, hec⟩ := htsreq hat hst
    dsimp only [KeyUserNotAuthenticatedSpec, ExternalsMore.AidlConstAssumption] at hec
    step with spec_eq_iff_ok.mpr hec as ⟨ec', hec'⟩
    subst hec'
    step*
    subst s1_post
    obtain ⟨e, he, hroot⟩ := hctx.2 (error.Error.Km (-26)#i32) s1
    step with spec_eq_iff_ok.mpr he
    exact ⟨fun h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ h => (by cases h), fun _ _ => ⟨e, r_post, hroot⟩⟩
  | Waiting req =>
    obtain ⟨ar, r, har, hr, hkeep, hclone⟩ := hwait req hst
    step with spec_eq_iff_ok.mpr har as ⟨ar', har'⟩
    subst har'
    step with spec_eq_iff_ok.mpr hr as ⟨r', hr'⟩
    subst hr'
    cases r' with
    | Ok v =>
      rcases v with ⟨hat, tst⟩
      obtain ⟨hhat, htst⟩ := hclone (hat, tst) rfl
      step with spec_eq_iff_ok.mpr (hkeep (toStr "In AuthInfo::get_auth_tokens.")) as ⟨res, hres⟩
      subst hres
      step as ⟨cf, hcf⟩
      subst hcf
      step*
      refine ⟨fun h => (by cases h), fun _ _ h => (by cases h), ?_,
        fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
      rintro req1 ar1 hreq har1
      cases hreq
      rw [har] at har1
      obtain rfl := Result.ok_injective har1
      refine ⟨fun hat' tst' h => ?_, fun e h => ?_⟩
      · rw [hr] at h
        have hok := Result.ok_injective h
        cases hok
        simp only [hat1_post, o_post]
        exact ⟨trivial, trivial⟩
      · rw [hr] at h
        have hok := Result.ok_injective h
        cases hok
    | Err e =>
      obtain ⟨e', he', hroot⟩ := hkeep (toStr "In AuthInfo::get_auth_tokens.")
      step with spec_eq_iff_ok.mpr he' as ⟨res, hres⟩
      subst hres
      step as ⟨cf, hcf⟩
      subst hcf
      step*
      · exact e'
      · rfl
      · refine ⟨fun h => (by cases h), fun _ _ h => (by cases h), ?_,
          fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
        rintro req1 ar1 hreq har1
        cases hreq
        rw [har] at har1
        obtain rfl := Result.ok_injective har1
        refine ⟨fun hat' tst' h => ?_, fun e0 h => ?_⟩
        · rw [hr] at h
          have hok := Result.ok_injective h
          cases hok
        · rw [hr] at h
          have hok := Result.ok_injective h
          cases hok
          exact ⟨e', r2_post, hroot⟩
  | Token hat tst =>
    obtain ⟨hhat, htst⟩ := htoken hat tst hst
    step*
    refine ⟨fun h => (by cases h), fun hat' tst' h => ?_, fun _ _ h => (by cases h),
      fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
    cases h
    simp only [hat1_post, o_post]

end keystore2.enforcements.AuthInfo
