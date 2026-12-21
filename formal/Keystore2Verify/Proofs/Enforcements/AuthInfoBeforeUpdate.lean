/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Proofs.Enforcements.AuthInfoGetAuthTokens

/-!
# Spec theorems for `AuthInfo::before_update`

Specifications for `AuthInfo::before_update`.

Source: "keystore2/src/enforcements.rs"
-/

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open enforcements.DeferredAuthState

/-- exact: `before_update` returns exactly what `AuthInfo::get_auth_tokens` returns for the same
auth info: the result and the new auth info. It adds nothing and fails in no other way. -/
theorem auth_info_before_update (self : enforcements.AuthInfo) :
    enforcements.AuthInfo.before_update self = enforcements.AuthInfo.get_auth_tokens self := by
  rfl

end Keystore2Verify.Enforcements

namespace keystore2.enforcements.AuthInfo
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Enforcements
open Keystore2Verify.SpecStyle
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open enforcements.DeferredAuthState

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::AuthInfo}::before_update`**

boundary(Arc::deref): in the state `Waiting req`, the statement pins the request `ar` that the
`Arc` `req` gives (one access); the request is shared with the token receiver of the operation.
dropped write: `AuthRequest::get_auth_tokens` takes the token out of the slot of `ar` through its
`MutexGuard` (`take()`, enforcements.rs:89-95); the emptied slot is not written back to the
request (idealisation I2), and the new state `Token` of the auth info is the extracted value only.
`before_update` delegates directly to `AuthInfo::get_auth_tokens`, returning the auth tokens
required before operation update and advancing a `Waiting` state to `Token` on success:
- `NoAuthRequired`: returns `Ok (None, None)` and leaves `self` unchanged.
- `Token hat tst`: returns `Ok (Some hat, tst)` and leaves `self` unchanged.
- `Waiting req`: dereferences `req` to `ar`; if `AuthRequest::get_auth_tokens ar` returns
  `Ok (hat, tst)`, returns `Ok (Some hat, tst)` and updates `state` to `Token hat tst`; if it
  returns `Err e`, returns an error with the same root cause as `e` and leaves `self` unchanged.
- `OpAuthRequired` or `TimeStampRequired`: returns an error whose root cause is
  `Error::Km(KEY_USER_NOT_AUTHENTICATED)` (-26) and leaves `self` unchanged.
Hypotheses, each scoped to the state that reaches the call: `AuthTokenCloneSpec` and
`OptionTimeStampCloneSpec` for token cloning; `arcDeref` and `AuthRequest::get_auth_tokens`
outcomes with `StrCtxKeeps` in `Waiting`; `CoreFmtArgumentsFromStrNonconstSpec`,
`AllocFmtFormatSpec`, `KsStringCtxAssumption`, and `KeyUserNotAuthenticatedSpec` in
`OpAuthRequired` and `TimeStampRequired`.
message text not specified (idealisation I6).
Intent: enforcements.rs:281-285 (`before_update` returns the auth tokens required by the
operation to commence update via `self.get_auth_tokens()`). -/
@[step]
theorem before_update_spec (root : anyhow.Error → ErrRoot) (self : AuthInfo)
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
    before_update self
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
  unfold before_update
  step with get_auth_tokens_spec root self htoken hwait hopreq htsreq
  exact ⟨result_post, result_post1, result_post2, result_post3, result_post4⟩

end keystore2.enforcements.AuthInfo
