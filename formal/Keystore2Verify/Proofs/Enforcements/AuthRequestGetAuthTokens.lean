/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `AuthRequest::get_auth_tokens`

`get_auth_tokens` takes the token out of the slot of the request and, for a request in the
state `TimeStamp`, receives the timestamp token that the worker sends. The spec theorem covers
an empty slot, a request in the state `OpAuth`, and a request in the state `TimeStamp` whose
receive returns a token, an error of the worker or a `RecvError`.

Source: "keystore2/src/enforcements.rs"
-/

namespace keystore2.enforcements.AuthRequest
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Enforcements
open std.sync.poison
open std.sync.mpsc
open std.sync.poison.mutex
open MutexGuard.Insts
open CoreOpsDerefDerefMut renaming deref_mut → guardDerefMut
open CoreOpsDerefDeref renaming deref → guardDeref
open android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode
  renaming KEY_USER_NOT_AUTHENTICATED → keyUserNotAuthenticated

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::AuthRequest}::get_auth_tokens`**

boundary(MutexGuard::deref_mut): the statement pins the content `o` of the token slot (one
read); on the slot-only paths (an empty slot, and a request in the state `OpAuth`) this is the
only observation.
boundary(MutexGuard::deref_mut, Receiver::recv): for a request in the state `TimeStamp` whose
slot holds a token (`o = some hat`), the statement pins the content `o` of the token slot (one
read) and the outcome of the receive from the timestamp worker.
dropped write: the token is taken out of the slot through the mutex guard (`take()`,
enforcements.rs:89-95), which leaves the slot empty at the take; the translation discards that
write (idealisation I2). The private setter `add_auth_token` (enforcements.rs:84-86) can later
write `Some(hat)` into the slot, so one read does not fix what a later read observes, and no
statement says what the slot holds afterwards.
conditional: the call takes the token out of the slot `self.hat` under its lock. If the slot is
empty, the function returns an error whose root cause is `Error::Km(KEY_USER_NOT_AUTHENTICATED)`,
whatever the state of the request. If the slot holds the token `hat`: for a request in the state
`OpAuth`, the function returns `Ok (hat, None)`; for a request in the state `TimeStamp recv`, it
receives on `recv` and returns `Ok (hat, Some tst)` if the receive returns the timestamp token
`tst`, an error whose root cause is `e` if it returns the error `e` that the worker sent, and an
error whose root cause is the `RecvError` if the sender is gone (`ErrRoot` has no constructor for
it, so the class is `other`). In the Rust source the constant `KEY_USER_NOT_AUTHENTICATED` and the
first message are evaluated on every path that passes the lock, also when the slot holds a token.
Hypotheses: the outcomes of the lock `Mutex::lock` on `self.hat` (it returns the guard `g`), of
`deref_mut` on `g` (it returns the content `o`), and of the constant `KEY_USER_NOT_AUTHENTICATED`
(it is `ec`); the shared assumptions about `from_str_nonconst` and `format`; and the `context`
assumption at the call that adds the message to a keystore2 error. Only for a request in the state
`TimeStamp recv` whose slot holds a token: that `Mutex::lock` on `recv` returns a guard, that
`deref` of that guard returns a receiver and that `Receiver::recv` on it returns; the `context`
assumption of the receive message (`RecvStrCtxAssumption`); and, only when the receive returns
the result of the worker, the `context` assumption of the worker-result message. In the Rust
source the path of a `RecvError` returns before the second message is formatted.
Intent: the doc comment of the slot, enforcements.rs:65; enforcements.rs:88-112. -/
@[step]
theorem get_auth_tokens_spec (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxAssumption root AuthToken)
    (self : AuthRequest) (g : MutexGuard (Option AuthToken)) (o : Option AuthToken)
    (f : Option AuthToken → MutexGuard (Option AuthToken))
    (ec : KmErrorCode)
    (hlock : Mutex.lock self.hat = ok (.Ok g)) (hmut : guardDerefMut g = ok (o, f))
    (hec : keyUserNotAuthenticated = ok ec)
    (hrecv : ∀ hat recv, o = some hat → self.state = AuthRequestState.TimeStamp recv →
      RecvStrCtxAssumption root ∧
      ∃ g1 r v, Mutex.lock recv = ok (.Ok g1) ∧ guardDeref g1 = ok r ∧
        Receiver.recv r = ok v ∧ (∀ x, v = .Ok x → KsStringCtxAssumption root TimeStamp)) :
    get_auth_tokens self
      ⦃ (result : core.result.Result (AuthToken × Option TimeStamp) anyhow.Error) =>
      (o = none → ∃ e, result = .Err e ∧ root e = ErrRoot.ks (error.Error.Km ec)) ∧
      (∀ hat, o = some hat → self.state = AuthRequestState.OpAuth →
        result = .Ok (hat, none)) ∧
      (∀ hat recv g1 r, o = some hat → self.state = AuthRequestState.TimeStamp recv →
        Mutex.lock recv = ok (.Ok g1) → guardDeref g1 = ok r →
        (∀ tst, Receiver.recv r = ok (.Ok (.Ok tst)) → result = .Ok (hat, some tst)) ∧
        (∀ e, Receiver.recv r = ok (.Ok (.Err e)) →
          ∃ e', result = .Err e' ∧ root e' = ErrRoot.ks e) ∧
        (∀ re, Receiver.recv r = ok (.Err re) →
          ∃ e', result = .Err e' ∧ root e' = ErrRoot.other)) ⦄ := by
  unfold get_auth_tokens
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hlock as ⟨g', hg'⟩
  subst hg'
  step as ⟨mg, hmg⟩
  cases hmg
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hmut as ⟨o1, f1, ho1, _⟩
  subst ho1
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hec as ⟨ec', hec'⟩
  subst hec'
  unfold core.option.Option.ok_or
  cases o1 with
  | none =>
    step*
    subst s1_post
    obtain ⟨e, he, hroot⟩ := hctx.2 (error.Error.Km ec') s1
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr he as ⟨res, hres⟩
    subst hres
    step as ⟨cf, hcf⟩
    subst hcf
    step*
    · exact e
    · rfl
    · exact ⟨⟨e, result_post, hroot⟩, fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
  | some hat =>
    step*
    subst s1_post
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hctx.1 hat s1) as ⟨res, hres⟩
    subst hres
    step as ⟨cf, hcf⟩
    subst hcf
    dsimp only
    cases hst : self.state with
    | OpAuth =>
      step*
      exact ⟨fun h => (by cases h), fun _ h _ => by cases h; rfl,
        fun _ _ _ _ _ h => (by cases h)⟩
    | TimeStamp recv =>
      obtain ⟨hrecv_ctx, g1, r, v, hlock1, hderef1, hrecv1, hts_ctx⟩ := hrecv hat recv rfl hst
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hlock1 as ⟨g1', hg1'⟩
      subst hg1'
      step as ⟨mg1, hmg1⟩
      cases hmg1
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hderef1 as ⟨r', hr'⟩
      subst hr'
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hrecv1 as ⟨v', hv'⟩
      subst hv'
      cases v' with
      | Err re =>
        obtain ⟨e', he', hroot⟩ := hrecv_ctx.2 re (toStr "In get_auth_tokens: Sender disconnected.")
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr he' as ⟨res1, hres1⟩
        subst hres1
        step as ⟨cf1, hcf1⟩
        subst hcf1
        step*
        · exact e'
        · rfl
        · refine ⟨fun h => (by cases h), fun _ _ h => (by cases h), ?_⟩
          rintro hat1 recv1 g1' r' hhat hrec hg1' hr'
          cases hhat
          cases hrec
          rw [hlock1] at hg1'
          have hokg := Result.ok_injective hg1'
          injection hokg with hg1_eq
          subst hg1_eq
          rw [hderef1] at hr'
          obtain rfl := Result.ok_injective hr'
          refine ⟨fun _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩
          · rw [hrecv1] at h; cases Result.ok_injective h
          · rw [hrecv1] at h; cases Result.ok_injective h
          · exact ⟨e', result_post, hroot⟩
      | Ok x =>
        have hok_recv := hrecv_ctx.1 x (toStr "In get_auth_tokens: Sender disconnected.")
        have hctx2 := hts_ctx x rfl
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hok_recv as ⟨res1, hres1⟩
        subst hres1
        step as ⟨cf1, hcf1⟩
        subst hcf1
        step*
        subst s3_post
        cases x with
        | Ok tst =>
          step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hctx2.1 tst s3) as ⟨res2, hres2⟩
          subst hres2
          step as ⟨cf2, hcf2⟩
          subst hcf2
          step*
          refine ⟨fun h => (by cases h), fun _ _ h => (by cases h), ?_⟩
          rintro hat1 recv1 g1' r' hhat hrec hg1' hr'
          cases hhat
          cases hrec
          rw [hlock1] at hg1'
          have hokg := Result.ok_injective hg1'
          injection hokg with hg1_eq
          subst hg1_eq
          rw [hderef1] at hr'
          obtain rfl := Result.ok_injective hr'
          refine ⟨fun tst' h => ?_, fun _ h => ?_, fun _ h => ?_⟩
          · rw [hrecv1] at h; cases Result.ok_injective h; rfl
          · rw [hrecv1] at h; cases Result.ok_injective h
          · rw [hrecv1] at h; cases Result.ok_injective h
        | Err e =>
          obtain ⟨e', he', hroot⟩ := hctx2.2 e s3
          step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr he' as ⟨res2, hres2⟩
          subst hres2
          step as ⟨cf2, hcf2⟩
          subst hcf2
          step*
          · exact e'
          · rfl
          · refine ⟨fun h => (by cases h), fun _ _ h => (by cases h), ?_⟩
            rintro hat1 recv1 g1' r' hhat hrec hg1' hr'
            cases hhat
            cases hrec
            rw [hlock1] at hg1'
            have hokg := Result.ok_injective hg1'
            injection hokg with hg1_eq
            subst hg1_eq
            rw [hderef1] at hr'
            obtain rfl := Result.ok_injective hr'
            refine ⟨fun _ h => ?_, fun e0 h => ?_, fun _ h => ?_⟩
            · rw [hrecv1] at h; cases Result.ok_injective h
            · rw [hrecv1] at h; cases Result.ok_injective h
              exact ⟨e', result_post, hroot⟩
            · rw [hrecv1] at h; cases Result.ok_injective h

end keystore2.enforcements.AuthRequest
