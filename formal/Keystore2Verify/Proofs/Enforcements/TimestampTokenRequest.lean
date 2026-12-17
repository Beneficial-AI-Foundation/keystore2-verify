/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `timestamp_token_request`

`timestamp_token_request` is the worker that gets a timestamp token and sends it on a
channel to the thread that waits in `AuthRequest::get_auth_tokens`. The spec theorem says that
the worker returns, and what it queues or discards, for an open receiver and for a receiver that
has hung up. The statement about a panic and the implications from a returning worker stay
separate.

Source: "keystore2/src/enforcements.rs"
-/

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open std.sync.mpsc
open Keystore2Verify.Externals

/-- boundary(Sender::send): when `get_timestamp_token challenge` returns `r` (either a
`TimeStampToken` or its `error.Error`) and the receiver is present on `sender`, every normally
returning invocation of `timestamp_token_request challenge sender` executes `Sender::send sender r`
once, queueing `r` onto `sender` (`sendObs.attempts sender r = [.queued r]`). The returning send
is derived by inverting the worker invocation rather than assumed independently.
In the Rust source this path does not log.
Intent: enforcements.rs:242-246; the receiver at enforcements.rs:97-107 reads from this channel
when its `recv` succeeds. -/
theorem timestamp_token_request_sent (sendObs : TimestampSendObs)
    (hsendSpec : TimestampSendSpec sendObs)
    (challenge : utils.Challenge)
    (sender : Sender (TsResult))
    (r : TsResult)
    (hget : enforcements.get_timestamp_token challenge = ok r)
    (hopen : sendObs.receiverOpen sender r = true) :
    enforcements.timestamp_token_request challenge sender = ok () →
      sendObs.attempts sender r = [.queued r] := by
  intro hret
  simp only [enforcements.timestamp_token_request, hget, bind_ok] at hret
  cases hsend : Sender.send sender r with
  | vis _ _ => simp [hsend] at hret
  | div => simp [hsend] at hret
  | ret res => exact ((hsendSpec sender r res hsend).1 hopen).2

/-- boundary(Sender::send): when `get_timestamp_token challenge` returns `r` and the receiver has
hung up on `sender` (`sendObs.receiverOpen sender r = false`), every normally returning invocation
of `timestamp_token_request challenge sender` executes `Sender::send sender r` once (receiving
`Err r` with the exact input payload `r` and recording `[.discarded r]`), and when `Info` logging
is enabled (`ExternalsMore.LogLevelEnabled log.Level.Info`), executes `log::__private_api::log` at
target `"keystore2::enforcements"` and level `Info`, dispatching the informational log
(`logged (toStr "keystore2::enforcements") log.Level.Info = true`). Both the send and the
conditional log dispatch are derived by inverting the returning worker invocation without assuming
`Sender::send = ok ...` or a total `LogPrivateApiLogSpec` premise.
Intent: enforcements.rs:243-245 (a hung-up receiver is discarded and logged at `info`, not an error
of the worker). -/
theorem timestamp_token_request_hung_up (sendObs : TimestampSendObs)
    (hsendSpec : TimestampSendSpec sendObs)
    (logged : Str → log.Level → Bool) (hdispatch : ExternalsMore.LogDispatchSpec logged)
    (challenge : utils.Challenge)
    (sender : Sender (TsResult))
    (r : TsResult)
    (hget : enforcements.get_timestamp_token challenge = ok r)
    (hclosed : sendObs.receiverOpen sender r = false) :
    enforcements.timestamp_token_request challenge sender = ok () →
      sendObs.attempts sender r = [.discarded r] ∧
      (ExternalsMore.LogLevelEnabled log.Level.Info →
        logged (toStr "keystore2::enforcements") log.Level.Info = true) := by
  intro hret
  simp only [enforcements.timestamp_token_request, hget, bind_ok] at hret
  cases hsend : Sender.send sender r with
  | vis _ _ => simp [hsend] at hret
  | div => simp [hsend] at hret
  | ret res =>
    obtain ⟨rfl, hatt⟩ := (hsendSpec sender r res hsend).2 hclosed
    refine ⟨hatt, fun hen => ?_⟩
    obtain ⟨hb, lf, hlf, hb1⟩ := hen
    simp only [hsend, hb, hlf, hb1, bind_ok, ↓reduceIte,
      core.fmt.rt.Argument.new_debug, core.fmt.Arguments.new] at hret
    erw [bind_ok, bind_ok] at hret
    cases hloc : log.__private_api.loc with
    | vis _ _ => simp [hloc] at hret
    | div => simp [hloc] at hret
    | ret l =>
      simp only [hloc, bind_ok] at hret
      exact hdispatch () _ log.Level.Info _ hret

/-- boundary(get_timestamp_token): if `get_timestamp_token` panics because no secure clock service
can be obtained (its `expect`, enforcements.rs:235-238), `timestamp_token_request` panics before
anything is sent on the channel. Hypothesis: the outcome of `get_timestamp_token` (a panic).
Intent: the `expect` message at enforcements.rs:234-240 ("Secure Clock service must be present if
TimeStampTokens are required"): a missing secure clock is a fail-fast invariant of the device. -/
theorem timestamp_token_request_clock_panics (challenge : utils.Challenge)
    (sender : Sender (TsResult))
    (hget : enforcements.get_timestamp_token challenge = fail Error.panic) :
    enforcements.timestamp_token_request challenge sender = fail Error.panic := by
  simp [enforcements.timestamp_token_request, hget]

end Keystore2Verify.Enforcements

namespace keystore2.enforcements
open Aeneas Aeneas.Std Result
open std.sync.mpsc
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Enforcements

/-- **Spec theorem for `keystore2::enforcements::timestamp_token_request`**

boundary(Sender::send): when `get_timestamp_token challenge` returns `r` (either a `TimeStampToken`
or its `error.Error`) and `Sender::send sender r` returns normally,
`timestamp_token_request challenge sender` returns `ok ()` and makes one delivery attempt on
`sender`. When the receiver is present (`sendObs.receiverOpen sender r = true`), it queues `r`
(`sendObs.attempts sender r = [.queued r]`); in the Rust source this path does not log. When the
receiver has hung up (`sendObs.receiverOpen sender r = false`), it records `[.discarded r]` and,
when `Info` logging is enabled (`ExternalsMore.LogLevelEnabled log.Level.Info`), dispatches the
`Info` log at target `"keystore2::enforcements"` for every `logged` that meets
`ExternalsMore.LogDispatchSpec`. Only this path takes the returning-log assumption
`ExternalsMore.LogCallReturnsSpec` (logging is disabled, or enabled and `loc` and `log` return).
A worker stub that always fails does not satisfy it. The pre-condition that `get_timestamp_token`
returns leaves out its panic when no secure clock service can be obtained; that run is the panic
equation `timestamp_token_request_clock_panics`.
Intent: enforcements.rs:242-246; the receiver at enforcements.rs:97-107 reads from this channel
when its `recv` succeeds, and a hung-up receiver is discarded and logged at `info`, not an error of
the worker (enforcements.rs:243-245). -/
@[step]
theorem timestamp_token_request_spec (sendObs : TimestampSendObs)
    (hsendSpec : TimestampSendSpec sendObs)
    (challenge : utils.Challenge)
    (sender : Sender TsResult)
    (r : TsResult)
    (hget : get_timestamp_token challenge = ok r)
    (hsend : Sender.send sender r ⦃ fun _ => True ⦄)
    (hlogRet : sendObs.receiverOpen sender r = false →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::enforcements") log.Level.Info) :
    timestamp_token_request challenge sender ⦃ (result : Unit) =>
      result = () ∧
      (sendObs.receiverOpen sender r = true → sendObs.attempts sender r = [.queued r]) ∧
      (sendObs.receiverOpen sender r = false →
        sendObs.attempts sender r = [.discarded r] ∧
        (ExternalsMore.LogLevelEnabled log.Level.Info →
          ∀ logged : Str → log.Level → Bool, ExternalsMore.LogDispatchSpec logged →
            logged (toStr "keystore2::enforcements") log.Level.Info = true)) ⦄ := by
  unfold timestamp_token_request
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hget as ⟨r', hr'⟩
  subst hr'
  step with Keystore2Verify.StepAdapters.spec_with_eq hsend as ⟨res, hs⟩
  cases hopen : sendObs.receiverOpen sender r' with
  | true =>
    obtain ⟨rfl, hatt⟩ := (hsendSpec sender r' res hs).1 hopen
    step*
  | false =>
    obtain ⟨rfl, hatt⟩ := (hsendSpec sender r' res hs).2 hopen
    dsimp only
    rcases hlogRet hopen with (hb_false | ⟨hb_true, lf, hlf, hb1_false⟩) |
      ⟨hb_true, ⟨lf, hlf, hb1_true⟩, l, hloc, hlog⟩
    · step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hb_false as ⟨b, hb⟩
      subst hb
      step*
      exact ⟨fun h => (by cases h), hatt, fun hen => by
        have := Result.ok_injective (hb_false.symm.trans hen.1)
        cases this⟩
    · step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hb_true as ⟨b, hb⟩
      subst hb
      simp only [↓reduceIte]
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hlf as ⟨lf', hlf'⟩
      subst hlf'
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hb1_false as ⟨b1, hb1⟩
      subst hb1
      step*
      exact ⟨fun h => (by cases h), hatt, fun hen => by
        obtain ⟨_, lf'', hlf'', hb1'⟩ := hen
        obtain rfl := Result.ok_injective (hlf.symm.trans hlf'')
        have := Result.ok_injective (hb1_false.symm.trans hb1')
        cases this⟩
    · step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hb_true as ⟨b, hb⟩
      subst hb
      simp only [↓reduceIte]
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hlf as ⟨lf', hlf'⟩
      subst hlf'
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hb1_true as ⟨b1, hb1⟩
      subst hb1
      simp only [↓reduceIte]
      step
      step
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hloc as ⟨l', hl'⟩
      subst hl'
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hlog () a1)
      exact ⟨fun h => (by cases h), hatt, fun _ logged hdisp =>
        hdisp () () log.Level.Info _ (hlog () ())⟩

end keystore2.enforcements
