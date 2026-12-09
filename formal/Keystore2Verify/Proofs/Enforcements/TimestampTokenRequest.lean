import Keystore2Verify.Specs.Defs.Enforcements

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
  sorry

/-- boundary(Sender::send): forward return statement for an open receiver on `sender`.
When `get_timestamp_token challenge` returns `r` (either a `TimeStampToken` or its `error.Error`),
`Sender::send sender r` returns normally, and `sendObs.receiverOpen sender r = true`,
`timestamp_token_request challenge sender` returns `ok ()` and queues `r` once on `sender`
(`sendObs.attempts sender r = [.queued r]`). A worker stub that always fails does not satisfy it.
In the Rust source this path does not log.
Intent: enforcements.rs:242-246; the receiver at enforcements.rs:97-107 reads from this channel
when its `recv` succeeds. -/
theorem timestamp_token_request_sent_returns (sendObs : TimestampSendObs)
    (hsendSpec : TimestampSendSpec sendObs)
    (challenge : utils.Challenge)
    (sender : Sender TsResult)
    (r : TsResult)
    (res : core.result.Result Unit (SendError TsResult))
    (hget : enforcements.get_timestamp_token challenge = ok r)
    (hsend : Sender.send sender r = ok res)
    (hopen : sendObs.receiverOpen sender r = true) :
    enforcements.timestamp_token_request challenge sender = ok () ∧
      sendObs.attempts sender r = [.queued r] := by
  sorry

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
  sorry

/-- boundary(Sender::send): forward return statement for a hung-up receiver on `sender`.
When `get_timestamp_token challenge` returns `r`, `Sender::send sender r` returns normally with
`sendObs.receiverOpen sender r = false`, and `Info` logging at target `"keystore2::enforcements"`
either is disabled or returns normally (`ExternalsMore.LogCallReturnsSpec`),
`timestamp_token_request challenge sender` still returns `ok ()` (a hung-up receiver is not an
error of the worker), records `[.discarded r]`, and dispatches the `Info` log when `Info` logging
is enabled. A worker stub that always fails does not satisfy it.
Intent: enforcements.rs:243-245 (a hung-up receiver is discarded and logged at `info`, not an
error of the worker). -/
theorem timestamp_token_request_hung_up_returns (sendObs : TimestampSendObs)
    (hsendSpec : TimestampSendSpec sendObs)
    (logged : Str → log.Level → Bool) (hdispatch : ExternalsMore.LogDispatchSpec logged)
    (hlogRet : ExternalsMore.LogCallReturnsSpec (toStr "keystore2::enforcements") log.Level.Info)
    (challenge : utils.Challenge)
    (sender : Sender TsResult)
    (r : TsResult)
    (res : core.result.Result Unit (SendError TsResult))
    (hget : enforcements.get_timestamp_token challenge = ok r)
    (hsend : Sender.send sender r = ok res)
    (hclosed : sendObs.receiverOpen sender r = false) :
    enforcements.timestamp_token_request challenge sender = ok () ∧
      sendObs.attempts sender r = [.discarded r] ∧
      (ExternalsMore.LogLevelEnabled log.Level.Info →
        logged (toStr "keystore2::enforcements") log.Level.Info = true) := by
  sorry

/-- boundary(get_timestamp_token): if `get_timestamp_token` panics because no secure clock service
can be obtained (its `expect`, enforcements.rs:235-238), `timestamp_token_request` panics before
anything is sent on the channel. Hypothesis: the outcome of `get_timestamp_token` (a panic).
Intent: the `expect` message at enforcements.rs:234-240 ("Secure Clock service must be present if
TimeStampTokens are required"): a missing secure clock is a fail-fast invariant of the device. -/
theorem timestamp_token_request_clock_panics (challenge : utils.Challenge)
    (sender : Sender (TsResult))
    (hget : enforcements.get_timestamp_token challenge = fail Error.panic) :
    enforcements.timestamp_token_request challenge sender = fail Error.panic := by
  sorry
