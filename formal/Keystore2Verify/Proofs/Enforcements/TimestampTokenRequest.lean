import Keystore2Verify.Specs.Defs.Enforcements

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open std.sync.mpsc
open Keystore2Verify.Externals

/-- boundary(Sender::send): if the send on `sender` succeeds, `timestamp_token_request` returns
`()` and makes exactly one send attempt on `sender`, queueing the exact secure-clock result `r`
(either a `TimeStampToken` or its `error.Error`) produced by `get_timestamp_token challenge`.
In the Rust source this path does not log. Hypotheses: the channel send assumption
(`TimestampSendSpec sendObs`), the outcome `r` of `get_timestamp_token challenge`, and that
`Sender::send sender r` returns `Ok ()`.
Intent: enforcements.rs:242-246; the receiver at enforcements.rs:97-107 waits for this value. -/
theorem timestamp_token_request_sent (sendObs : TimestampSendObs)
    (hsendSpec : TimestampSendSpec sendObs)
    (challenge : utils.Challenge)
    (sender : Sender (TsResult))
    (r : TsResult)
    (hget : enforcements.get_timestamp_token challenge = ok r)
    (hsend : Sender.send sender r = ok (.Ok ())) :
    enforcements.timestamp_token_request challenge sender = ok () ∧
      sendObs sender r = [.queued r] := by
  sorry

/-- boundary(Sender::send): if the receiver has hung up, `timestamp_token_request` returns `()`,
makes exactly one send attempt on `sender` carrying the secure-clock result `r` for `challenge`
which is discarded on disconnection (`[.discarded r]`), and dispatches an informational log when
`Info` logging is enabled (`LogLevelEnabled log.Level.Info → logged log.Level.Info = true`).
The result is `()` at every logging level. Hypotheses: `TimestampSendSpec sendObs`,
`LogDispatchSpec logged`, the outcomes of `get_timestamp_token` and `Sender::send` (`Err e`), and
the shared logging assumptions (`LogLevelPartialCmpSpec`, `LogMaxLevelSpec`, `LogLocSpec`,
`LogPrivateApiLogSpec`).
Intent: enforcements.rs:243-245 (a hung-up receiver is discarded and logged at `info`, not an error
of the worker). -/
theorem timestamp_token_request_hung_up (sendObs : TimestampSendObs)
    (hsendSpec : TimestampSendSpec sendObs)
    (logged : log.Level → Bool) (hdispatch : LogDispatchSpec logged)
    (challenge : utils.Challenge)
    (hcmp : LogLevelPartialCmpSpec) (hmax : LogMaxLevelSpec) (hloc : LogLocSpec)
    (hlog : LogPrivateApiLogSpec)
    (sender : Sender (TsResult))
    (r : TsResult)
    (e : SendError (TsResult))
    (hget : enforcements.get_timestamp_token challenge = ok r)
    (hsend : Sender.send sender r = ok (.Err e)) :
    enforcements.timestamp_token_request challenge sender = ok () ∧
      sendObs sender r = [.discarded r] ∧
      (LogLevelEnabled log.Level.Info → logged log.Level.Info = true) := by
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
