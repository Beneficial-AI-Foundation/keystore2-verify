import Keystore2Verify.Specs.Defs.Enforcements

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open std.sync.mpsc
open Keystore2Verify.Externals

/-- boundary(Sender::send): if the send on the channel succeeds, `timestamp_token_request` returns
`()`. The value sent is `r`, the outcome of `get_timestamp_token` for `challenge` (a timestamp
token or the error of the secure clock), on the channel `sender`, once; that the receiver of the
`AuthRequest` gets it is an effect on the channel that the model does not represent. In the Rust
source this path does not log. Hypotheses: the outcome of `get_timestamp_token` (it returns `r`)
and of `Sender::send` of `r` (it returns `Ok`).
Intent: enforcements.rs:242-246; the receiver at enforcements.rs:97-107 waits for this value. -/
theorem timestamp_token_request_sent (challenge : utils.Challenge)
    (sender : Sender (TsResult))
    (r : TsResult)
    (hget : enforcements.get_timestamp_token challenge = ok r)
    (hsend : Sender.send sender r = ok (.Ok ())) :
    enforcements.timestamp_token_request challenge sender = ok () := by
  sorry

/-- boundary(Sender::send): if the receiver has hung up, `timestamp_token_request` returns `()`. The
value `r` is sent once on `sender` and the send reports the hung-up receiver; the value is then
dropped. In the Rust source this path logs at the `info` level if that level is enabled (the text
of the message is not specified, idealisation I6). The result is `()` at every
logging level. Hypotheses: the outcomes of
`get_timestamp_token` (it returns `r`) and of `Sender::send` of `r` (it returns `Err e`); the shared
assumptions about the logging calls (`LogLevelPartialCmpSpec`, `LogMaxLevelSpec`, `LogLocSpec`,
`LogPrivateApiLogSpec`).
Intent: enforcements.rs:243-245 (a hung-up receiver is not an error of the worker). -/
theorem timestamp_token_request_hung_up (challenge : utils.Challenge)
    (hcmp : LogLevelPartialCmpSpec) (hmax : LogMaxLevelSpec) (hloc : LogLocSpec)
    (hlog : LogPrivateApiLogSpec)
    (sender : Sender (TsResult))
    (r : TsResult)
    (e : SendError (TsResult))
    (hget : enforcements.get_timestamp_token challenge = ok r)
    (hsend : Sender.send sender r = ok (.Err e)) :
    enforcements.timestamp_token_request challenge sender = ok () := by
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
