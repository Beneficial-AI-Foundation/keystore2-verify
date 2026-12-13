import Keystore2Verify.Specs.Defs.Enforcements

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open alloc.sync
open std.sync.poison.mutex

/-- conditional: `timestamp` returns a new request in the state `TimeStamp m`, where the mutex `m`
holds `receiver`, and whose token slot holds `hat`. `target` observes the request behind an
`Arc`, `slot` the value in the mutex of a token slot and `held` the value in the mutex of a
receiver. Hypotheses: the assumptions about `Mutex::new` and `Arc::new`, which say what the
constructors build.
Intent: the caller `AuthInfo::finalize_create_authorization` (enforcements.rs:272), which stores
the token it has and the receiver of the timestamp request in the new request, and
`get_auth_tokens` (enforcements.rs:88-112), which reads both back. -/
theorem auth_request_timestamp (hat : AuthToken) (receiver : TsReceiver)
    (slot : Mutex (Option AuthToken) → Option AuthToken)
    (hslot : ExternalsMore.MutexNewSpec (Option AuthToken) slot)
    (held : Mutex TsReceiver → TsReceiver) (hheld : ExternalsMore.MutexNewSpec TsReceiver held)
    (target : alloc.sync.Arc enforcements.AuthRequest → enforcements.AuthRequest)
    (harc : ExternalsMore.ArcNewSpec enforcements.AuthRequest target) :
    ∃ a m, enforcements.AuthRequest.timestamp hat receiver = ok a ∧
      (target a).state = enforcements.AuthRequestState.TimeStamp m ∧ held m = receiver ∧
      slot (target a).hat = some hat := by
  sorry
