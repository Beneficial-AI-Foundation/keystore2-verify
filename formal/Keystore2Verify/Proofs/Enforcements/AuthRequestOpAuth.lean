import Keystore2Verify.Specs.Defs.Enforcements

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open alloc.sync
open std.sync.poison.mutex

/-- conditional: `op_auth` returns a new request in the state `OpAuth` whose token slot is empty.
`target` observes the request behind an `Arc`, and `slot` the value in the mutex of a token
slot. Hypotheses: the assumptions about `Mutex::new` and `Arc::new`, which say what the two
constructors build.
Intent: the doc comment of the field `hat` (enforcements.rs:65, "This need to be set to Some to
fulfill an AuthRequestState::OpAuth") and `add_auth_token` (enforcements.rs:84-86), which fills
the slot later: an `OpAuth` request starts with no token. -/
theorem auth_request_op_auth
    (slot : Mutex (Option AuthToken) → Option AuthToken)
    (hslot : ExternalsMore.MutexNewSpec (Option AuthToken) slot)
    (target : alloc.sync.Arc enforcements.AuthRequest → enforcements.AuthRequest)
    (harc : ExternalsMore.ArcNewSpec enforcements.AuthRequest target) :
    ∃ a, enforcements.AuthRequest.op_auth = ok a ∧
      (target a).state = enforcements.AuthRequestState.OpAuth ∧ slot (target a).hat = none := by
  sorry
