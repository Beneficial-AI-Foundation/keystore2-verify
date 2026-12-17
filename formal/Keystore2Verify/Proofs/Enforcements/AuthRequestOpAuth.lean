/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `AuthRequest::op_auth`

`op_auth` builds a request in the state `OpAuth` whose token slot is empty.

Source: "keystore2/src/enforcements.rs"
-/

namespace keystore2.enforcements.AuthRequest
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open alloc.sync
open std.sync.poison.mutex

/-- **Spec theorem for `keystore2::enforcements::{keystore2::enforcements::AuthRequest}::op_auth`**

conditional: `op_auth` returns a new request in the state `OpAuth` whose token slot is empty.
`target` observes the request behind an `Arc`, and `slot` the value in the mutex of a token
slot. Hypotheses: the assumptions about `Mutex::new` and `Arc::new`, which say what the two
constructors build.
Intent: the doc comment of the field `hat` (enforcements.rs:65, "This need to be set to Some to
fulfill an AuthRequestState::OpAuth") and `add_auth_token` (enforcements.rs:84-86), which fills
the slot later: an `OpAuth` request starts with no token. -/
@[step]
theorem op_auth_spec
    (slot : Mutex (Option AuthToken) → Option AuthToken)
    (hslot : ExternalsMore.MutexNewSpec (Option AuthToken) slot)
    (target : alloc.sync.Arc AuthRequest → AuthRequest)
    (harc : ExternalsMore.ArcNewSpec AuthRequest target) :
    op_auth ⦃ (result : alloc.sync.Arc AuthRequest) =>
      (target result).state = AuthRequestState.OpAuth ∧
      slot (target result).hat = none ⦄ := by
  unfold op_auth
  step*

end keystore2.enforcements.AuthRequest
