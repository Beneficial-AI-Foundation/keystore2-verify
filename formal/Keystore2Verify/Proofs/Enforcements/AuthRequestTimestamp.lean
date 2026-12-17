/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `AuthRequest::timestamp`

`timestamp` builds a request in the state `TimeStamp` that holds the receiver of the
timestamp request, with a token slot that holds the given token.

Source: "keystore2/src/enforcements.rs"
-/

namespace keystore2.enforcements.AuthRequest
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open alloc.sync
open std.sync.poison.mutex

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::AuthRequest}::timestamp`**

conditional: `timestamp` returns a new request in the state `TimeStamp m`, where the mutex `m`
holds `receiver`, and whose token slot holds `hat`. `target` observes the request behind an
`Arc`, `slot` the value in the mutex of a token slot and `held` the value in the mutex of a
receiver. Hypotheses: the assumptions about `Mutex::new` and `Arc::new`, which say what the
constructors build.
Intent: the caller `AuthInfo::finalize_create_authorization` (enforcements.rs:272), which stores
the token it has and the receiver of the timestamp request in the new request, and
`get_auth_tokens` (enforcements.rs:88-112), which reads both back. -/
@[step]
theorem timestamp_spec (hat : AuthToken) (receiver : TsReceiver)
    (slot : Mutex (Option AuthToken) → Option AuthToken)
    (hslot : ExternalsMore.MutexNewSpec (Option AuthToken) slot)
    (held : Mutex TsReceiver → TsReceiver) (hheld : ExternalsMore.MutexNewSpec TsReceiver held)
    (target : alloc.sync.Arc AuthRequest → AuthRequest)
    (harc : ExternalsMore.ArcNewSpec AuthRequest target) :
    timestamp hat receiver ⦃ (result : alloc.sync.Arc AuthRequest) =>
      ∃ m, (target result).state = AuthRequestState.TimeStamp m ∧
        held m = receiver ∧ slot (target result).hat = some hat ⦄ := by
  unfold timestamp
  step*

end keystore2.enforcements.AuthRequest
