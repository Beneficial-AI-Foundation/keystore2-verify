/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `Enforcements::register_op_auth_receiver`

`register_op_auth_receiver` adds the token receiver of a challenge to the map of
outstanding receivers and, when the cleanup counter runs out, removes the obsolete
receivers.

Source: "keystore2/src/enforcements.rs"
-/

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open std.sync.poison
open std.sync.poison.mutex

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::Enforcements}::register_op_auth_receiver`**

boundary(TokenReceiverMap::add_receiver): `TokenReceiverMap::add_receiver` is left opaque by
extraction, so the return value `()` and the entire `AddReceiverTransition` postcondition come
directly from its contract (`AddReceiverContract obs`); the extracted `register_op_auth_receiver`
only delegates to `add_receiver`. If the lock of the map of `self.op_auth_map` is taken and its
cleanup counter is not zero, `register_op_auth_receiver` returns `()` and transitions the
mutex-protected map state according to `AddReceiverTransition`: inserting or replacing
`challenge ↦ recv`, decrementing the cleanup counter, and when the counter reaches zero
(`counter = 1`) removing obsolete entries, retaining every live entry (including `recv` when live),
and resetting the counter to `26`.
Hypotheses: the contract for opaque `TokenReceiverMap::add_receiver` (`AddReceiverContract obs`);
the outcome of the lock (a guard `g`); the counter is not zero (in keystore2 it never is, see
`AddReceiverAssumption`); `RequestCountsBounded` for the stored receivers and `recv`; and
`obs.dropsReq` (the drops of any requests released by cleanup return).
Intent: the doc comment of `register_op_auth_receiver`, enforcements.rs:735-738; the doc comment
of the map, enforcements.rs:151-157, 189-200. -/
@[step]
theorem register_op_auth_receiver_spec (obs : AddReceiverObs)
    (hadd : AddReceiverContract obs)
    (self : Enforcements) (challenge : utils.Challenge)
    (recv : TokenReceiver) (g : MutexGuard (ChallengeMap × Std.U8))
    (hlock : Mutex.lock self.op_auth_map.map_and_cleanup_counter = ok (.Ok g))
    (hcnt : (obs.before self.op_auth_map.map_and_cleanup_counter).counter ≠ 0#u8)
    (hreq : RequestCountsBounded (obs.before self.op_auth_map.map_and_cleanup_counter)
      (obs.strong self.op_auth_map challenge recv) recv)
    (hdrop : obs.dropsReq self.op_auth_map challenge recv) :
    register_op_auth_receiver self challenge recv ⦃ (result : Unit) =>
      result = () ∧
      AddReceiverTransition (obs.before self.op_auth_map.map_and_cleanup_counter)
        (obs.after self.op_auth_map challenge recv) challenge recv
        (obs.obsolete self.op_auth_map challenge recv) ⦄ := by
  obtain ⟨hres, htr⟩ := (hadd self.op_auth_map challenge recv).2.2 g hlock hcnt hreq hdrop
  unfold register_op_auth_receiver
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hres
  exact htr

end keystore2.enforcements.Enforcements
