/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.Globals
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::apc::{keystore2::apc::ApcState}::new`

`ApcState::new sender` returns a state with no session, an empty rate-limiting map and the given
sender.

Source: "keystore2/src/apc.rs"
-/

namespace keystore2.apc.ApcState
open Aeneas Aeneas.Std Result
open Keystore2Verify

/-- **Spec theorem for `keystore2::apc::{keystore2::apc::ApcState}::new`**

conditional: `ApcState::new` returns a state with no session, an empty rate-limiting map, and
the given sender unchanged. `ents` observes the entries of the map. Hypotheses: the assumption
about `HashMap::default`, and that the hasher seed is available.
Intent: the body (apc.rs:166-168) and the rate limiting in `present_prompt` (apc.rs:257), which
finds no rate information for an app that has not been seen: a new state limits no app. -/
@[step]
theorem new_spec
    (confirmation_token_sender : std.sync.mpsc.Sender (alloc.vec.Vec Std.U8))
    (ents : std.collections.hash.map.HashMap utils.AppUid RateInfo std.hash.random.RandomState
      alloc.alloc.Global → List (utils.AppUid × RateInfo))
    (hdef : Globals.HashMapDefaultEmptySpec utils.AppUid RateInfo ents)
    (hseed : ExternalsMore.HasherSeeded) :
    new confirmation_token_sender ⦃ (result : ApcState) =>
      ∃ hm,
        result = { session := none, rate_limiting := hm,
                   confirmation_token_sender := confirmation_token_sender } ∧
        ents hm = [] ⦄ := by
  obtain ⟨-, hd⟩ := hdef
  obtain ⟨hm, hmk, hem⟩ := hd hseed
  unfold new
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hmk as ⟨m, hm'⟩
  subst hm'
  exact ⟨m, rfl, hem⟩

end keystore2.apc.ApcState
