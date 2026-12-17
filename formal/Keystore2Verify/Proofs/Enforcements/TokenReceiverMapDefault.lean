/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `TokenReceiverMap::default`

The `default` of `TokenReceiverMap` holds an empty map of challenges and the cleanup
counter 26.

Source: "keystore2/src/enforcements.rs"
-/

namespace keystore2.enforcements.TokenReceiverMap.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open std.collections.hash.map
open std.hash.random
open std.sync.poison.mutex

/-- **Spec theorem for
`keystore2::enforcements::{impl core::default::Default for
keystore2::enforcements::TokenReceiverMap}::default`**

conditional: `default` returns the map whose mutex holds an empty map of challenges and the
cleanup counter `CLEANUP_PERIOD + 1`, which is 26 (the `u8` addition cannot overflow). `ents`
observes the entries of a map of challenges and `held` the value in the mutex. Hypotheses: the
assumptions about `HashMap::new` and `Mutex::new`, and that the hasher seed is available.
Intent: the doc comment of `map_and_cleanup_counter` (enforcements.rs:150-159: the counter is
"reset to TokenReceiverMap::CLEANUP_PERIOD + 1 after each cleanup") and the `Default` impl
(enforcements.rs:162-166): no challenge is outstanding at the start. -/
@[step]
theorem default_spec
    (ents : ChallengeMap → List (utils.Challenge × TokenReceiver))
    (hnew : Globals.HashMapNewEmptySpec utils.Challenge TokenReceiver ents)
    (hseed : ExternalsMore.HasherSeeded)
    (held : Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (hheld : ExternalsMore.MutexNewSpec (ChallengeMap × Std.U8) held) :
    «default» ⦃ (result : TokenReceiverMap) =>
      ∃ m, result = { map_and_cleanup_counter := m } ∧
        ents (held m).1 = [] ∧ (held m).2 = 26#u8 ⦄ := by
  obtain ⟨chm, hchm, hents⟩ := hnew.2 hseed
  unfold «default» TokenReceiverMap.CLEANUP_PERIOD
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hchm as ⟨m0, hm0⟩
  subst hm0
  step*

end keystore2.enforcements.TokenReceiverMap.Insts.CoreDefaultDefault
