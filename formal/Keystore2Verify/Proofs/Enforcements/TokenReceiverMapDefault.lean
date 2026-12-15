import Keystore2Verify.Specs.Defs.Enforcements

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

/-- **Spec theorem for `keystore2::enforcements::{impl core::default::Default for keystore2::enforcements::TokenReceiverMap}::default`**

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
  have h26 : TokenReceiverMap.CLEANUP_PERIOD + 1#u8 = ok 26#u8 := by
    unfold TokenReceiverMap.CLEANUP_PERIOD; rfl
  obtain ⟨m, hm, hheld_m⟩ := hheld.2 (chm, 26#u8)
  unfold «default»
  simp [hchm, h26, hm, hheld_m, hents]

end keystore2.enforcements.TokenReceiverMap.Insts.CoreDefaultDefault
