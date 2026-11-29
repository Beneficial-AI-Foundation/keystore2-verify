import Keystore2Verify.Specs.Defs.Enforcements

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open std.collections.hash.map
open std.hash.random
open std.sync.poison.mutex
open enforcements.TokenReceiverMap.Insts.CoreDefaultDefault renaming
  default → tokenReceiverMapDefault

/-- conditional: `default` returns the map whose mutex holds an empty map of challenges and the
cleanup counter `CLEANUP_PERIOD + 1`, which is 26 (the `u8` addition cannot overflow). `ents`
observes the entries of a map of challenges and `held` the value in the mutex. Hypotheses: the
assumptions about `HashMap::new` and `Mutex::new`, and that the hasher seed is available.
Intent: the doc comment of `map_and_cleanup_counter` (enforcements.rs:150-159: the counter is
"reset to TokenReceiverMap::CLEANUP_PERIOD + 1 after each cleanup") and the `Default` impl
(enforcements.rs:162-166): no challenge is outstanding at the start. -/
theorem token_receiver_map_default
    (ents : ChallengeMap → List (utils.Challenge × enforcements.TokenReceiver))
    (hnew : Globals.HashMapNewAssumption ents
      (HashMapKVRandomStateGlobal.new utils.Challenge enforcements.TokenReceiver))
    (hseed : ExternalsMore.HasherSeeded)
    (held : Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (hheld : ExternalsMore.MutexNewSpec (ChallengeMap × Std.U8) held) :
    ∃ m, tokenReceiverMapDefault = ok { map_and_cleanup_counter := m } ∧
      ents (held m).1 = [] ∧ (held m).2 = 26#u8 := by
  sorry
