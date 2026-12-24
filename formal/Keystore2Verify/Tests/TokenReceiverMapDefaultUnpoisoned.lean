/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Enforcements.TokenReceiverMapDefault

/-!
# Regression test: `TokenReceiverMap::default` returns an unpoisoned `Mutex`

The previous postcondition constrained only the empty challenge map and counter 26 inside
`map_and_cleanup_counter`, accepting a poisoned mutex. The strengthened postcondition requires
`Mutex::lock` on the returned mutex to succeed with `Ok`.
-/

namespace Keystore2Verify.Tests.TokenReceiverMapDefaultUnpoisoned
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Enforcements
open std.sync.poison.mutex
open enforcements

/-- A poisoned empty `TokenReceiverMap` with counter 26 satisfied the previous postcondition. -/
theorem old_post_accepts_poisoned_mutex
    (ents : ChallengeMap → List (utils.Challenge × TokenReceiver))
    (held : Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (m : Mutex (ChallengeMap × Std.U8))
    (hempty : ents (held m).1 = []) (h26 : (held m).2 = 26#u8) :
    ∃ m', ({ map_and_cleanup_counter := m } : TokenReceiverMap) =
        { map_and_cleanup_counter := m' } ∧
      ents (held m').1 = [] ∧ (held m').2 = 26#u8 :=
  ⟨m, rfl, hempty, h26⟩

/-- A poisoned `TokenReceiverMap` is rejected by the strengthened postcondition. -/
theorem new_post_rejects_poisoned_mutex
    (ents : ChallengeMap → List (utils.Challenge × TokenReceiver))
    (held : Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (m : Mutex (ChallengeMap × Std.U8))
    (pe : std.sync.poison.PoisonError (MutexGuard (ChallengeMap × Std.U8)))
    (hpoison : Mutex.lock m = ok (.Err pe)) :
    ¬ (∃ m', ({ map_and_cleanup_counter := m } : TokenReceiverMap) =
          { map_and_cleanup_counter := m' } ∧
        ents (held m').1 = [] ∧ (held m').2 = 26#u8 ∧
        ∃ g, Mutex.lock m' = ok (.Ok g)) := by
  rintro ⟨m', hm', -, -, g, hg⟩
  cases hm'
  rw [hpoison] at hg
  cases Result.ok_injective hg

/-- From the strengthened `TokenReceiverMap::default_spec` alone, locking the mutex succeeds. -/
theorem new_spec_discharges_unpoisoned_mutex
    (ents : ChallengeMap → List (utils.Challenge × TokenReceiver))
    (hnew : Globals.HashMapNewEmptySpec utils.Challenge TokenReceiver ents)
    (hseed : ExternalsMore.HasherSeeded)
    (held : Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (hheld : ExternalsMore.MutexNewSpec (ChallengeMap × Std.U8) held) :
    TokenReceiverMap.Insts.CoreDefaultDefault.default ⦃ (result : TokenReceiverMap) =>
      ∃ g, Mutex.lock result.map_and_cleanup_counter = ok (.Ok g) ⦄ :=
  WP.spec_mono
    (TokenReceiverMap.Insts.CoreDefaultDefault.default_spec ents hnew hseed held hheld)
    fun _ ⟨_, hEq, _, _, hunp⟩ => by
      subst hEq
      exact hunp

/-- Concrete model witnessing that the unpoisoned `Mutex::new` contract, empty-map contract, and
a distinct poisoned mutex value can coexist. -/
theorem premises_satisfiable :
    let Entry := utils.Challenge × TokenReceiver
    let LockM := Bool × (List Entry × Std.U8)
    let lockM : LockM → Result (core.result.Result (List Entry × Std.U8) Unit) :=
      fun c => if c.1 then ok (.Err ()) else ok (.Ok c.2)
    ExternalsMore.EmptyCollectionAssumption (fun s : List Entry => s = []) (ok ([] : List Entry)) ∧
    Function.Surjective (Prod.snd : LockM → List Entry × Std.U8) ∧
    ExternalsMore.LockNewAssumption (C := LockM) Prod.snd lockM (fun v => ok (false, v)) ∧
    ((Prod.snd (true, (([] : List Entry), 26#u8))).1 = [] ∧
      (Prod.snd (true, (([] : List Entry), 26#u8))).2 = 26#u8 ∧
      lockM (true, (([] : List Entry), 26#u8)) = ok (.Err ())) :=
  ⟨fun _ => ⟨[], rfl, rfl⟩, fun v => ⟨(false, v), rfl⟩,
    fun v => ⟨(false, v), rfl, rfl, v, rfl⟩, rfl, rfl, rfl⟩

end Keystore2Verify.Tests.TokenReceiverMapDefaultUnpoisoned
