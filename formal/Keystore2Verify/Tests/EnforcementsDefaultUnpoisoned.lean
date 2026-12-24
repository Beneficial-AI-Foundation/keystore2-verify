/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Enforcements.EnforcementsDefault

/-!
# Regression test: `Enforcements::default` returns unpoisoned locks in all four fields

The previous postcondition constrained only the observed contents of the four lock-bearing fields
of `Enforcements` (`device_unlocked_set`, `lock_state_task`, `op_auth_map`, and
`confirmation_token_receiver`) and accepted poisoned locks. The strengthened postcondition requires
every one of those four locks to be unpoisoned.
-/

namespace Keystore2Verify.Tests.EnforcementsDefaultUnpoisoned
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Enforcements
open std.sync.poison
open enforcements

/-- A value with empty observed contents satisfied the previous `Enforcements::default_spec`
postcondition even when its lock fields were poisoned. -/
theorem old_post_accepts_poisoned_fields
    (unlocked : mutex.Mutex UserSet → UserSet) (users : UserSet → List utils.AndroidUserId)
    (task : rwlock.RwLock (Option (alloc.sync.Arc async_task.AsyncTask)) →
      Option (alloc.sync.Arc async_task.AsyncTask))
    (ents : ChallengeMap → List (utils.Challenge × TokenReceiver))
    (held : mutex.Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (target : alloc.sync.Arc (mutex.Mutex (Option ByteReceiver)) →
      mutex.Mutex (Option ByteReceiver))
    (slot : mutex.Mutex (Option ByteReceiver) → Option ByteReceiver)
    (m : mutex.Mutex UserSet)
    (rl : rwlock.RwLock (Option (alloc.sync.Arc async_task.AsyncTask)))
    (m2 : mutex.Mutex (ChallengeMap × Std.U8))
    (a : alloc.sync.Arc (mutex.Mutex (Option ByteReceiver)))
    (hu : users (unlocked m) = []) (ht : task rl = none)
    (he : ents (held m2).1 = []) (h26 : (held m2).2 = 26#u8) (hs : slot (target a) = none) :
    ∃ m' rl' m2' a',
      ({ device_unlocked_set := m, lock_state_task := rl,
         op_auth_map := { map_and_cleanup_counter := m2 },
         confirmation_token_receiver := a } : Enforcements) =
        { device_unlocked_set := m', lock_state_task := rl',
          op_auth_map := { map_and_cleanup_counter := m2' },
          confirmation_token_receiver := a' } ∧
      users (unlocked m') = [] ∧ task rl' = none ∧ ents (held m2').1 = [] ∧
      (held m2').2 = 26#u8 ∧ slot (target a') = none :=
  ⟨m, rl, m2, a, rfl, hu, ht, he, h26, hs⟩

/-- A poisoned `device_unlocked_set` mutex is rejected by the strengthened postcondition. -/
theorem new_post_rejects_poisoned_field
    (unlocked : mutex.Mutex UserSet → UserSet) (users : UserSet → List utils.AndroidUserId)
    (task : rwlock.RwLock (Option (alloc.sync.Arc async_task.AsyncTask)) →
      Option (alloc.sync.Arc async_task.AsyncTask))
    (ents : ChallengeMap → List (utils.Challenge × TokenReceiver))
    (held : mutex.Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (target : alloc.sync.Arc (mutex.Mutex (Option ByteReceiver)) →
      mutex.Mutex (Option ByteReceiver))
    (slot : mutex.Mutex (Option ByteReceiver) → Option ByteReceiver)
    (m : mutex.Mutex UserSet)
    (rl : rwlock.RwLock (Option (alloc.sync.Arc async_task.AsyncTask)))
    (m2 : mutex.Mutex (ChallengeMap × Std.U8))
    (a : alloc.sync.Arc (mutex.Mutex (Option ByteReceiver)))
    (pe : PoisonError (mutex.MutexGuard UserSet))
    (hpoison : mutex.Mutex.lock m = ok (.Err pe)) :
    ¬ (∃ m' rl' m2' a',
        ({ device_unlocked_set := m, lock_state_task := rl,
           op_auth_map := { map_and_cleanup_counter := m2 },
           confirmation_token_receiver := a } : Enforcements) =
          { device_unlocked_set := m', lock_state_task := rl',
            op_auth_map := { map_and_cleanup_counter := m2' },
            confirmation_token_receiver := a' } ∧
        users (unlocked m') = [] ∧
        (∃ g, mutex.Mutex.lock m' = ok (.Ok g)) ∧
        task rl' = none ∧
        (∃ g, rwlock.RwLock.read rl' = ok (.Ok g)) ∧
        (∃ g, rwlock.RwLock.write rl' = ok (.Ok g)) ∧
        ents (held m2').1 = [] ∧ (held m2').2 = 26#u8 ∧
        (∃ g, mutex.Mutex.lock m2' = ok (.Ok g)) ∧
        slot (target a') = none ∧
        (∃ g, mutex.Mutex.lock (target a') = ok (.Ok g))) := by
  rintro ⟨m', rl', m2', a', hEq, -, ⟨g, hg⟩, -⟩
  cases hEq
  rw [hpoison] at hg
  cases Result.ok_injective hg

/-- From the strengthened `Enforcements::default_spec` alone, all four lock fields are
unpoisoned. -/
theorem new_spec_discharges_all_four_locks
    (unlocked : mutex.Mutex UserSet → UserSet) (users : UserSet → List utils.AndroidUserId)
    (store : mutex.Mutex ExternalsMore.AtomStoreMap → ExternalsMore.AtomStoreMap)
    (storeEnts : ExternalsMore.AtomStoreMap →
      List (android_security_metrics.aidl.android.security.metrics.AtomID.AtomID ×
        ExternalsMore.AtomCountMap))
    (hmutex : ExternalsMore.MutexDefaultSpec unlocked users store storeEnts)
    (task : rwlock.RwLock (Option (alloc.sync.Arc async_task.AsyncTask)) →
      Option (alloc.sync.Arc async_task.AsyncTask))
    (tokens : rwlock.RwLock ExternalsMore.AuthTokenSet → ExternalsMore.AuthTokenSet)
    (tokenElems : ExternalsMore.AuthTokenSet → List database.perboot.AuthTokenEntryWrap)
    (hrw : ExternalsMore.RwLockDefaultSpec task tokens tokenElems)
    (ents : ChallengeMap → List (utils.Challenge × TokenReceiver))
    (hnew : Globals.HashMapNewEmptySpec utils.Challenge TokenReceiver ents)
    (held : mutex.Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (hheld : ExternalsMore.MutexNewSpec (ChallengeMap × Std.U8) held)
    (target : alloc.sync.Arc (mutex.Mutex (Option ByteReceiver)) →
      mutex.Mutex (Option ByteReceiver))
    (slot : mutex.Mutex (Option ByteReceiver) → Option ByteReceiver)
    (harc : ExternalsMore.ArcDefaultSpec target slot)
    (hseed : ExternalsMore.HasherSeeded) :
    Enforcements.Insts.CoreDefaultDefault.default ⦃ (result : Enforcements) =>
      (∃ g, mutex.Mutex.lock result.device_unlocked_set = ok (.Ok g)) ∧
      (∃ g, rwlock.RwLock.read result.lock_state_task = ok (.Ok g)) ∧
      (∃ g, rwlock.RwLock.write result.lock_state_task = ok (.Ok g)) ∧
      (∃ g, mutex.Mutex.lock result.op_auth_map.map_and_cleanup_counter = ok (.Ok g)) ∧
      (∃ g, mutex.Mutex.lock (target result.confirmation_token_receiver) = ok (.Ok g)) ⦄ :=
  WP.spec_mono
    (Enforcements.Insts.CoreDefaultDefault.default_spec unlocked users store storeEnts hmutex
      task tokens tokenElems hrw ents hnew held hheld target slot harc hseed)
    fun _ ⟨_, _, _, _, hEq, _, hm, _, hrlr, hrlw, _, _, hm2, _, ha⟩ => by
      subst hEq
      exact ⟨hm, hrlr, hrlw, hm2, ha⟩

/-- Concrete model witnessing that all four unpoisoned lock-constructor contracts and a distinct
poisoned mutex value can coexist. -/
theorem premises_satisfiable :
    let lockM : ∀ {T : Type}, Bool × T → Result (core.result.Result T Unit) :=
      fun c => if c.1 then ok (.Err ()) else ok (.Ok c.2)
    ExternalsMore.MutexDefaultAssumption (C := Bool × List utils.AndroidUserId)
      Prod.snd (fun s => s = []) lockM (ok (false, [])) ∧
    ExternalsMore.RwLockDefaultAssumption (C := Bool × Option Unit)
      Prod.snd (fun o => o = none) lockM lockM (ok (false, none)) ∧
    ExternalsMore.LockNewAssumption (C := Bool × (List Unit × Std.U8))
      Prod.snd lockM (fun v => ok (false, v)) ∧
    ExternalsMore.ArcMutexDefaultAssumption (M := Bool × Option Unit) (A := Bool × Option Unit)
      id Prod.snd (fun o => o = none) lockM (ok (false, none)) ∧
    lockM (true, ([] : List utils.AndroidUserId)) = ok (.Err ()) :=
  ⟨⟨(false, []), rfl, rfl, [], rfl⟩,
    ⟨(false, none), rfl, rfl, ⟨none, rfl⟩, ⟨none, rfl⟩⟩,
    fun v => ⟨(false, v), rfl, rfl, v, rfl⟩,
    ⟨(false, none), rfl, rfl, none, rfl⟩, rfl⟩

end Keystore2Verify.Tests.EnforcementsDefaultUnpoisoned
