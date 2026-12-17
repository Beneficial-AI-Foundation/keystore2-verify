/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.Enforcements.TokenReceiverMapDefault

/-!
# Spec theorem for `Enforcements::default`

The derived `default` of `Enforcements` starts with no unlocked user, no lock state task,
no outstanding challenge and no confirmation token receiver.

Source: "keystore2/src/enforcements.rs"
-/

namespace keystore2.enforcements.Enforcements.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open std.hash.random
open std.collections.hash.map
open std.sync.poison
open std.collections.hash.set

/-- **Spec theorem for
`keystore2::enforcements::{impl core::default::Default for
keystore2::enforcements::Enforcements}::default`**

conditional: the derived `default` returns the struct whose set of unlocked users is empty,
whose lock-state task is absent, whose map of challenges is empty with the cleanup counter 26
(as in `TokenReceiverMap.Insts.CoreDefaultDefault.default_spec`), and whose confirmation token
slot is empty. `users` observes the elements of a set of users, `unlocked`, `task`, `held` and
`slot` the values in the locks, and `target` the mutex behind the `Arc` of the slot (`store`,
`storeEnts`, `tokens` and `tokenElems` are the observations of the other value types of the
shared assumptions).
Hypotheses: the assumptions about `Mutex::default` and `RwLock::default` (each conjunct states
what the container holds at one value type: an empty set, `None`), `HashMap::new`, `Mutex::new`
and `Arc::default` (the mutex behind the `Arc` holds `None`), and that the hasher seed is
available.
Intent: the doc comments of the fields (enforcements.rs:370-384): a user that is not in the set
is locked, so every user starts locked; no challenge is outstanding; the confirmation token
receiver is absent until `install_confirmation_token_receiver` (enforcements.rs:387-396) sets
it. -/
@[step]
theorem default_spec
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
    «default» ⦃ (result : Enforcements) =>
      ∃ m rl m2 a,
        result = { device_unlocked_set := m, lock_state_task := rl,
                   op_auth_map := { map_and_cleanup_counter := m2 },
                   confirmation_token_receiver := a } ∧
        users (unlocked m) = [] ∧ task rl = none ∧ ents (held m2).1 = [] ∧
        (held m2).2 = 26#u8 ∧ slot (target a) = none ⦄ := by
  obtain ⟨m, hm, husers⟩ := hmutex.1 hseed
  obtain ⟨rl, hrl, htask⟩ := hrw.1
  obtain ⟨a, ha, hslot_a⟩ := harc
  unfold «default»
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hm as ⟨m', hm'⟩
  subst hm'
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hrl as ⟨rl', hrl'⟩
  subst hrl'
  step with TokenReceiverMap.Insts.CoreDefaultDefault.default_spec ents hnew hseed held hheld
    as ⟨trm, m2, htrm, hents, h26⟩
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr ha as ⟨a', ha'⟩
  subst ha'
  exact ⟨m', rl', m2, a', by rw [htrm], husers, htask, hents, h26, hslot_a⟩

end keystore2.enforcements.Enforcements.Insts.CoreDefaultDefault
