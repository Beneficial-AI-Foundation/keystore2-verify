import Keystore2Verify.Specs.Defs.Enforcements

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open std.hash.random
open std.collections.hash.map
open std.sync.poison
open std.collections.hash.set
open mutex.Mutex.Insts renaming CoreDefaultDefault → mutexDefaultInst
open mutex.Mutex.Insts.CoreDefaultDefault renaming default → mutexDefault
open rwlock.RwLock.Insts.CoreDefaultDefault renaming default → rwLockDefault
open core.option.Option.Insts renaming CoreDefaultDefault → optionDefaultInst
open alloc.sync.Arc.Insts.CoreDefaultDefault renaming default → arcDefault
open HashSetTSGlobal.Insts renaming CoreDefaultDefault → hashSetDefaultInst
open RandomState.Insts renaming CoreDefaultDefault → randomStateDefaultInst
open enforcements.TokenReceiverMap.Insts.CoreDefaultDefault renaming
  default → tokenReceiverMapDefault
open enforcements.Enforcements.Insts.CoreDefaultDefault renaming default → enforcementsDefault

/-- conditional: the derived `default` returns the struct whose set of unlocked users is empty,
whose lock-state task is absent, whose map of challenges is empty with the cleanup counter 26
(as in `token_receiver_map_default`), and whose confirmation token slot is empty. `users`
observes the elements of a set of users, `unlocked`, `task`, `held` and `slot` the values in
the locks, and `target` the mutex behind the `Arc` of the slot (`store`, `storeEnts`, `tokens`
and `tokenElems` are the observations of the other value types of the shared assumptions).
Hypotheses: the assumptions about `Mutex::default` and `RwLock::default` (each conjunct states
what the container holds at one value type: an empty set, `None`), `HashMap::new`, `Mutex::new`
and `Arc::default` (the mutex behind the `Arc` holds `None`), and that the hasher seed is
available.
Intent: the doc comments of the fields (enforcements.rs:370-384): a user that is not in the set
is locked, so every user starts locked; no challenge is outstanding; the confirmation token
receiver is absent until `install_confirmation_token_receiver` (enforcements.rs:387-396) sets
it. -/
theorem enforcements_default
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
    (ents : ChallengeMap → List (utils.Challenge × enforcements.TokenReceiver))
    (hnew : Globals.HashMapNewEmptySpec utils.Challenge enforcements.TokenReceiver ents)
    (held : mutex.Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (hheld : ExternalsMore.MutexNewSpec (ChallengeMap × Std.U8) held)
    (target : alloc.sync.Arc (mutex.Mutex (Option ByteReceiver)) →
      mutex.Mutex (Option ByteReceiver))
    (slot : mutex.Mutex (Option ByteReceiver) → Option ByteReceiver)
    (harc : ExternalsMore.ArcDefaultSpec target slot)
    (hseed : ExternalsMore.HasherSeeded) :
    ∃ m rl m2 a, enforcementsDefault
      = ok { device_unlocked_set := m, lock_state_task := rl,
             op_auth_map := { map_and_cleanup_counter := m2 },
             confirmation_token_receiver := a } ∧
      users (unlocked m) = [] ∧ task rl = none ∧ ents (held m2).1 = [] ∧ (held m2).2 = 26#u8 ∧
      slot (target a) = none := by
  sorry
