/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.MetricsStore.Default

/-!
# Regression test: `MetricsStore::default` returns an unpoisoned `Mutex`

The previous postcondition constrained only the empty atom-store map inside `metrics_store` and
accepted a poisoned empty mutex, so callers such as `MetricsStore::get_atoms` could not discharge
their unpoisoned-lock premise. The strengthened postcondition requires `Mutex::lock` on
`result.metrics_store` to succeed with `Ok`.
-/

namespace Keystore2Verify.Tests.MetricsStoreDefaultUnpoisoned
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.MetricsStore
open keystore2.std.sync.poison.mutex

/-- A poisoned empty `MetricsStore` satisfied the previous postcondition while failing the
caller-level unpoisoned-lock requirement. -/
theorem old_post_accepts_poisoned_and_fails_caller
    (held : Mutex AtomStore → AtomStore) (ents : AtomStore → List (Std.I32 × AtomMap))
    (m : Mutex AtomStore)
    (pe : std.sync.poison.PoisonError (MutexGuard AtomStore))
    (hempty : ents (held m) = []) (hpoison : Mutex.lock m = ok (.Err pe)) :
    (∃ m', ({ metrics_store := m } : metrics_store.MetricsStore) = { metrics_store := m' } ∧
      ents (held m') = []) ∧
    ¬ (∃ g, Mutex.lock
      ({ metrics_store := m } : metrics_store.MetricsStore).metrics_store = ok (.Ok g)) := by
  refine ⟨⟨m, rfl, hempty⟩, ?_⟩
  rintro ⟨g, hg⟩
  rw [hpoison] at hg
  cases Result.ok_injective hg

/-- A poisoned empty `MetricsStore` is rejected by the strengthened postcondition. -/
theorem new_post_rejects_poisoned_mutex
    (held : Mutex AtomStore → AtomStore) (ents : AtomStore → List (Std.I32 × AtomMap))
    (m : Mutex AtomStore)
    (pe : std.sync.poison.PoisonError (MutexGuard AtomStore))
    (hpoison : Mutex.lock m = ok (.Err pe)) :
    ¬ (∃ m', ({ metrics_store := m } : metrics_store.MetricsStore) = { metrics_store := m' } ∧
        ents (held m') = [] ∧ ∃ g, Mutex.lock m' = ok (.Ok g)) := by
  rintro ⟨m', hm', -, g, hg⟩
  cases hm'
  rw [hpoison] at hg
  cases Result.ok_injective hg

/-- From the strengthened `MetricsStore::default_spec` alone, locking the store succeeds. -/
theorem new_spec_discharges_caller_lock
    (users : Mutex ExternalsMore.UserIdSet → ExternalsMore.UserIdSet)
    (userElems : ExternalsMore.UserIdSet → List utils.AndroidUserId)
    (held : Mutex AtomStore → AtomStore) (ents : AtomStore → List (Std.I32 × AtomMap))
    (hheld : ExternalsMore.MutexDefaultSpec users userElems held ents)
    (hseed : ExternalsMore.HasherSeeded) :
    metrics_store.MetricsStore.Insts.CoreDefaultDefault.default
      ⦃ (result : metrics_store.MetricsStore) =>
        ∃ g, Mutex.lock result.metrics_store = ok (.Ok g) ⦄ :=
  WP.spec_mono
    (metrics_store.MetricsStore.Insts.CoreDefaultDefault.default_spec users userElems held ents
      hheld hseed)
    fun _ ⟨_, hEq, _, hunp⟩ => by
      subst hEq
      exact hunp

/-- Concrete model witnessing that the unpoisoned `Mutex::default` contract and a distinct
poisoned empty mutex value can coexist. -/
theorem premises_satisfiable :
    let LockM := Bool × List (Std.I32 × AtomMap)
    let lockM : LockM → Result (core.result.Result (List (Std.I32 × AtomMap)) Unit) :=
      fun c => if c.1 then ok (.Err ()) else ok (.Ok c.2)
    ExternalsMore.MutexDefaultAssumption (C := LockM) Prod.snd (fun m => m = [])
      lockM (ok (false, [])) ∧
    (Prod.snd (true, ([] : List (Std.I32 × AtomMap))) = [] ∧
      lockM (true, []) = ok (.Err ())) :=
  ⟨⟨(false, []), rfl, rfl, [], rfl⟩, rfl, rfl⟩

end Keystore2Verify.Tests.MetricsStoreDefaultUnpoisoned
