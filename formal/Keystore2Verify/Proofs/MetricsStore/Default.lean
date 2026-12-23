/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.MetricsStore
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `keystore2::metrics_store::MetricsStore::default`

The derived `Default` of `MetricsStore` makes a store whose unpoisoned mutex holds an empty map
from atom numbers to the counts of atom objects.

Source: "keystore2/src/metrics_store.rs"
-/

namespace keystore2.metrics_store.MetricsStore.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.MetricsStore
open keystore2.std.sync.poison.mutex

/-- **Spec theorem for `keystore2::metrics_store::{impl core::default::Default for
keystore2::metrics_store::MetricsStore}::default`**

conditional: the derived `default` of `MetricsStore` returns the store whose mutex holds an
empty map of maps and is unpoisoned (`Mutex::lock` succeeds with `Ok`). `ents` observes the
entries of the outer map and `held` the value in the mutex (`users` and `userElems` are the
observations of the other value type of the shared assumption). Hypotheses: the assumption about
`Mutex::default`, whose conjunct at this map type says that the mutex holds an empty map and is
unpoisoned when the hasher seed is available, and that the hasher seed is available.
Intent: the doc comment of `MetricsStore` (metrics_store.rs:84-93): the store counts the atoms
inserted into it, so a new store holds no atom. -/
@[step]
theorem default_spec
    (users : Mutex ExternalsMore.UserIdSet → ExternalsMore.UserIdSet)
    (userElems : ExternalsMore.UserIdSet → List utils.AndroidUserId)
    (held : Mutex AtomStore → AtomStore) (ents : AtomStore → List (Std.I32 × AtomMap))
    (hheld : ExternalsMore.MutexDefaultSpec users userElems held ents)
    (hseed : ExternalsMore.HasherSeeded) :
    default ⦃ (result : metrics_store.MetricsStore) =>
      ∃ m, result = { metrics_store := m } ∧ ents (held m) = [] ∧
        ∃ g, Mutex.lock m = ok (.Ok g) ⦄ := by
  obtain ⟨m, hm, hents, hunp⟩ := hheld.2 hseed
  unfold default
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hm as ⟨m', hm'⟩
  subst hm'
  exact ⟨m', rfl, hents, hunp⟩

end keystore2.metrics_store.MetricsStore.Insts.CoreDefaultDefault
