/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.DatabasePerboot.PerbootDB

/-!
# Regression test: `PerbootDB::default` returns an unpoisoned `RwLock`

The previous postcondition constrained only the empty token set inside `auth_tokens` and accepted
a poisoned empty lock. The strengthened postcondition requires both `RwLock::read` and
`RwLock::write` on `result.auth_tokens` to succeed with `Ok`.
-/

namespace Keystore2Verify.Tests.PerbootDbDefaultUnpoisoned
open Aeneas Aeneas.Std Result keystore2
open keystore2.std.sync.poison.rwlock
open Keystore2Verify Keystore2Verify.DatabasePerboot
open database.perboot

/-- A poisoned empty `PerbootDB` satisfied the previous `PerbootDB::default_spec` postcondition. -/
theorem old_post_accepts_poisoned_lock
    (tokens : RwLock TokenSet → TokenSet) (elems : TokenSet → List AuthTokenEntryWrap)
    (rl : RwLock TokenSet) (hempty : elems (tokens rl) = []) :
    ∃ rl', ({ auth_tokens := rl } : PerbootDB) = { auth_tokens := rl' } ∧
      elems (tokens rl') = [] :=
  ⟨rl, rfl, hempty⟩

/-- A poisoned empty `PerbootDB` is rejected by the strengthened postcondition. -/
theorem new_post_rejects_poisoned_lock
    (tokens : RwLock TokenSet → TokenSet) (elems : TokenSet → List AuthTokenEntryWrap)
    (rl : RwLock TokenSet)
    (pe : std.sync.poison.PoisonError (RwLockReadGuard TokenSet))
    (hpoison : RwLock.read rl = ok (.Err pe)) :
    ¬ (∃ rl', ({ auth_tokens := rl } : PerbootDB) = { auth_tokens := rl' } ∧
        elems (tokens rl') = [] ∧
        (∃ g, RwLock.read rl' = ok (.Ok g)) ∧
        (∃ g, RwLock.write rl' = ok (.Ok g))) := by
  rintro ⟨rl', hrl', -, ⟨g, hg⟩, -⟩
  cases hrl'
  rw [hpoison] at hg
  cases Result.ok_injective hg

/-- From the strengthened `PerbootDB::default_spec` alone, both read and write locks succeed. -/
theorem new_spec_discharges_unpoisoned_lock
    (task : RwLock (Option (alloc.sync.Arc async_task.AsyncTask)) →
      Option (alloc.sync.Arc async_task.AsyncTask))
    (tokens : RwLock TokenSet → TokenSet) (elems : TokenSet → List AuthTokenEntryWrap)
    (hrw : ExternalsMore.RwLockDefaultSpec task tokens elems)
    (hseed : ExternalsMore.HasherSeeded) :
    PerbootDB.Insts.CoreDefaultDefault.default ⦃ (result : PerbootDB) =>
      (∃ g, RwLock.read result.auth_tokens = ok (.Ok g)) ∧
      (∃ g, RwLock.write result.auth_tokens = ok (.Ok g)) ⦄ :=
  WP.spec_mono (PerbootDB.Insts.CoreDefaultDefault.default_spec task tokens elems hrw hseed)
    fun _ ⟨_, hEq, _, hread, hwrite⟩ => by
      subst hEq
      exact ⟨hread, hwrite⟩

/-- Concrete model witnessing that the unpoisoned `RwLock::default` contract and a distinct
poisoned empty lock value can coexist. -/
theorem premises_satisfiable :
    let LockM := Bool × List AuthTokenEntryWrap
    let readM : LockM → Result (core.result.Result (List AuthTokenEntryWrap) Unit) :=
      fun c => if c.1 then ok (.Err ()) else ok (.Ok c.2)
    ExternalsMore.RwLockDefaultAssumption (C := LockM) Prod.snd (fun s => s = [])
      readM readM (ok (false, [])) ∧
    (Prod.snd (true, ([] : List AuthTokenEntryWrap)) = [] ∧
      readM (true, []) = ok (.Err ())) :=
  ⟨⟨(false, []), rfl, rfl, ⟨[], rfl⟩, ⟨[], rfl⟩⟩, rfl, rfl⟩

end Keystore2Verify.Tests.PerbootDbDefaultUnpoisoned
