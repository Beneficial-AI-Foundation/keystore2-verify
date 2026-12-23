/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Service.CountNumEntries

/-!
# Regression test for `KeystoreService::count_num_entries` dual-`Ok` closure coverage

Verifies at a concrete dual-`Ok` namespace (`Domain::APP`, namespace `10001`, two distinct
aliases `["a", "b"]`):
1. The previous `CountKeyEntriesAssumption` and error-only closure `call_once_spec` left dual-`Ok`
   runs uncovered (`¬ OldClosurePre`) and allowed `.Err` when both phases succeeded.
2. The strengthened `CountKeyEntriesAssumption` and unified `call_once_spec` reject `.Err` on
   dual-`Ok` and force `call_once` to return `.Ok 2#i32`.
-/

namespace Keystore2Verify.Tests.ServiceCountNumEntriesDualOk
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.Service
open Keystore2Verify.Permission (domainApp)
open android_system_keystore2.aidl.android.system.keystore2
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut
open service.KeystoreService.count_num_entries.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultI32Error → countClosure

private def legOk :
    database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error) :=
  fun _ _ _ => some (.Ok ())

private def dbCountOk :
    database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error) :=
  fun _ _ _ => some (.Ok ())

private def entsAB : database.KeystoreDB → Domain.Domain → Std.I64 → List String :=
  fun _ d ns => if d = domainApp ∧ ns = 10001#i64 then ["a", "b"] else []

/-- The previous `count_num_entries` closure precondition required a `PhaseErr` witness. -/
private def OldClosurePre (kd : database.KeystoreDB) : Prop :=
  ∃ e : anyhow.Error, PhaseErr (legOk kd domainApp 10001#i64) (dbCountOk kd domainApp 10001#i64) e

/-- The previous postcondition allowed `.Err` when both phases returned `Ok`. -/
private def OldDualOkPost (kd : database.KeystoreDB)
    (res : core.result.Result Std.I32 anyhow.Error) : Prop :=
  (∀ n, res = .Ok n → ((entsAB kd domainApp 10001#i64).dedup.length : Int) ≤ Std.I32.max →
    n.val = (entsAB kd domainApp 10001#i64).dedup.length) ∧
  (∀ e, PhaseErr (legOk kd domainApp 10001#i64) (dbCountOk kd domainApp 10001#i64) e →
    ∃ e', res = .Err e')

/-- The strengthened postcondition forces `.Ok n` with `n.val = 2` on dual-`Ok`. -/
private def NewDualOkPost (kd : database.KeystoreDB)
    (res : core.result.Result Std.I32 anyhow.Error) : Prop :=
  legOk kd domainApp 10001#i64 = some (.Ok ()) →
  dbCountOk kd domainApp 10001#i64 = some (.Ok ()) →
  ∃ n, res = .Ok n ∧
    (((entsAB kd domainApp 10001#i64).dedup.length : Int) ≤ Std.I32.max →
      n.val = (entsAB kd domainApp 10001#i64).dedup.length)

/-- Against the previous statement: dual-`Ok` has no `PhaseErr` witness and `.Err` satisfies
`OldDualOkPost`. -/
theorem old_allows_err_and_misses_dual_ok (kd : database.KeystoreDB) (eBad : anyhow.Error) :
    ¬ OldClosurePre kd ∧ OldDualOkPost kd (.Err eBad) := by
  refine ⟨?_, ⟨(fun _ h _ => by cases h), fun e herr => ?_⟩⟩
  · rintro ⟨e, h | ⟨_, h⟩⟩ <;> simp only [legOk, dbCountOk] at h <;> cases h
  · rcases herr with h | ⟨_, h⟩ <;> simp only [legOk, dbCountOk] at h <;> cases h

/-- Against the strengthened statement: `.Err` is rejected on dual-`Ok`, and `call_once_spec`
directly yields `.Ok 2#i32`. -/
theorem new_forces_ok_count_on_dual_ok
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (hcount : CountKeyEntriesContract walks root legOk dbCountOk entsAB)
    (db : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut db = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result Std.I32 anyhow.Error) (kd' : database.KeystoreDB)
    (hcall : utils.count_key_entries kd domainApp 10001#i64 = ok (r, kd'))
    (eBad : anyhow.Error) :
    ¬ NewDualOkPost kd (.Err eBad) ∧
    countClosure.call_once (domainApp, 10001#i64) db ⦃ fun res => res = .Ok 2#i32 ⦄ := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨_, hok, _⟩ := h rfl rfl
    exact nomatch hok
  · exact WP.spec_mono
      (countClosure.call_once_spec walks root legOk dbCountOk entsAB hcount domainApp 10001#i64 db
        rm back kd f1 f2 hb hd r kd' hcall)
      (fun _ h => by
        obtain ⟨n, hok, hval⟩ := h.2.2.2 rfl rfl
        have hlen : (entsAB kd domainApp 10001#i64).dedup.length = 2 := by
          simp only [entsAB, and_self, ↓reduceIte]
          decide
        have hn : n.val = 2 := by
          rw [hval (by rw [hlen]; scalar_tac), hlen]
          rfl
        have heq : n = 2#i32 := Std.IScalar.eq_of_val_eq (by rw [hn]; decide)
        rw [hok, heq])

/-- Public-safe consistency witness for `CountKeyEntriesAssumption` on the dual-`Ok` case. -/
theorem premises_consistent (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (kd : database.KeystoreDB) :
    ∃ (f : database.KeystoreDB → Domain.Domain → Std.I64 →
        Result (core.result.Result Std.I32 anyhow.Error × database.KeystoreDB))
      (r : core.result.Result Std.I32 anyhow.Error) (kd' : database.KeystoreDB),
      CountKeyEntriesAssumption walks root legOk dbCountOk entsAB f ∧
      f kd domainApp 10001#i64 = ok (r, kd') := by
  let f : database.KeystoreDB → Domain.Domain → Std.I64 →
      Result (core.result.Result Std.I32 anyhow.Error × database.KeystoreDB) := fun db d ns =>
    if h : ((entsAB db d ns).dedup.length : Int) ≤ Std.I32.max then
      ok (.Ok (Std.I32.ofIntCore ((entsAB db d ns).dedup.length : Int)
        (by constructor <;> scalar_tac)), db)
    else ok (.Ok 0#i32, db)
  have hlen : (entsAB kd domainApp 10001#i64).dedup.length = 2 := by
    simp only [entsAB, and_self, ↓reduceIte]
    decide
  refine ⟨f, .Ok (Std.I32.ofIntCore ((entsAB kd domainApp 10001#i64).dedup.length : Int)
      (by rw [hlen]; constructor <;> scalar_tac)), kd, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro db d ns n db' hf hmax
    dsimp only [f] at hf
    rw [dite_eq_left hmax] at hf
    have hok := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hf)).1
    rw [← hok, Std.I32.ofInt_val_eq]
  · intro db d ns r db' e _ herr _
    rcases herr with h | ⟨_, h⟩ <;> simp only [legOk, dbCountOk] at h <;> cases h
  · intro db d ns r db' hf _ _
    dsimp only [f] at hf
    by_cases hmax : ((entsAB db d ns).dedup.length : Int) ≤ Std.I32.max
    · rw [dite_eq_left hmax] at hf
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hf)
      exact ⟨_, rfl, fun _ => by rw [Std.I32.ofInt_val_eq]⟩
    · rw [dite_eq_right hmax] at hf
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hf)
      exact ⟨0#i32, rfl, fun h => absurd h hmax⟩
  · dsimp only [f]
    rw [dite_eq_left (by rw [hlen]; scalar_tac)]

end Keystore2Verify.Tests.ServiceCountNumEntriesDualOk
