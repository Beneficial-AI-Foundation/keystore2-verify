/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Service.ListEntries

/-!
# Regression test for `KeystoreService::list_entries` dual-`Ok` closure coverage

Verifies two properties at a concrete dual-`Ok` namespace (`Domain::APP`, namespace `10001`,
single alias `"a"`):
1. The previous `ListKeyEntriesAssumption` and error-only closure `call_once_spec` left dual-`Ok`
   runs uncovered (`¬ OldClosurePre`) and allowed an implementation to return `.Err` when both
   phases succeeded (`OldPost` accepted `.Err`).
2. The strengthened `ListKeyEntriesAssumption` and unified `call_once_spec` accept dual-`Ok`
   runs (`NewClosurePre`) and force `call_once` to return `.Ok v` for an `IntendedPage` `v`,
   rejecting any `.Err` outcome (`¬ NewPost`).
-/

namespace Keystore2Verify.Tests.ServiceListEntriesDualOk
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.Service
open Keystore2Verify.Permission (domainApp)
open android_system_keystore2.aidl.android.system.keystore2
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut
open service.KeystoreService.list_entries.closure.Insts
  renaming
    CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecKeyDescriptorError → listClosure

/-- Concrete namespace observations for a dual-`Ok` listing of `["a"]`. -/
private def legOk :
    database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error) :=
  fun _ _ _ => some (.Ok ())

private def dbListOk :
    database.KeystoreDB → Domain.Domain → Std.I64 → Option Str →
      Option (core.result.Result Unit anyhow.Error) :=
  fun _ _ _ _ => some (.Ok ())

private def entsA : database.KeystoreDB → Domain.Domain → Std.I64 → List String :=
  fun _ d ns => if d = domainApp ∧ ns = 10001#i64 then ["a"] else []

/-- The previous `call_once_spec` precondition required a `PhaseErr` witness. -/
private def OldClosurePre (kd : database.KeystoreDB) : Prop :=
  ∃ e : anyhow.Error,
    PhaseErr (legOk kd domainApp 10001#i64) (dbListOk kd domainApp 10001#i64 none) e

/-- The previous closure postcondition only constrained `.Ok` values conditionally and allowed
`.Err` on dual-`Ok` inputs. -/
private def OldDualOkPost (kd : database.KeystoreDB)
    (res : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error) : Prop :=
  (∀ v, res = .Ok v → IntendedPage (entsA kd domainApp 10001#i64) domainApp 10001#i64 none v.val) ∧
  (∀ e, PhaseErr (legOk kd domainApp 10001#i64) (dbListOk kd domainApp 10001#i64 none) e →
    ∃ e', res = .Err e')

/-- The strengthened closure postcondition forces `.Ok v` with `IntendedPage` on dual-`Ok`. -/
private def NewDualOkPost (kd : database.KeystoreDB)
    (res : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error) : Prop :=
  legOk kd domainApp 10001#i64 = some (.Ok ()) →
  dbListOk kd domainApp 10001#i64 none = some (.Ok ()) →
  ∃ v, res = .Ok v ∧ IntendedPage (entsA kd domainApp 10001#i64) domainApp 10001#i64 none v.val

/-- Against the previous statement: dual-`Ok` has no `PhaseErr` witness (`¬ OldClosurePre`), and
an `.Err` return satisfies `OldDualOkPost`. -/
theorem old_allows_err_and_misses_dual_ok (kd : database.KeystoreDB) (eBad : anyhow.Error) :
    ¬ OldClosurePre kd ∧ OldDualOkPost kd (.Err eBad) := by
  refine ⟨?_, ⟨(fun _ h => by cases h), fun e herr => ?_⟩⟩
  · rintro ⟨e, h | ⟨_, h⟩⟩ <;> simp only [legOk, dbListOk] at h <;> cases h
  · rcases herr with h | ⟨_, h⟩ <;> simp only [legOk, dbListOk] at h <;> cases h

/-- Against the strengthened statement: `.Err` is rejected on dual-`Ok`, and `call_once_spec`
directly proves `call_once` returns `.Ok v` for an `IntendedPage` `v`. -/
theorem new_forces_ok_page_on_dual_ok
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (hlist : ListKeyEntriesContract walks root legOk dbListOk entsA)
    (db : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut db = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error)
    (kd' : database.KeystoreDB)
    (hcall : utils.list_key_entries kd domainApp 10001#i64 none = ok (r, kd'))
    (eBad : anyhow.Error) :
    ¬ NewDualOkPost kd (.Err eBad) ∧
    listClosure.call_once (domainApp, 10001#i64) db ⦃ fun res =>
      ∃ v, res = .Ok v ∧
        IntendedPage (entsA kd domainApp 10001#i64) domainApp 10001#i64 none v.val ⦄ := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨_, hok, _⟩ := h rfl rfl
    exact nomatch hok
  · exact WP.spec_mono
      (listClosure.call_once_spec walks root legOk dbListOk entsA hlist domainApp 10001#i64 db rm
        back kd f1 f2 hb hd r kd' hcall)
      (fun _ h => h.2.2.2 rfl rfl)

/-- Public-safe consistency witness: concrete models of `ListKeyEntriesAssumption`, `borrow_mut`,
and `deref_mut` satisfy all premises jointly on the dual-`Ok` case. -/
theorem premises_consistent (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (kd : database.KeystoreDB) :
    ∃ (f : database.KeystoreDB → Domain.Domain → Std.I64 → Option Str →
        Result (core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error ×
          database.KeystoreDB))
      (r : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error)
      (kd' : database.KeystoreDB),
      ListKeyEntriesAssumption walks root legOk dbListOk entsA f ∧
      f kd domainApp 10001#i64 none = ok (r, kd') := by
  let f : database.KeystoreDB → Domain.Domain → Std.I64 → Option Str →
      Result (core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error ×
        database.KeystoreDB) := fun db d ns cur =>
    let all := (pageAliases (entsA db d ns) cur).map (descOf d ns)
    if h : pageBytes all ≤ responseSizeLimit ∧ all.length ≤ Std.Usize.max then
      ok (.Ok (alloc.vec.Vec.from all h.2), db)
    else
      ok (.Ok (alloc.vec.Vec.from (((pageAliases (entsA db d ns) cur).take 1).map (descOf d ns))
        (by simp only [List.length_map, List.length_take]; scalar_tac)), db)
  have hpage : ∀ db d ns cur,
      ∃ v, f db d ns cur = ok (.Ok v, db) ∧ IntendedPage (entsA db d ns) d ns cur v.val := by
    intro db d ns cur
    dsimp only [f]
    split
    · rename_i hfit
      refine ⟨_, rfl, (pageAliases (entsA db d ns) cur).length, ?_, ?_, Or.inr ?_, ?_⟩
      · rw [alloc.vec.Vec.from_val, List.take_length]
      · intro hne
        rw [alloc.vec.Vec.from_val]
        intro hemp
        exact hne (List.map_eq_nil_iff.mp hemp)
      · rw [alloc.vec.Vec.from_val]
        exact hfit.1
      · intro _ _
        rw [alloc.vec.Vec.from_val]
    · rename_i hfit
      refine ⟨_, rfl, 1, by rw [alloc.vec.Vec.from_val], ?_, Or.inl ?_, ?_⟩
      · intro hne
        rw [alloc.vec.Vec.from_val]
        obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
        simp only [hl, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, ne_eq,
          reduceCtorEq, not_false_eq_true]
      · rw [alloc.vec.Vec.from_val, List.length_map, List.length_take]
        exact Nat.min_le_left _ _
      · intro hn hb
        exfalso
        apply hfit
        refine ⟨hb, ?_⟩
        simp only [List.length_map]
        exact hn.trans (by unfold pastAliasRowLimit; scalar_tac)
  obtain ⟨v0, hv0, _⟩ := hpage kd domainApp 10001#i64 none
  refine ⟨f, .Ok v0, kd, ⟨?_, ?_, ?_⟩, hv0⟩
  · intro db d ns cur v db' hf
    obtain ⟨v', hv', hp⟩ := hpage db d ns cur
    rw [hv'] at hf
    have hv := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hf)).1
    subst hv
    exact hp
  · intro db d ns cur r db' e _ herr _
    rcases herr with h | ⟨_, h⟩ <;> simp only [legOk, dbListOk] at h <;> cases h
  · intro db d ns cur r db' hf _ _
    obtain ⟨v', hv', hp⟩ := hpage db d ns cur
    rw [hv'] at hf
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hf)
    exact ⟨v', rfl, hp⟩

end Keystore2Verify.Tests.ServiceListEntriesDualOk
