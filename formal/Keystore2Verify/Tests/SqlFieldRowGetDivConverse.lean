/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Regression test: `RowGetAssumption` divergence converse

The previous `RowGetAssumption` constrained `cr v = ok _` and `cr v = fail f`, but omitted
`cr v = div → get row i = div`. As a result, a bogus `get` could return `ok (.Err _)` when
`column_result` diverged.

This file checks:
1. The previous 6-conjunct contract admits `cr v = div` paired with `get row i = ok (.Err .other)`.
2. The updated `RowGetAssumption` rejects that bogus pair.
3. Under the updated contract, any returning `get row i = ok r` implies the `SqlField::get_spec`
   conversion hypothesis `hconv` on every present column value `cell row i = some v`.
4. The updated `RowGetAssumption` is satisfiable.
-/

namespace Keystore2Verify.Tests.SqlFieldRowGetDivConverse
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore

/-- The previous 6-conjunct `RowGetAssumption` without the `cr v = div` clause. -/
private def OldRowGetAssumption {Rw V FE Er T : Type} (cell : Rw → Std.Usize → Option V)
    (colName : Rw → Std.Usize → List Std.U8)
    (fsk : FE → FromSqlErrorKind) (walksSql : Er → Prop) (rootSql : Er → ErrRoot)
    (cr : V → Result (core.result.Result T FE))
    (get : Rw → Std.Usize → Result (core.result.Result T Er)) : Prop :=
  ∀ (row : Rw) (i : Std.Usize),
    (cell row i = none →
      ∃ e, get row i = ok (.Err e) ∧ walksSql e ∧ rootSql e = ErrRoot.other) ∧
    ∀ v, cell row i = some v →
      (∀ x, cr v = ok (.Ok x) → get row i = ok (.Ok x)) ∧
      (∀ fe, cr v = ok (.Err fe) → fsk fe = .invalidType → Utf8Ok (colName row i) →
        ∃ e, get row i = ok (.Err e) ∧ walksSql e ∧ rootSql e = ErrRoot.other) ∧
      (∀ fe, cr v = ok (.Err fe) → fsk fe = .invalidType → ¬ Utf8Ok (colName row i) →
        get row i = fail .panic) ∧
      (∀ fe n, cr v = ok (.Err fe) → fsk fe = .outOfRange n →
        ∃ e, get row i = ok (.Err e) ∧ walksSql e ∧ rootSql e = ErrRoot.other) ∧
      (∀ fe, cr v = ok (.Err fe) → fsk fe = .other → ∃ e, get row i = ok (.Err e)) ∧
      (∀ f, cr v = fail f → get row i = fail f)

/-- Against the previous contract: `cr v = div` paired with `get = ok (.Err .other)` satisfies all
six conjuncts vacuously. -/
theorem old_assumption_admits_div_returning :
    OldRowGetAssumption (Rw := Unit) (V := Unit)
      (FE := FromSqlErrorKind) (Er := ErrRoot) (T := Unit)
      (fun _ _ => some ()) (fun _ _ => []) id (fun _ => True) id
      (fun _ => div) (fun _ _ => ok (.Err .other)) :=
  fun _ _ =>
    ⟨(fun h => nomatch h), fun _ _ =>
      ⟨(fun _ hx => by simp at hx), (fun _ hx _ _ => by simp at hx),
        (fun _ hx _ _ => by simp at hx), (fun _ _ hx _ => by simp at hx),
        (fun _ hx _ => by simp at hx), (fun _ hx => by simp at hx)⟩⟩

/-- Against the updated contract: the same diverging `cr` and returning `get` are rejected. -/
theorem new_assumption_rejects_div_returning :
    ¬ RowGetAssumption (Rw := Unit) (V := Unit)
      (FE := FromSqlErrorKind) (Er := ErrRoot) (T := Unit)
      (fun _ _ => some ()) (fun _ _ => []) id (fun _ => True) id
      (fun _ => div) (fun _ _ => ok (.Err .other)) := by
  intro h
  have hdiv := ((h () 0#usize).2 () rfl).2.2.2.2.2.2 rfl
  simp at hdiv

/-- Coverage: under the updated `RowGetAssumption`, whenever `get row idx = ok r`, the conversion
hypothesis of `SqlField::get_spec` holds for every present cell value. -/
theorem new_assumption_covers_sql_field_get {Rw V FE Er T : Type}
    {cell : Rw → Std.Usize → Option V} {colName : Rw → Std.Usize → List Std.U8}
    {fsk : FE → FromSqlErrorKind} {walksSql : Er → Prop} {rootSql : Er → ErrRoot}
    {cr : V → Result (core.result.Result T FE)}
    {get : Rw → Std.Usize → Result (core.result.Result T Er)}
    (h : RowGetAssumption cell colName fsk walksSql rootSql cr get)
    {row idx r} (hok : get row idx = ok r) :
    ∀ v, cell row idx = some v →
      cr v ⦃ (c : core.result.Result T FE) =>
        ∀ fe, c = .Err fe → fsk fe = .invalidType → Utf8Ok (colName row idx) ⦄ := by
  intro v hv
  have hvget := (h row idx).2 v hv
  cases hcr : cr v with
  | ret c =>
    refine Keystore2Verify.SpecStyle.spec_of_ok rfl ?_
    intro fe hc hk
    subst hc
    by_contra hutf
    have hfail := hvget.2.2.1 fe hcr hk hutf
    rw [hfail] at hok
    simp at hok
  | vis e k =>
    cases e with
    | fail f =>
      have hk : k = PEmpty.elim := funext (fun x => PEmpty.elim x)
      subst hk
      have hfail := hvget.2.2.2.2.2.1 f hcr
      rw [hfail] at hok
      simp at hok
  | div =>
    have hdiv := hvget.2.2.2.2.2.2 hcr
    rw [hdiv] at hok
    simp at hok

/-- Consistency: the updated `RowGetAssumption` is satisfiable. -/
theorem premises_consistent (Rw V FE T : Type)
    (cell : Rw → Std.Usize → Option V) (colName : Rw → Std.Usize → List Std.U8)
    (fsk : FE → FromSqlErrorKind) (cr : V → Result (core.result.Result T FE)) :
    ∃ get, RowGetAssumption cell colName fsk (fun _ : Bool => True)
      (fun _ : Bool => ErrRoot.other) cr get := by
  classical
  refine ⟨fun row i => match cell row i with
    | none => ok (.Err false)
    | some v => do
      let r ← cr v
      match r with
      | .Ok x => ok (.Ok x)
      | .Err fe =>
          if fsk fe = .invalidType ∧ ¬ Utf8Ok (colName row i) then fail .panic
          else ok (.Err false), ?_⟩
  intro row i
  refine ⟨fun h => ⟨false, by simp [h], trivial, rfl⟩, fun v hv => ?_⟩
  refine ⟨fun x hx => by simp [hv, hx],
    fun fe hfe _ hu => ⟨false, by simp [hv, hfe, hu], trivial, rfl⟩,
    fun fe hfe hk hu => by simp [hv, hfe, hk, hu],
    fun fe n hfe hk => ⟨false, by simp [hv, hfe, hk], trivial, rfl⟩,
    fun fe hfe hk => ⟨false, by simp [hv, hfe, hk]⟩,
    fun f hf => by simp [hv, hf],
    fun hdiv => by simp [hv, hdiv]⟩

end Keystore2Verify.Tests.SqlFieldRowGetDivConverse
