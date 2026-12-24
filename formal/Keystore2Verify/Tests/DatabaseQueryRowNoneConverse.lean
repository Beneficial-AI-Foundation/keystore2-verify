/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

/-!
# Regression test: `QueryRowAssumption` `found = none` converse

The previous `QueryRowAssumption` constrained only the three `found = some _` cases, allowing a
model where `found c sql p = none` while `query_row c sql p f` still returned `ok y`.

This file checks:
1. The previous 3-conjunct contract admits `found = none` paired with a returning `query_row`.
2. The updated `QueryRowAssumption` rejects that bogus pair.
3. Under the updated contract, any returning `query_row c sql p f = ok y` on a domain input
   implies `found c sql p ≠ none`.
4. The updated contract is satisfiable for every row reader, domain, and outcome observation.
-/

namespace Keystore2Verify.Tests.DatabaseQueryRowNoneConverse
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb

/-- The previous 3-conjunct `QueryRowAssumption` without the `found = none` non-return clause. -/
private def OldQueryRowAssumption {C F Rw T Er : Type} {P : Type _}
    (inst : core.ops.function.FnOnce F Rw (core.result.Result T Er))
    (dom : C → Str → P → Prop)
    (found : C → Str → P → Option (QueryRowOutcome Rw Er)) (noRows : Er)
    (query_row : C → Str → P → F → Result (core.result.Result T Er)) : Prop :=
  ∀ c sql p f, dom c sql p →
    (∀ r, found c sql p = some (.row r) → query_row c sql p f = inst.call_once f r) ∧
    (ExternalsMore.DropSafe F → ∀ x, found c sql p = some (.failed x) →
      query_row c sql p f = ok (.Err x)) ∧
    (ExternalsMore.DropSafe F → found c sql p = some .noRow →
      query_row c sql p f = ok (.Err noRows))

private def unitRowFn :
    core.ops.function.FnOnce Unit Unit (core.result.Result Unit ErrRoot) :=
  ⟨fun () () => ok (.Ok ())⟩

/-- Against the previous contract: `found = none` with a returning `query_row` satisfies all three
forward conjuncts vacuously. -/
theorem old_assumption_admits_found_none :
    OldQueryRowAssumption unitRowFn
      (fun (_ : Unit) (_ : Str) (_ : Unit) => True)
      (fun _ _ _ => none) ErrRoot.other
      (fun _ _ _ _ => ok (.Err ErrRoot.other)) :=
  fun _ _ _ _ _ =>
    ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩

/-- Against the updated contract: `found = none` with a returning `query_row` is rejected. -/
theorem new_assumption_rejects_found_none :
    ¬ QueryRowAssumption unitRowFn
      (fun (_ : Unit) (_ : Str) (_ : Unit) => True)
      (fun _ _ _ => none) ErrRoot.other
      (fun _ _ _ _ => ok (.Err ErrRoot.other)) := by
  intro h
  exact (h () (toStr "") () () trivial).2.2.2 rfl (.Err ErrRoot.other) rfl

/-- Coverage: under the updated `QueryRowAssumption`, any returning call on a domain input implies
`found c sql p ≠ none`. -/
theorem new_assumption_covers_found_ne_none {C F Rw T Er : Type} {P : Type _}
    {inst : core.ops.function.FnOnce F Rw (core.result.Result T Er)}
    {dom : C → Str → P → Prop}
    {found : C → Str → P → Option (QueryRowOutcome Rw Er)}
    {noRows : Er} {qr : C → Str → P → F → Result (core.result.Result T Er)}
    (h : QueryRowAssumption inst dom found noRows qr)
    {c sql p f y} (hdom : dom c sql p) (hok : qr c sql p f = ok y) :
    found c sql p ≠ none :=
  fun hnone => (h c sql p f hdom).2.2.2 hnone y hok

/-- Consistency: the updated `QueryRowAssumption` is satisfiable. -/
theorem premises_consistent (C F Rw T : Type) (P : Type _)
    (inst : core.ops.function.FnOnce F Rw (core.result.Result T Bool))
    (dom : C → Str → P → Prop)
    (found : C → Str → P → Option (QueryRowOutcome Rw Bool)) :
    ∃ qr, QueryRowAssumption inst dom found true qr := by
  refine ⟨fun c sql p f => match found c sql p with
    | some (.row r) => inst.call_once f r
    | some (.failed x) => ok (.Err x)
    | some .noRow => ok (.Err true)
    | none => fail .panic, fun c sql p f _ => ?_⟩
  refine ⟨fun r hr => by simp only [hr], fun _ x hx => by simp only [hx],
    fun _ hn => by simp only [hn], fun hnone _ hy => by simp [hnone] at hy⟩

end Keystore2Verify.Tests.DatabaseQueryRowNoneConverse
