/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

/-!
# Regression test: `FindAuthTokenEntryAssumption` totality converse

The previous `FindAuthTokenEntryAssumption` stated that total predicates return `ok o` and
characterized `o`, but omitted that a returning call `find pd p = ok o` implies the predicate
returned a `Bool` on every entry in `tokens pd` (since `.iter().filter(|e| p(e)).max_by_key(...)`
exhausts the iterator).

This file checks:
1. The previous 2-conjunct contract admits a predicate that panics on one stored token while
   `find pd p` returns `ok (some tokGood)`.
2. The updated `FindAuthTokenEntryAssumption` rejects that bogus pair.
3. Under the updated contract, any returning `find pd p = ok o` implies the predicate is total on
   `tokens pd`.
4. The updated contract is satisfiable for every predicate and token-set observation.
-/

namespace Keystore2Verify.Tests.DatabaseFindAuthTokenConverse
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.DatabaseKeystoreDb

/-- The previous 2-conjunct `FindAuthTokenEntryAssumption` without the totality converse. -/
private def OldFindAuthTokenEntryAssumption {P : Type}
    (inst : core.ops.function.Fn P database.AuthTokenEntry Bool)
    (tokens : database.perboot.PerbootDB → List database.AuthTokenEntry)
    (find : database.perboot.PerbootDB → P → Result (Option database.AuthTokenEntry)) : Prop :=
  (∀ pd p, (∀ x ∈ tokens pd, ∃ b, inst.call p x = ok b) → ∃ o, find pd p = ok o) ∧
  ∀ pd p o, find pd p = ok o →
    (o = none ↔ ∀ x ∈ tokens pd, inst.call p x = ok false) ∧
    ∀ x, o = some x → x ∈ tokens pd ∧ inst.call p x = ok true ∧
      ∀ y ∈ tokens pd, inst.call p y = ok true → y.time_received.val ≤ x.time_received.val

private def mkTok (uid ts : Std.I64) : database.AuthTokenEntry :=
  { auth_token :=
      { challenge := 0#i64, userId := uid, authenticatorId := 0#i64,
        authenticatorType := 1#i32, timestamp := { milliSeconds := 0#i64 },
        mac := alloc.vec.Vec.from [] (by simp only [List.length_nil, Nat.zero_le]) },
    time_received := ts }

private def tokGood : database.AuthTokenEntry := mkTok 1#i64 100#i64
private def tokPanic : database.AuthTokenEntry := mkTok 2#i64 200#i64

private def predPanicOn2 : core.ops.function.Fn Unit database.AuthTokenEntry Bool :=
  { FnMutInst :=
      { FnOnceInst := ⟨fun _ e => if e.auth_token.userId = 1#i64 then ok true else fail .panic⟩,
        call_mut := fun _ e =>
          if e.auth_token.userId = 1#i64 then ok (true, ()) else fail .panic },
    call := fun _ e => if e.auth_token.userId = 1#i64 then ok true else fail .panic }

/-- Against the previous contract: a predicate that panics on `tokPanic` still satisfies both old
conjuncts when `find` returns `ok (some tokGood)`. -/
theorem old_assumption_admits_panicking_pred :
    OldFindAuthTokenEntryAssumption predPanicOn2
      (fun _ => [tokGood, tokPanic])
      (fun _ _ => ok (some tokGood)) := by
  refine ⟨fun _ _ _ => ⟨some tokGood, rfl⟩, ?_⟩
  intro _ _ o ho
  have heq : o = some tokGood := Result.ok_injective ho.symm
  subst heq
  refine ⟨⟨(fun h => nomatch h), fun h => ?_⟩, fun x hx => ?_⟩
  · have hg := h tokGood (List.mem_cons_self)
    simp only [predPanicOn2, tokGood, mkTok, ↓reduceIte, Result.ok.injEq, Bool.true_eq_false] at hg
  · cases hx
    refine ⟨List.mem_cons_self, by simp only [predPanicOn2, tokGood, mkTok, ↓reduceIte], ?_⟩
    intro y hy hyt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact le_rfl
    · simp [predPanicOn2, tokPanic, mkTok] at hyt

/-- Against the updated contract: the same panicking predicate and returning `find` are rejected. -/
theorem new_assumption_rejects_panicking_pred (pd : database.perboot.PerbootDB) :
    ¬ FindAuthTokenEntryAssumption predPanicOn2
      (fun _ => [tokGood, tokPanic])
      (fun _ _ => ok (some tokGood)) := by
  intro h
  obtain ⟨b, hb⟩ := h.2.2 pd () (some tokGood) rfl tokPanic
    (List.mem_cons_of_mem _ List.mem_cons_self)
  simp [predPanicOn2, tokPanic, mkTok] at hb

/-- Coverage: under the updated `FindAuthTokenEntryAssumption`, any returning call implies the
predicate returns a `Bool` on every stored token. -/
theorem new_assumption_covers_totality {P : Type}
    {inst : core.ops.function.Fn P database.AuthTokenEntry Bool}
    {tokens : database.perboot.PerbootDB → List database.AuthTokenEntry}
    {find : database.perboot.PerbootDB → P → Result (Option database.AuthTokenEntry)}
    (h : FindAuthTokenEntryAssumption inst tokens find)
    {pd p o} (hok : find pd p = ok o) :
    ∀ x ∈ tokens pd, ∃ b, inst.call p x = ok b :=
  h.2.2 pd p o hok

/-- Consistency: the updated `FindAuthTokenEntryAssumption` is satisfiable. -/
theorem premises_consistent (P : Type)
    (inst : core.ops.function.Fn P database.AuthTokenEntry Bool)
    (tokens : database.perboot.PerbootDB → List database.AuthTokenEntry) :
    ∃ find, FindAuthTokenEntryAssumption inst tokens find := by
  classical
  refine ⟨fun pd p =>
    if (∀ x ∈ tokens pd, ∃ b, inst.call p x = ok b) then
      ok (((tokens pd).filter (fun x => decide (inst.call p x = ok true))).argmax
        (fun x => x.time_received.val))
    else fail .panic,
    fun pd p hall => ⟨_, ite_eq_left hall⟩, ?_, ?_⟩
  · intro pd p o h
    dsimp only at h
    by_cases hall : ∀ x ∈ tokens pd, ∃ b, inst.call p x = ok b
    · rw [ite_eq_left hall, Result.ok.injEq] at h
      subst h
      refine ⟨?_, fun x hx => ?_⟩
      · rw [List.argmax_eq_none, List.filter_eq_nil_iff]
        constructor
        · intro hnil x hx
          obtain ⟨b, hb⟩ := hall x hx
          cases b
          · exact hb
          · exact absurd (decide_eq_true hb) (hnil x hx)
        · intro hf x hx
          simp only [hf x hx, Result.ok.injEq, Bool.false_eq_true, decide_false,
            Bool.false_eq_true, not_false_eq_true]
      · have hm := List.argmax_mem hx
        obtain ⟨hxt, hxp⟩ := List.mem_filter.mp hm
        refine ⟨hxt, of_decide_eq_true hxp, fun y hy hpy => ?_⟩
        exact List.le_of_mem_argmax (f := fun x : database.AuthTokenEntry => x.time_received.val)
          (List.mem_filter.mpr ⟨hy, decide_eq_true hpy⟩) hx
    · rw [ite_eq_right hall] at h
      simp at h
  · intro pd p o h
    dsimp only at h
    by_cases hall : ∀ x ∈ tokens pd, ∃ b, inst.call p x = ok b
    · exact hall
    · rw [ite_eq_right hall] at h
      simp at h

end Keystore2Verify.Tests.DatabaseFindAuthTokenConverse
