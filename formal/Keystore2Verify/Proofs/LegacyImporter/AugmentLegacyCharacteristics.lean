/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyImporter
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `augment_legacy_characteristics_file_with_key_characteristics`

The function appends to `from_km` those parameters of `legacy` whose value (the security level is
ignored) is not already in the result, in order. A parameter that repeats a value is skipped.

Source: "keystore2/src/legacy_importer.rs"
-/

namespace keystore2.legacy_importer
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter Keystore2Verify.RemoteProvisioning
open key_parameter.KeyParameterValue.Insts
  renaming CoreCmpPartialEqKeyParameterValue → valueEqInst
open augment_legacy_characteristics_file_with_key_characteristics.closure.Insts
  renaming CoreOpsFunctionFnMutTupleShared0KeyParameterBool → augClosure

private lemma augmentList_length_ge
    (eqv : key_parameter.KeyParameterValue → key_parameter.KeyParameterValue → Bool)
    (xs acc : List key_parameter.KeyParameter) :
    acc.length ≤ (augmentList eqv acc xs).length := by
  induction xs generalizing acc with
  | nil => simp [augmentList]
  | cons x xs ih =>
    simp only [augmentList]
    refine Nat.le_trans ?_ (ih _)
    split <;> simp

private lemma next_nil (it : alloc.vec.into_iter.IntoIter key_parameter.KeyParameter)
    (h : it.val = []) : alloc.vec.into_iter.IteratorIntoIter.next it = ok (none, it) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split <;> simp_all

private lemma next_cons (it : alloc.vec.into_iter.IntoIter key_parameter.KeyParameter)
    (x : key_parameter.KeyParameter) (tl : List key_parameter.KeyParameter)
    (h : it.val = x :: tl) :
    ∃ it' : alloc.vec.into_iter.IntoIter key_parameter.KeyParameter,
      alloc.vec.into_iter.IteratorIntoIter.next it = ok (some x, it') ∧ it'.val = tl := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · simp_all
  · rename_i hd tl' hh
    rw [h] at hh
    cases hh
    exact ⟨_, rfl, by simp⟩

private lemma augment_loop_spec
    (eqv : key_parameter.KeyParameterValue → key_parameter.KeyParameterValue → Bool)
    (hany : CoreSliceIterAnySpec
      (augClosure (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter)))
    (xs : List key_parameter.KeyParameter) :
    ∀ (it : alloc.vec.into_iter.IntoIter key_parameter.KeyParameter)
      (acc : alloc.vec.Vec key_parameter.KeyParameter), it.val = xs →
      (∀ y x,
        (y ∈ acc.val ∧ x ∈ xs ∨
         ∃ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
           i < j ∧ y = xs[i] ∧ x = xs[j]) →
        valueEqInst.eq y.value x.value = ok (eqv y.value x.value)) →
      (augmentList eqv acc.val xs).length ≤ Std.Usize.max →
      augment_legacy_characteristics_file_with_key_characteristics_loop
        (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter) it acc
        ⦃ (result : alloc.vec.Vec key_parameter.KeyParameter) =>
          result.val = augmentList eqv acc.val xs ⦄ := by
  induction xs with
  | nil =>
    intro it acc hit _ _
    unfold augment_legacy_characteristics_file_with_key_characteristics_loop
    rw [loop]
    unfold augment_legacy_characteristics_file_with_key_characteristics_loop.body
    have hn := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (next_nil it hit)
    step*
    subst x_post
    exact Keystore2Verify.SpecStyle.spec_of_ok (v := acc) (by simp) (by simp [augmentList])
  | cons x xs ih =>
    intro it acc hit heq hlen
    obtain ⟨it', hnext, hit'⟩ := next_cons it x xs hit
    have hcall : ∀ y ∈ remaining (⟨acc.deref, 0⟩ : core.slice.iter.Iter key_parameter.KeyParameter),
        (augClosure (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter)).call_mut
          x y = ok (eqv y.value x.value, x) := by
      intro y hy
      have hy' : y ∈ acc.val := by simpa [remaining, alloc.vec.Vec.deref] using hy
      have heqyx := heq y x (Or.inl ⟨hy', List.mem_cons_self⟩)
      simp [augClosure.call_mut,
        key_parameter.KeyParameter.key_parameter_value, heqyx]
    obtain ⟨itx, hany', -⟩ := hany (.augmentClosure _ _) ⟨acc.deref, 0⟩ x
      (fun y => eqv y.value x.value) hcall
    have hrem : remaining (⟨acc.deref, 0⟩ : core.slice.iter.Iter key_parameter.KeyParameter) =
        acc.val := by
      simp [remaining, alloc.vec.Vec.deref]
    rw [hrem] at hany'
    have heq_skip : ∀ y z,
        (y ∈ acc.val ∧ z ∈ xs ∨
         ∃ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
           i < j ∧ y = xs[i] ∧ z = xs[j]) →
        valueEqInst.eq y.value z.value = ok (eqv y.value z.value) := by
      intro y z h
      apply heq y z
      rcases h with ⟨hy, hz⟩ | ⟨i, j, hi, hj, hij, rfl, rfl⟩
      · exact Or.inl ⟨hy, List.mem_cons_of_mem x hz⟩
      · exact Or.inr ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj,
          Nat.succ_lt_succ hij, rfl, rfl⟩
    unfold augment_legacy_characteristics_file_with_key_characteristics_loop
    rw [loop]
    unfold augment_legacy_characteristics_file_with_key_characteristics_loop.body
    have hn := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hnext
    step as ⟨x1, hx1⟩
    subst hx1
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr
      (show core.slice.Slice.iter acc.deref = ok ⟨acc.deref, 0⟩ from rfl) as ⟨itr, hitr⟩
    subst hitr
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hany' as ⟨x2, hx2⟩
    subst hx2
    by_cases hb : acc.val.any (fun y => eqv y.value x.value) = true
    · have ih' := ih it' acc hit' heq_skip (by simpa [augmentList, hb] using hlen)
      obtain ⟨r, hr, hp⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.1 ih'
      simp only [hb, uncurry_apply_pair, ↓reduceIte, bind_ok]
      exact Keystore2Verify.SpecStyle.spec_of_ok hr (by simpa [augmentList, hb] using hp)
    · have hb' : acc.val.any (fun y => eqv y.value x.value) = false := by simpa using hb
      have hlen' : (acc.val ++ [x]).length ≤ Std.Usize.max := by
        refine Nat.le_trans ?_ hlen
        simp only [augmentList, hb']
        simpa using augmentList_length_ge eqv xs (acc.val ++ [x])
      simp only [hb', uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      step with alloc.vec.Vec.push_spec acc x (by simp at hlen'; omega) as ⟨acc', hacc'⟩
      have heq_push : ∀ y z,
          (y ∈ acc'.val ∧ z ∈ xs ∨
           ∃ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
             i < j ∧ y = xs[i] ∧ z = xs[j]) →
          valueEqInst.eq y.value z.value = ok (eqv y.value z.value) := by
        intro y z h
        rcases h with ⟨hy, hz⟩ | hpair
        · rw [hacc'] at hy
          rcases List.mem_append.mp hy with hyacc | hyx
          · exact heq_skip y z (Or.inl ⟨hyacc, hz⟩)
          · have hy_eq : y = x := List.mem_singleton.mp hyx
            rw [hy_eq]
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
            exact heq x xs[j] (Or.inr ⟨0, j + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hj,
              Nat.zero_lt_succ _, rfl, rfl⟩)
        · exact heq_skip y z (Or.inr hpair)
      have ih' := ih it' acc' hit' heq_push (by rw [hacc']; simpa [augmentList, hb'] using hlen)
      obtain ⟨r, hr, hp⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.1 ih'
      exact Keystore2Verify.SpecStyle.spec_of_ok hr (by simpa [augmentList, hb', hacc'] using hp)

/-- **Spec theorem for
`keystore2::legacy_importer::augment_legacy_characteristics_file_with_key_characteristics`**

conditional: the result is `from_km` followed by those parameters of `legacy`, in order, whose
value is not equal (`eqv`) to the value of any element already in the vector, including a
parameter pushed earlier in the same call (`augmentList`). Only the value is compared, not the
security level. A parameter that repeats a value is skipped, and for an empty `legacy` the result
is `from_km`. Hypotheses: `valueEqInst.eq` equals `eqv` on pairs `(y, x)` reachable during the
scan (`y ∈ from_km` with `x ∈ legacy`, or earlier/later elements `legacy[i]` and `legacy[j]`
with `i < j`); `CoreSliceIterAnySpec` for the closure; and the final result length fits in
`Usize.max`.
Intent: the doc comment legacy_importer.rs:890-895 ("augments the former with entries from the
latter only if no equivalent entry is present ignoring the security level of enforcement"). -/
@[step]
theorem augment_legacy_characteristics_file_with_key_characteristics_spec
    (eqv : key_parameter.KeyParameterValue → key_parameter.KeyParameterValue → Bool)
    (hany : CoreSliceIterAnySpec
      (augClosure (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter)))
    (from_km legacy : alloc.vec.Vec key_parameter.KeyParameter)
    (heq : ∀ y x,
      (y ∈ from_km.val ∧ x ∈ legacy.val ∨
       ∃ (i j : Nat) (hi : i < legacy.val.length) (hj : j < legacy.val.length),
         i < j ∧ y = legacy.val[i] ∧ x = legacy.val[j]) →
      valueEqInst.eq y.value x.value = ok (eqv y.value x.value))
    (hcap : (augmentList eqv from_km.val legacy.val).length ≤ Std.Usize.max) :
    augment_legacy_characteristics_file_with_key_characteristics
        (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter) from_km legacy
      ⦃ (result : alloc.vec.Vec key_parameter.KeyParameter) =>
      result.val = augmentList eqv from_km.val legacy.val ⦄ := by
  have hlp := augment_loop_spec eqv hany legacy.val
  have hi : (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter).into_iter
      legacy ⦃ r => r = legacy ⦄ := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr rfl
  unfold augment_legacy_characteristics_file_with_key_characteristics
  step as ⟨iter, hiter⟩
  subst hiter
  step*
end keystore2.legacy_importer
