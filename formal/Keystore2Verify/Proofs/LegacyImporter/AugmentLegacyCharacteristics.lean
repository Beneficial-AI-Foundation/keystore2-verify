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
      (∀ (j : Nat) (hj : j < xs.length),
        ∀ y ∈ augmentList eqv acc.val (xs.take j),
          valueEqInst.eq y.value xs[j].value = ok (eqv y.value xs[j].value)) →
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
      have heqyx : valueEqInst.eq y.value x.value = ok (eqv y.value x.value) :=
        heq 0 (Nat.zero_lt_succ _) y (by simpa [augmentList] using hy')
      simp [augClosure.call_mut, key_parameter.KeyParameter.key_parameter_value, heqyx]
    obtain ⟨itx, hany', -⟩ := hany (.augmentClosure _ _) ⟨acc.deref, 0⟩ x
      (fun y => eqv y.value x.value) hcall
    have hrem : remaining (⟨acc.deref, 0⟩ : core.slice.iter.Iter key_parameter.KeyParameter) =
        acc.val := by
      simp [remaining, alloc.vec.Vec.deref]
    rw [hrem] at hany'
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
    · have heq_skip : ∀ (j : Nat) (hj : j < xs.length),
          ∀ y ∈ augmentList eqv acc.val (xs.take j),
            valueEqInst.eq y.value xs[j].value = ok (eqv y.value xs[j].value) :=
        fun j hj y hy =>
          heq (j + 1) (Nat.succ_lt_succ hj) y
            (by simpa [List.take_succ_cons, augmentList, hb] using hy)
      have ih' := ih it' acc hit' heq_skip (by simpa [augmentList, hb] using hlen)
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
      have heq_push : ∀ (j : Nat) (hj : j < xs.length),
          ∀ y ∈ augmentList eqv acc'.val (xs.take j),
            valueEqInst.eq y.value xs[j].value = ok (eqv y.value xs[j].value) :=
        fun j hj y hy =>
          heq (j + 1) (Nat.succ_lt_succ hj) y
            (by simpa [List.take_succ_cons, augmentList, hb', hacc'] using hy)
      have ih' := ih it' acc' hit' heq_push (by rw [hacc']; simpa [augmentList, hb'] using hlen)
      obtain ⟨r, hr, hp⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.1 ih'
      exact Keystore2Verify.SpecStyle.spec_of_ok hr (by simpa [augmentList, hb', hacc'] using hp)

/-- **Spec theorem for
`keystore2::legacy_importer::augment_legacy_characteristics_file_with_key_characteristics`**

conditional: the result is `from_km` followed by those parameters of `legacy`, in order, whose
value is not equal (`eqv`) to the value of any element already in the vector, including a
parameter pushed earlier in the same call (`augmentList`). Only the value is compared, not the
security level. A parameter that repeats a value is skipped, and for an empty `legacy` the result
is `from_km`. `legacy` is a vector of key parameters, the one type that keystore2 passes (the
parameters of a characteristics file, legacy_importer.rs:488-489, 577-578), iterated by the
`IntoIterator` of `Vec`. Hypotheses: the assumption about `Iter::any` (`CoreSliceIterAnySpec`) for
the closure of this function; `valueEqInst.eq` equals `eqv` on the pairs `(y, legacy[j])` scanned
at each iteration `j`, where `y` is in the prefix vector `augmentList eqv from_km.val
(legacy.val.take j)`; and, when at least one element is pushed (`from_km.val.length <
(augmentList eqv from_km.val legacy.val).length`), that there is a positive size `sz` of
`KeyParameter` (`size_of`) such that room for
`max 4 (2 * (augmentList eqv from_km.val legacy.val).length)` elements fits in `isize::MAX` bytes
(`hcap`). At a push that must grow the buffer, doubling the capacity or reserving the minimum for
the first allocation requires at most that many elements of `sz` bytes; above `isize::MAX` bytes
Rust panics with a capacity overflow, which the model does not represent (idealisation I5). When
no element is pushed (in particular when `legacy` is empty or every entry repeats an existing
value), no push or reallocation occurs and `hcap` holds vacuously.
Intent: the doc comment legacy_importer.rs:890-895 ("augments the former with entries from the
latter only if no equivalent entry is present ignoring the security level of enforcement"). -/
@[step]
theorem augment_legacy_characteristics_file_with_key_characteristics_spec
    (eqv : key_parameter.KeyParameterValue → key_parameter.KeyParameterValue → Bool)
    (hany : CoreSliceIterAnySpec
      (augClosure (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter)))
    (from_km legacy : alloc.vec.Vec key_parameter.KeyParameter)
    (heq : ∀ (j : Nat) (hj : j < legacy.val.length),
      ∀ y ∈ augmentList eqv from_km.val (legacy.val.take j),
        valueEqInst.eq y.value legacy.val[j].value = ok (eqv y.value legacy.val[j].value))
    (hcap :
      from_km.val.length < (augmentList eqv from_km.val legacy.val).length →
        ∃ sz : Std.Usize,
          core.mem.size_of key_parameter.KeyParameter = ok sz ∧
          0 < sz.val ∧
          max 4 (2 * (augmentList eqv from_km.val legacy.val).length) * sz.val ≤
            Std.Isize.max) :
    augment_legacy_characteristics_file_with_key_characteristics
        (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter) from_km legacy
      ⦃ (result : alloc.vec.Vec key_parameter.KeyParameter) =>
      result.val = augmentList eqv from_km.val legacy.val ⦄ := by
  have hL : (augmentList eqv from_km.val legacy.val).length ≤ Std.Usize.max := by
    by_cases hpush : from_km.val.length < (augmentList eqv from_km.val legacy.val).length
    · obtain ⟨sz, -, hpos, hbound⟩ := hcap hpush
      have h1 : (augmentList eqv from_km.val legacy.val).length ≤
          max 4 (2 * (augmentList eqv from_km.val legacy.val).length) := by omega
      have h2 : max 4 (2 * (augmentList eqv from_km.val legacy.val).length) ≤
          max 4 (2 * (augmentList eqv from_km.val legacy.val).length) * sz.val :=
        Nat.le_mul_of_pos_right _ hpos
      have h3 : Std.Isize.max ≤ (Std.Usize.max : Int) := by
        rcases System.Platform.numBits_eq with h | h <;>
          simp [Std.Isize.max, Std.Usize.max, Std.Isize.numBits, Std.Usize.numBits, h]
      omega
    · have hge := augmentList_length_ge eqv legacy.val from_km.val
      have hfm : from_km.val.length ≤ Std.Usize.max := from_km.property
      omega
  have hlp := augment_loop_spec eqv hany legacy.val
  have hi : (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter).into_iter
      legacy ⦃ r => r = legacy ⦄ := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr rfl
  unfold augment_legacy_characteristics_file_with_key_characteristics
  step as ⟨iter, hiter⟩
  subst hiter
  step*
end keystore2.legacy_importer
