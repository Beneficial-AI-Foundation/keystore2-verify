import Keystore2Verify.Specs.Defs.LegacyImporter
import Keystore2Verify.Proofs.Lemmas.SpecStyle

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
    (heq : ∀ a b, valueEqInst.eq a b = ok (eqv a b))
    (hany : CoreSliceIterAnySpec
      (augClosure (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter)))
    (xs : List key_parameter.KeyParameter) :
    ∀ (it : alloc.vec.into_iter.IntoIter key_parameter.KeyParameter)
      (acc : alloc.vec.Vec key_parameter.KeyParameter), it.val = xs →
      (augmentList eqv acc.val xs).length < Std.Usize.max →
      augment_legacy_characteristics_file_with_key_characteristics_loop
        (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter) it acc
        ⦃ (result : alloc.vec.Vec key_parameter.KeyParameter) =>
          result.val = augmentList eqv acc.val xs ⦄ := by
  induction xs with
  | nil =>
    intro it acc hit _
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := acc) ?_ (by simp [augmentList])
    unfold augment_legacy_characteristics_file_with_key_characteristics_loop
    rw [loop]
    simp [augment_legacy_characteristics_file_with_key_characteristics_loop.body,
      core.iter.traits.collect.IntoIteratorVec, core.iter.traits.iterator.IteratorVecIntoIter,
      next_nil it hit]
  | cons x xs ih =>
    intro it acc hit hlen
    obtain ⟨it', hnext, hit'⟩ := next_cons it x xs hit
    have hcall : ∀ y ∈ remaining (⟨acc.deref, 0⟩ : core.slice.iter.Iter key_parameter.KeyParameter),
        (augClosure (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter)).call_mut
          x y = ok (eqv y.value x.value, x) := by
      intro y _
      simp [augment_legacy_characteristics_file_with_key_characteristics.closure.Insts.CoreOpsFunctionFnMutTupleShared0KeyParameterBool.call_mut,
        key_parameter.KeyParameter.key_parameter_value, heq]
    obtain ⟨itx, hany', -⟩ := hany (.augmentClosure _ _) ⟨acc.deref, 0⟩ x
      (fun y => eqv y.value x.value) hcall
    have hrem : remaining (⟨acc.deref, 0⟩ : core.slice.iter.Iter key_parameter.KeyParameter) =
        acc.val := by
      simp [remaining, alloc.vec.Vec.deref]
    rw [hrem] at hany'
    by_cases hb : acc.val.any (fun y => eqv y.value x.value) = true
    · have key : augment_legacy_characteristics_file_with_key_characteristics_loop
          (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter) it acc =
          augment_legacy_characteristics_file_with_key_characteristics_loop
          (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter) it' acc := by
        conv_lhs => unfold augment_legacy_characteristics_file_with_key_characteristics_loop; rw [loop]
        simp [augment_legacy_characteristics_file_with_key_characteristics_loop.body,
          core.iter.traits.collect.IntoIteratorVec, core.iter.traits.iterator.IteratorVecIntoIter,
          hnext, core.slice.Slice.iter, hany', hb]
        unfold augment_legacy_characteristics_file_with_key_characteristics_loop
        simp [augment_legacy_characteristics_file_with_key_characteristics_loop.body,
          core.slice.Slice.iter]
      rw [key]
      have := ih it' acc hit' (by simpa [augmentList, hb] using hlen)
      simpa [augmentList, hb] using this
    · have hb' : acc.val.any (fun y => eqv y.value x.value) = false := by simpa using hb
      have hlen' : (acc.val ++ [x]).length < Std.Usize.max := by
        refine Nat.lt_of_le_of_lt ?_ hlen
        simp only [augmentList, hb']
        simpa using augmentList_length_ge eqv xs (acc.val ++ [x])
      obtain ⟨acc', hpush, hacc'⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.1
        (alloc.vec.Vec.push_spec acc x (by simp at hlen'; omega))
      have key : augment_legacy_characteristics_file_with_key_characteristics_loop
          (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter) it acc =
          augment_legacy_characteristics_file_with_key_characteristics_loop
          (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter) it' acc' := by
        conv_lhs => unfold augment_legacy_characteristics_file_with_key_characteristics_loop; rw [loop]
        simp [augment_legacy_characteristics_file_with_key_characteristics_loop.body,
          core.iter.traits.collect.IntoIteratorVec, core.iter.traits.iterator.IteratorVecIntoIter,
          hnext, core.slice.Slice.iter, hany', hb', hpush]
        unfold augment_legacy_characteristics_file_with_key_characteristics_loop
        simp [augment_legacy_characteristics_file_with_key_characteristics_loop.body,
          core.slice.Slice.iter]
      rw [key]
      have := ih it' acc' hit' (by
        rw [hacc']
        simpa [augmentList, hb'] using hlen)
      simpa [augmentList, hb', hacc'] using this


/-- **Spec theorem for `keystore2::legacy_importer::augment_legacy_characteristics_file_with_key_characteristics`**

conditional: the result is `from_km` followed by those parameters of `legacy`, in order, whose
value is not equal (`eqv`) to the value of any element already in the vector, including a
parameter pushed earlier in the same call (`augmentList`). Only the value is compared, not the
security level. A parameter that repeats a value is skipped, and for an empty `legacy` the result
is `from_km`. `legacy` is a vector of key parameters, the one type that keystore2 passes (the
parameters of a characteristics file, legacy_importer.rs:488-489, 577-578), iterated by the
`IntoIterator` of `Vec`. Hypotheses: `eqv` is the result of the equality of two parameter values,
which never fails; the assumption about `Iter::any` (`CoreSliceIterAnySpec`) for the closure of
this function; and a byte bound for each push that must grow the buffer. At such a push the
capacity equals the current length. Doubling it or reserving the minimum for the first allocation
requires at most `max 4 (2 * (augmentList eqv from_km.val legacy.val).length)` elements of
`sz` bytes. A vector with spare capacity can retain a larger allocation. The bound excludes the
capacity-overflow panic above `isize::MAX` bytes (idealisation I5).
Intent: the doc comment legacy_importer.rs:890-895 ("augments the former with entries from the
latter only if no equivalent entry is present ignoring the security level of enforcement"). -/
@[step]
theorem augment_legacy_characteristics_file_with_key_characteristics_spec
    (eqv : key_parameter.KeyParameterValue → key_parameter.KeyParameterValue → Bool)
    (heq : ∀ a b, valueEqInst.eq a b = ok (eqv a b))
    (hany : CoreSliceIterAnySpec
      (augClosure (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter)))
    (from_km legacy : alloc.vec.Vec key_parameter.KeyParameter)
    (sz : Std.Usize) (hsz : core.mem.size_of key_parameter.KeyParameter = ok sz)
    (hpos : 0 < sz.val)
    (hcap : max 4 (2 * (augmentList eqv from_km.val legacy.val).length) * sz.val ≤
      Std.Isize.max) :
    augment_legacy_characteristics_file_with_key_characteristics
        (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter) from_km legacy
      ⦃ (result : alloc.vec.Vec key_parameter.KeyParameter) =>
      result.val = augmentList eqv from_km.val legacy.val ⦄ := by
  have _hsz := hsz
  have hL : (augmentList eqv from_km.val legacy.val).length < Std.Usize.max := by
    have h1 : (augmentList eqv from_km.val legacy.val).length ≤
        max 4 (2 * (augmentList eqv from_km.val legacy.val).length) := by omega
    have h2 : max 4 (2 * (augmentList eqv from_km.val legacy.val).length) ≤
        max 4 (2 * (augmentList eqv from_km.val legacy.val).length) * sz.val :=
      Nat.le_mul_of_pos_right _ hpos
    have h3 : Std.Isize.max < (Std.Usize.max : Int) := by
      simp only [Std.Isize.max, Std.Usize.max, Std.Isize.numBits, Std.Usize.numBits,
        IScalarTy.Isize_numBits_eq, UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
    omega
  have hlp := augment_loop_spec eqv heq hany legacy.val legacy from_km rfl hL
  unfold augment_legacy_characteristics_file_with_key_characteristics
  have hi : (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter).into_iter
      legacy = ok legacy := rfl
  rw [hi]
  erw [Std.bind_ok]
  exact hlp

end keystore2.legacy_importer
