/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Utils.KeyCharacteristicsToInternal

/-!
# Regression test: `key_characteristics_to_internal_spec` on empty input

When `key_characteristics` has no authorizations (in particular, the empty vector),
`key_characteristics_to_internal` performs no allocation and never calls `core.mem.size_of`.
The previous specification unconditionally demanded `core.mem.size_of KeyParameter = ok sz`,
`0 < sz.val`, and `max 4 (2 * n) * sz.val ≤ Isize.max` even on the empty vector, rejecting runs
where `size_of` is unspecified or fails. The tightened specification guards the capacity premise
by `flatMap authorizations ≠ []`, so it applies directly to the empty input without any `size_of`
assumption.

This file proves:
1. `old_pre_fails_empty`: the previous capacity precondition fails on `emptyInput` when
   `core.mem.size_of key_parameter.KeyParameter = fail Error.panic`.
2. `new_pre_holds_empty`: the tightened capacity precondition holds on `emptyInput` (even under
   the same `size_of` premise).
3. `new_spec_applies_empty`: the tightened `key_characteristics_to_internal_spec` applies to
   `emptyInput` with no `size_of` premise at all, yielding an empty output vector.
4. `premises_consistent`: a concrete total model witnessing that the five external-function
   contract assumptions (`MapDefaultAssumption`, `MapNextAssumption`, `FlatMapDefaultAssumption`,
   `FlatMapNextAssumption`, `ValueFromKmParamAssumption`) hold jointly with
   `size_of KeyParameter = fail Error.panic`.
-/

namespace Keystore2Verify.Tests.UtilsKeyCharacteristicsToInternalEmptyGap
open Aeneas Aeneas.Std Result
open keystore2 keystore2.utils
open Keystore2Verify.Utils
open utils.key_characteristics_to_internal
open core.iter.adapters
open alloc.vec
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open closure.closure.Insts renaming CoreOpsFunctionFnMutTupleKeyParameterKeyParameter → innerFnMut

/-- Empty input vector of KeyMint `KeyCharacteristics`. -/
def emptyInput : Vec KeyCharacteristics.KeyCharacteristics :=
  Vec.from [] (by simp only [List.length_nil]; exact Nat.zero_le _)

/-- Previous unconditional capacity precondition of `key_characteristics_to_internal_spec`
instantiated at `emptyInput`. -/
theorem old_pre_fails_empty
    (hsize_of : core.mem.size_of key_parameter.KeyParameter = fail Error.panic) :
    ¬ ∃ sz : Std.Usize,
        core.mem.size_of key_parameter.KeyParameter = ok sz ∧
        0 < sz.val ∧
        max 4 (2 * (emptyInput.val.flatMap (fun kc => kc.authorizations.val)).length) *
          sz.val ≤ Std.Isize.max := by
  rintro ⟨sz, hsz, -, -⟩
  simp [hsize_of] at hsz

/-- Tightened guarded capacity precondition of `key_characteristics_to_internal_spec` holds
unconditionally at `emptyInput` (including when `size_of` fails). -/
theorem new_pre_holds_empty
    (_hsize_of : core.mem.size_of key_parameter.KeyParameter = fail Error.panic) :
    emptyInput.val.flatMap (fun kc => kc.authorizations.val) ≠ [] →
      ∃ sz : Std.Usize,
        core.mem.size_of key_parameter.KeyParameter = ok sz ∧
        0 < sz.val ∧
        max 4 (2 * (emptyInput.val.flatMap (fun kc => kc.authorizations.val)).length) *
          sz.val ≤ Std.Isize.max := by
  intro hne
  exact (hne (by simp only [emptyInput, Vec.from_val, List.flatMap_nil])).elim

/-- The tightened specification applies directly to `emptyInput` without any `size_of`
hypothesis and guarantees an empty output vector. -/
theorem new_spec_applies_empty
    (srcI : KcInner → into_iter.IntoIter KeyParameter.KeyParameter)
    (fnI : KcInner → closure.closure)
    (src : KcFlatMap → into_iter.IntoIter KeyCharacteristics.KeyCharacteristics)
    (fn : KcFlatMap → closure) (front : KcFlatMap → Option KcInner) (valid : KcFlatMap → Prop)
    (hmapDef : MapDefaultSpec innerFnMut srcI fnI) (hmapNext : MapNextSpec innerFnMut srcI fnI)
    (hflatDef : FlatMapDefaultSpec src fn front valid)
    (hflatNext : FlatMapNextSpec src fn front valid)
    (hconv : Keystore2Verify.KeyParameter.ValueFromKmParamContract) :
    key_characteristics_to_internal emptyInput
      ⦃ (result : Vec key_parameter.KeyParameter) => result.val = [] ⦄ := by
  refine WP.spec_mono
    (key_characteristics_to_internal_spec emptyInput srcI fnI src fn front valid
      hmapDef hmapNext hflatDef hflatNext hconv
      (fun hne => (hne (by simp only [emptyInput, Vec.from_val, List.flatMap_nil])).elim)) ?_
  intro result hrel
  simp only [emptyInput, Vec.from_val, List.flatMap_nil] at hrel
  exact List.forall₂_nil_left_iff.mp hrel

/-! ### Concrete consistency witness for the test premises -/

/-- Concrete state representation for `FlatMap` used to witness joint satisfiability of the
contract hypotheses alongside `size_of _ = fail Error.panic`. -/
private structure ModelFlatMap (I U F B J : Type) where
  iter : I
  f : F
  front : Option J

private def mMapDefault {Self B F Item : Type}
    (_ : core.iter.traits.iterator.Iterator Self Item)
    (_ : core.ops.function.FnMut F Item B) (s : Self) (f : F) :
    Result (map.Map Self F) :=
  ok { iter := s, f := f }

private def mMapNext {B I F Item : Type}
    (iterInst : core.iter.traits.iterator.Iterator I Item)
    (fnInst : core.ops.function.FnMut F Item B) (m : map.Map I F) :
    Result (Option B × map.Map I F) :=
  Std.bind (iterInst.next m.iter) fun p =>
    match p with
    | (none, i') => ok (none, { iter := i', f := m.f })
    | (some x, i') =>
      Std.bind (fnInst.call_mut m.f x) fun q =>
        ok (some q.1, { iter := i', f := q.2 })

private def mFlatMapDefault {Self U F B J Item : Type}
    (_ : core.iter.traits.iterator.Iterator Self Item)
    (_ : core.iter.traits.collect.IntoIterator U B J)
    (_ : core.ops.function.FnMut F Item U) (s : Self) (f : F) :
    Result (ModelFlatMap Self U F B J) :=
  ok { iter := s, f := f, front := none }

private def mFlatMapNext {I U F B J Item : Type}
    (iterInst : core.iter.traits.iterator.Iterator I Item)
    (intoInst : core.iter.traits.collect.IntoIterator U B J)
    (fnInst : core.ops.function.FnMut F Item U) (m0 : ModelFlatMap I U F B J) :
    Result (Option B × ModelFlatMap I U F B J) :=
  loop (fun m =>
    match m.front with
    | some j =>
      Std.bind (intoInst.iteratorInst.next j) fun p =>
        match p with
        | (some y, j') => ok (.done (some y, { iter := m.iter, f := m.f, front := some j' }))
        | (none, _) => ok (.cont { iter := m.iter, f := m.f, front := none })
    | none =>
      Std.bind (iterInst.next m.iter) fun p =>
        match p with
        | (none, i') => ok (.done (none, { iter := i', f := m.f, front := none }))
        | (some x, i') =>
          Std.bind (fnInst.call_mut m.f x) fun q =>
            Std.bind (intoInst.into_iter q.1) fun j =>
              ok (.cont { iter := i', f := q.2, front := some j })) m0

private theorem mFlatMapNext_unfold {I U F B J Item : Type}
    (iterInst : core.iter.traits.iterator.Iterator I Item)
    (intoInst : core.iter.traits.collect.IntoIterator U B J)
    (fnInst : core.ops.function.FnMut F Item U) (m : ModelFlatMap I U F B J) :
    mFlatMapNext iterInst intoInst fnInst m =
      match m.front with
      | some j =>
        Std.bind (intoInst.iteratorInst.next j) fun p =>
          match p with
          | (some y, j') => ok (some y, { iter := m.iter, f := m.f, front := some j' })
          | (none, _) =>
            mFlatMapNext iterInst intoInst fnInst { iter := m.iter, f := m.f, front := none }
      | none =>
        Std.bind (iterInst.next m.iter) fun p =>
          match p with
          | (none, i') => ok (none, { iter := i', f := m.f, front := none })
          | (some x, i') =>
            Std.bind (fnInst.call_mut m.f x) fun q =>
              Std.bind (intoInst.into_iter q.1) fun j =>
                mFlatMapNext iterInst intoInst fnInst
                  { iter := i', f := q.2, front := some j } := by
  unfold mFlatMapNext
  rw [loop]
  cases m.front with
  | some j =>
    rw [Aeneas.Std.bind_assoc]
    congr 1; funext p; rcases p with ⟨o, j'⟩; cases o <;> rw [bind_ok]
  | none =>
    rw [Aeneas.Std.bind_assoc]
    congr 1; funext p; rcases p with ⟨o, i'⟩
    cases o with
    | none => rw [bind_ok]
    | some x =>
      rw [Aeneas.Std.bind_assoc]
      congr 1; funext q
      rw [Aeneas.Std.bind_assoc]
      congr 1; funext j; rw [bind_ok]

private theorem exists_decodesTo (kp : KeyParameter.KeyParameter) :
    ∃ v : key_parameter.KeyParameterValue, Keystore2Verify.KeyParameter.DecodesTo kp v := by
  by_cases h : ∃ v, Keystore2Verify.KeyParameter.Fits kp v
  · obtain ⟨v, hv⟩ := h
    exact ⟨v, Or.inl hv⟩
  · exact ⟨.Invalid, Or.inr ⟨rfl, fun w hw => h ⟨w, hw⟩⟩⟩

private noncomputable def mFromKm (kp : KeyParameter.KeyParameter) :
    Result key_parameter.KeyParameterValue :=
  ok (Classical.choose (exists_decodesTo kp))

private def mSizeOfFail : Type → Result Std.Usize := fun _ => fail Error.panic

/-- Joint consistency witness: there exist implementations of the opaque iterator adapters,
parameter conversion, and `size_of` satisfying every external-function contract of
`key_characteristics_to_internal_spec` together with `size_of KeyParameter = fail Error.panic`. -/
theorem premises_consistent :
    let innerFn : core.ops.function.FnMut closure.closure KeyParameter.KeyParameter
        key_parameter.KeyParameter :=
      { FnOnceInst :=
          { call_once := fun c kp => do
              let kpv ← mFromKm kp
              key_parameter.KeyParameter.new kpv c },
        call_mut := fun c kp => do
          let kpv ← mFromKm kp
          let res ← key_parameter.KeyParameter.new kpv c
          ok (res, c) }
    let innerIter : core.iter.traits.iterator.Iterator KcInner key_parameter.KeyParameter :=
      { next := mMapNext (core.iter.traits.iterator.IteratorVecIntoIter KeyParameter.KeyParameter)
          innerFn }
    let outerFn : core.ops.function.FnMut closure KeyCharacteristics.KeyCharacteristics KcInner :=
      { FnOnceInst :=
          { call_once := fun _ kc => do
              let ii ← IntoIteratorVec.into_iter kc.authorizations
              mMapDefault (core.iter.traits.iterator.IteratorVecIntoIter KeyParameter.KeyParameter)
                innerFn ii kc.securityLevel },
        call_mut := fun c kc => do
          let ii ← IntoIteratorVec.into_iter kc.authorizations
          let m ← mMapDefault
            (core.iter.traits.iterator.IteratorVecIntoIter KeyParameter.KeyParameter)
            innerFn ii kc.securityLevel
          ok (m, c) }
    MapDefaultAssumption (fun m : KcInner => m.iter) (fun m => m.f)
      (mMapDefault (core.iter.traits.iterator.IteratorVecIntoIter KeyParameter.KeyParameter)
        innerFn) ∧
    MapNextAssumption (fun m : KcInner => m.iter) (fun m => m.f)
      innerFn.call_mut innerIter.next ∧
    FlatMapDefaultAssumption
      (fun m : ModelFlatMap (into_iter.IntoIter KeyCharacteristics.KeyCharacteristics)
          KcInner closure key_parameter.KeyParameter KcInner => m.iter)
      (fun m => m.f) (fun m => m.front) (fun _ => True)
      (mFlatMapDefault
        (core.iter.traits.iterator.IteratorVecIntoIter KeyCharacteristics.KeyCharacteristics)
        (core.iter.traits.collect.IntoIterator.Blanket innerIter) outerFn) ∧
    FlatMapNextAssumption
      (fun m : ModelFlatMap (into_iter.IntoIter KeyCharacteristics.KeyCharacteristics)
          KcInner closure key_parameter.KeyParameter KcInner => m.iter)
      (fun m => m.f) (fun m => m.front) (fun _ => True) (fun _ => True)
      outerFn.call_mut innerIter.next
      (mFlatMapNext
        (core.iter.traits.iterator.IteratorVecIntoIter KeyCharacteristics.KeyCharacteristics)
        (core.iter.traits.collect.IntoIterator.Blanket innerIter) outerFn) ∧
    Keystore2Verify.KeyParameter.ValueFromKmParamAssumption mFromKm ∧
    mSizeOfFail key_parameter.KeyParameter = fail Error.panic := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro i f; exact ⟨{ iter := i, f := f }, rfl, rfl, rfl⟩
  · intro m i'
    refine ⟨?_, ?_, ?_⟩
    · intro x hi y f' hf
      dsimp only at hi hf
      refine ⟨{ iter := i', f := f' }, ?_, rfl, rfl⟩
      simp only [mMapNext, hi, hf, bind_ok]
    · intro x e hi hf
      dsimp only at hi hf
      simp only [mMapNext, hi, hf, bind_ok, bind_fail]
    · intro hi
      dsimp only at hi
      refine ⟨{ iter := i', f := m.f }, ?_, rfl, rfl⟩
      simp only [mMapNext, hi, bind_ok]
  · intro i f; exact ⟨{ iter := i, f := f, front := none }, rfl, rfl, rfl, rfl, trivial⟩
  · intro m _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hf y j' hj
      dsimp only at hf hj
      refine ⟨{ iter := m.iter, f := m.f, front := some j' }, ?_, rfl, rfl, rfl, trivial⟩
      rw [mFlatMapNext_unfold, hf]; simp only [hj, bind_ok]
    · intro j hf j' hj _
      dsimp only at hf hj
      refine ⟨{ iter := m.iter, f := m.f, front := none }, rfl, rfl, rfl, trivial, ?_⟩
      rw [mFlatMapNext_unfold, hf]; simp only [hj, bind_ok]
    · intro j e hf hj
      dsimp only at hf hj
      rw [mFlatMapNext_unfold, hf]; simp only [hj, bind_fail]
    · intro hf i' hi
      dsimp only at hf hi
      refine ⟨{ iter := i', f := m.f, front := none }, ?_, rfl, rfl, rfl, trivial⟩
      rw [mFlatMapNext_unfold, hf]; simp only [hi, bind_ok]
    · intro hf x i' e hi hc
      dsimp only at hf hi
      simp only [IntoIteratorVec.into_iter, mMapDefault] at hc
      erw [bind_ok, bind_ok] at hc
      simp at hc
    · intro hf x i' hi j f' hc
      dsimp only at hf hi
      simp only [IntoIteratorVec.into_iter, mMapDefault] at hc
      erw [bind_ok, bind_ok] at hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
      refine ⟨ModelFlatMap.mk i' m.f (some (map.Map.mk x.authorizations x.securityLevel)),
        rfl, rfl, rfl, trivial, ?_⟩
      rw [mFlatMapNext_unfold, hf]
      simp only [hi, bind_ok, IntoIteratorVec.into_iter, mMapDefault,
        core.iter.traits.collect.IntoIterator.Blanket.into_iter]
      erw [bind_ok, bind_ok]
  · intro kp
    exact ⟨Classical.choose (exists_decodesTo kp), rfl, Classical.choose_spec (exists_decodesTo kp)⟩

end Keystore2Verify.Tests.UtilsKeyCharacteristicsToInternalEmptyGap
