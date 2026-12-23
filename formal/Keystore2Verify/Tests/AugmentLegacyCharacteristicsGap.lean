/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.LegacyImporter.AugmentLegacyCharacteristics

/-!
# Regression test: `augment_legacy_characteristics_file_with_key_characteristics_spec`

When no element is pushed (in particular when `legacy` is empty or every entry repeats an existing
value), `augment_legacy_characteristics_file_with_key_characteristics` never calls `Vec::push` and
never needs a `core.mem.size_of` capacity bound; on empty inputs it also never compares parameter
values. The previous specification demanded both global `∀ a b, valueEqInst.eq` and an
unconditional `size_of` / capacity triple. The tightened specification scopes `heq` to the
scanned pairs `(y, legacy[j])` with `y ∈ augmentList eqv from_km.val (legacy.val.take j)` and
guards the `isize::MAX` byte capacity bound on an actual push
(`from_km.val.length < (augmentList eqv from_km.val legacy.val).length`).

This file proves:
1. `old_pre_fails_empty_eq` and `old_pre_fails_empty_size_of`: both parts of the previous
   precondition fail on empty inputs when an unused variant's equality fails or `size_of` fails.
2. `new_pre_holds_empty`: both tightened preconditions hold vacuously on empty inputs even under
   the same failing `eq` and `size_of` premises.
3. `new_spec_applies_empty`: the tightened spec applies directly to empty inputs with neither an
   equality premise nor a `size_of` premise, yielding `[]`.
4. `new_spec_applies_duplicate_no_push`: on a non-empty duplicate-only run, the tightened spec
   applies directly without any `size_of` premise or unused-variant equality premise, yielding
   `from_km` unchanged.
5. `new_hcap_rejects_push_when_size_of_fails`: when an element is actually pushed, the guarded
   capacity hypothesis still requires a valid `size_of` byte bound.
6. `premises_consistent`: a concrete model witnessing `IterAnyAssumption` jointly with a failing
   unused-variant equality and a failing `size_of`.
-/

namespace Keystore2Verify.Tests.AugmentLegacyCharacteristicsGap
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.LegacyImporter Keystore2Verify.RemoteProvisioning
open key_parameter.KeyParameterValue.Insts renaming
  CoreCmpPartialEqKeyParameterValue → valueEqInst
open legacy_importer.augment_legacy_characteristics_file_with_key_characteristics.closure.Insts
  renaming CoreOpsFunctionFnMutTupleShared0KeyParameterBool → augClosure

private def vecEmpty : alloc.vec.Vec key_parameter.KeyParameter :=
  alloc.vec.Vec.from [] (Nat.zero_le _)

private def kp256Tee : key_parameter.KeyParameter :=
  { value := .KeySize 256#i32, security_level := 1#i32 }

private def kp256Ks : key_parameter.KeyParameter :=
  { value := .KeySize 256#i32, security_level := 3#i32 }

private def vecOneTee : alloc.vec.Vec key_parameter.KeyParameter :=
  alloc.vec.Vec.from [kp256Tee] (by scalar_tac)

private def vecOneKs : alloc.vec.Vec key_parameter.KeyParameter :=
  alloc.vec.Vec.from [kp256Ks] (by scalar_tac)

private def trivEqv (_ _ : key_parameter.KeyParameterValue) : Bool := false

private def keySizeEqv :
    key_parameter.KeyParameterValue → key_parameter.KeyParameterValue → Bool
  | .KeySize a, .KeySize b => decide (a = b)
  | _, _ => false

/-- The previous global value-equality precondition fails on empty inputs whenever an unused
variant's equality fails. -/
theorem old_pre_fails_empty_eq
    (hfail : valueEqInst.eq (.KeyPurpose 0#i32) (.KeyPurpose 0#i32) = fail .panic) :
    ¬ (∀ a b, valueEqInst.eq a b = ok (trivEqv a b)) := by
  intro hold
  have h := hold (.KeyPurpose 0#i32) (.KeyPurpose 0#i32)
  rw [hfail] at h
  simp at h

/-- The previous unconditional capacity precondition fails on empty inputs whenever `size_of`
fails. -/
theorem old_pre_fails_empty_size_of
    (hsize_of : core.mem.size_of key_parameter.KeyParameter = fail .panic) :
    ¬ ∃ sz : Std.Usize,
        core.mem.size_of key_parameter.KeyParameter = ok sz ∧
        0 < sz.val ∧
        max 4 (2 * (augmentList trivEqv vecEmpty.val vecEmpty.val).length) * sz.val ≤
          Std.Isize.max := by
  rintro ⟨sz, hsz, -, -⟩
  simp [hsize_of] at hsz

/-- Both tightened preconditions hold vacuously on empty inputs, even when an unused variant's
equality fails and `size_of` fails. -/
theorem new_pre_holds_empty
    (_hfail : valueEqInst.eq (.KeyPurpose 0#i32) (.KeyPurpose 0#i32) = fail .panic)
    (_hsize_of : core.mem.size_of key_parameter.KeyParameter = fail .panic) :
    (∀ (j : Nat) (hj : j < vecEmpty.val.length),
      ∀ y ∈ augmentList trivEqv vecEmpty.val (vecEmpty.val.take j),
        valueEqInst.eq y.value vecEmpty.val[j].value =
          ok (trivEqv y.value vecEmpty.val[j].value)) ∧
    (vecEmpty.val.length < (augmentList trivEqv vecEmpty.val vecEmpty.val).length →
      ∃ sz : Std.Usize,
        core.mem.size_of key_parameter.KeyParameter = ok sz ∧
        0 < sz.val ∧
        max 4 (2 * (augmentList trivEqv vecEmpty.val vecEmpty.val).length) * sz.val ≤
          Std.Isize.max) := by
  refine ⟨fun _ hj => ?_, fun hlt => ?_⟩
  · simp only [vecEmpty, alloc.vec.Vec.from_val, List.length_nil, Nat.not_lt_zero] at hj
  · simp only [vecEmpty, alloc.vec.Vec.from_val, augmentList, List.length_nil, Nat.lt_irrefl] at hlt

/-- The tightened specification applies directly to empty inputs without any equality or `size_of`
premise and guarantees an empty output vector. -/
theorem new_spec_applies_empty
    (hany : CoreSliceIterAnySpec
      (augClosure (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter))) :
    legacy_importer.augment_legacy_characteristics_file_with_key_characteristics
        (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter) vecEmpty vecEmpty
      ⦃ (result : alloc.vec.Vec key_parameter.KeyParameter) => result.val = [] ⦄ := by
  refine WP.spec_mono
    (legacy_importer.augment_legacy_characteristics_file_with_key_characteristics_spec
      trivEqv hany vecEmpty vecEmpty
      (fun _ hj => by
        simp only [vecEmpty, alloc.vec.Vec.from_val, List.length_nil, Nat.not_lt_zero] at hj)
      (fun hlt => by
        simp only [vecEmpty, alloc.vec.Vec.from_val, augmentList, List.length_nil,
          Nat.lt_irrefl] at hlt)) ?_
  intro result hres
  simpa only [vecEmpty, alloc.vec.Vec.from_val, augmentList] using hres

/-- On a duplicate-only run where no element is pushed, the tightened specification applies
directly without any `size_of` premise or unused-variant equality premise. -/
theorem new_spec_applies_duplicate_no_push
    (hany : CoreSliceIterAnySpec
      (augClosure (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter))) :
    legacy_importer.augment_legacy_characteristics_file_with_key_characteristics
        (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter) vecOneTee vecOneKs
      ⦃ (result : alloc.vec.Vec key_parameter.KeyParameter) => result.val = [kp256Tee] ⦄ := by
  have haug : augmentList keySizeEqv [kp256Tee] [kp256Ks] = [kp256Tee] := by
    simp only [augmentList, List.any_cons, List.any_nil, kp256Tee, kp256Ks, keySizeEqv,
      decide_true, Bool.or_false, ↓reduceIte]
  refine WP.spec_mono
    (legacy_importer.augment_legacy_characteristics_file_with_key_characteristics_spec
      keySizeEqv hany vecOneTee vecOneKs ?_ ?_) ?_
  · intro j hj y hy
    have hj0 : j = 0 := by
      simp only [vecOneKs, alloc.vec.Vec.from_val, List.length_cons, List.length_nil] at hj
      omega
    subst hj0
    simp only [vecOneTee, vecOneKs, alloc.vec.Vec.from_val, List.take_zero, augmentList,
      List.mem_singleton] at hy
    subst hy
    simp only [vecOneKs, alloc.vec.Vec.from_val, List.getElem_cons_zero, kp256Tee, kp256Ks,
      keySizeEqv, valueEqInst.eq, key_parameter.KeyParameterValue.read_discriminant, ↓reduceIte,
      core.cmp.impls.PartialEqI32.eq, lift, decide_true]
  · intro hlt
    simp only [vecOneTee, vecOneKs, alloc.vec.Vec.from_val, haug, Nat.lt_irrefl] at hlt
  · intro result hres
    simpa only [vecOneTee, vecOneKs, alloc.vec.Vec.from_val, haug] using hres

/-- When an element is pushed, the push-guarded capacity precondition still rejects a failing
`size_of` rather than silently omitting the byte-capacity guard. -/
theorem new_hcap_rejects_push_when_size_of_fails
    (hsize_of : core.mem.size_of key_parameter.KeyParameter = fail .panic) :
    ¬ (vecEmpty.val.length < (augmentList trivEqv vecEmpty.val vecOneTee.val).length →
      ∃ sz : Std.Usize,
        core.mem.size_of key_parameter.KeyParameter = ok sz ∧
        0 < sz.val ∧
        max 4 (2 * (augmentList trivEqv vecEmpty.val vecOneTee.val).length) * sz.val ≤
          Std.Isize.max) := by
  intro hcap
  have hlt : vecEmpty.val.length < (augmentList trivEqv vecEmpty.val vecOneTee.val).length := by
    simp only [vecEmpty, vecOneTee, alloc.vec.Vec.from_val, augmentList, List.any_nil,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, List.length_nil, List.length_cons,
      Nat.zero_lt_succ]
  obtain ⟨sz, hsz, -, -⟩ := hcap hlt
  simp [hsize_of] at hsz

/-! ### Concrete consistency witness for the test premises -/

private def mIterAny {T F : Type} (inst : core.ops.function.FnMut F T Bool)
    (it : core.slice.iter.Iter T) (c : F) : Result (Bool × core.slice.iter.Iter T) :=
  let rec go (idx fuel : Nat) (s : F) : Result (Bool × core.slice.iter.Iter T) :=
    match fuel with
    | 0 => ok (false, { it with i := idx })
    | fuel' + 1 =>
      match (List.drop idx it.slice.val).head? with
      | none => ok (false, { it with i := idx })
      | some x => do
        let (b, s') ← inst.call_mut s x
        if b then ok (true, { it with i := idx + 1 })
        else go (idx + 1) fuel' s'
  go it.i (List.drop it.i it.slice.val).length c

private theorem mIterAny_go_spec {T F : Type} (inst : core.ops.function.FnMut F T Bool)
    (it : core.slice.iter.Iter T) (c : F) (p : T → Bool) :
    ∀ (l : List T) (idx : Nat),
      List.drop idx it.slice.val = l →
      (∀ x ∈ l, inst.call_mut c x = ok (p x, c)) →
      ∃ it', mIterAny.go inst it idx l.length c = ok (l.any p, it') ∧
        List.drop it'.i it'.slice.val = (l.dropWhile (fun x => !p x)).drop 1
  | [], idx, hdrop, _ => by
    refine ⟨{ it with i := idx }, by simp only [mIterAny.go, List.length_nil, List.any_nil], ?_⟩
    simpa only [List.dropWhile_nil, List.drop_nil] using hdrop
  | x :: xs, idx, hdrop, hp => by
    have hx : inst.call_mut c x = ok (p x, c) := hp x (List.mem_cons_self ..)
    have hdrop1 : List.drop (idx + 1) it.slice.val = xs := by
      have h1 : (List.drop idx it.slice.val).drop 1 = xs := by
        rw [hdrop]; simp only [List.drop_succ_cons, List.drop_zero]
      simpa only [List.drop_drop, Nat.add_comm] using h1
    cases hpx : p x with
    | true =>
      rw [hpx] at hx
      refine ⟨{ it with i := idx + 1 }, ?_, ?_⟩
      · simp only [mIterAny.go, List.length_cons, hdrop, List.head?_cons, hx, bind_ok,
          uncurry_apply_pair, ↓reduceIte, List.any_cons, hpx, Bool.true_or]
      · simpa only [List.dropWhile_cons, hpx, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.drop_succ_cons, List.drop_zero] using hdrop1
    | false =>
      rw [hpx] at hx
      obtain ⟨it', hit', hrest⟩ :=
        mIterAny_go_spec inst it c p xs (idx + 1) hdrop1
          (fun y hy => hp y (List.mem_cons_of_mem x hy))
      refine ⟨it', ?_, ?_⟩
      · simp only [mIterAny.go, List.length_cons, hdrop, List.head?_cons, hx, bind_ok,
          uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hit', List.any_cons, hpx,
          Bool.false_or]
      · simpa only [List.dropWhile_cons, hpx, Bool.not_false, ↓reduceIte] using hrest

/-- Joint consistency witness: `IterAnyAssumption` holds for the concrete iterator model alongside
a failing unused-variant equality and a failing `size_of`. -/
theorem premises_consistent :
    let inst := augClosure (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter)
    let mEq : key_parameter.KeyParameterValue → key_parameter.KeyParameterValue → Result Bool :=
      fun _ _ => fail .panic
    let mSizeOf : Type → Result Std.Usize := fun _ => fail .panic
    IterAnyAssumption inst (mIterAny inst) ∧
    mEq (.KeyPurpose 0#i32) (.KeyPurpose 0#i32) = fail .panic ∧
    mSizeOf key_parameter.KeyParameter = fail .panic :=
  ⟨fun _ it c p hp => mIterAny_go_spec _ it c p (List.drop it.i it.slice.val) it.i rfl hp, rfl, rfl⟩

end Keystore2Verify.Tests.AugmentLegacyCharacteristicsGap
