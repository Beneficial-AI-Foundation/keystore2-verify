/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Specs.Defs.Utils
import Keystore2Verify.Specs.Defs.KeyParameter

/-!
# Spec theorems for `keystore2::utils::key_characteristics_to_internal`

`key_characteristics_to_internal` converts the key characteristics that KeyMint returns into the
internal representation: the parameters of all the entries, each tagged with the security level
of its entry. The statements give the flattened result, and the outer closure of its `flat_map`.

Source: "keystore2/src/utils.rs"
-/

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open Keystore2Verify.Utils
open utils.key_characteristics_to_internal
open core.iter.adapters
open alloc.vec
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open closure.closure.Insts renaming CoreOpsFunctionFnMutTupleKeyParameterKeyParameter → innerFnMut

/-- **Spec theorem for `keystore2::utils::key_characteristics_to_internal`**

conditional: `key_characteristics_to_internal` returns the parameters of all the entries of
`key_characteristics`, entry by entry in order and, within an entry, in the order of its
`authorizations`. The parameter made from an authorization `kp` of an entry `kc` has the security
level of `kc` and the value that `kp` decodes to (`DecodesTo`): the variant whose tag and union
arm `kp` carries, or `Invalid` when no variant of keystore2 fits `kp`. An empty input gives an
empty result.
Hypotheses: the assumptions about external functions `MapDefaultSpec`, `MapNextSpec` (inner
`map`, with the observations `srcI` and `fnI`), `FlatMapDefaultSpec` and `FlatMapNextSpec`
(`flat_map`, with the observations `src`, `fn` and `front`, and the predicate `valid` of
forward-iteration states); the contract for the conversion `From<KeyParameter>` for
`KeyParameterValue`, which the extraction leaves opaque; and, when the flattened authorizations
are non-empty, that there is a positive size `sz` of `KeyParameter` (`size_of`) such that room
for `max 4 (2 * n)` parameters fits in `isize::MAX` bytes, where `n` is the total number of
authorizations across all entries (`hcap`): when at least one element is collected, `collect`
starts with room for at least 4 parameters and grows to at least double its capacity, so it never
asks for more, and above `isize::MAX` bytes Rust panics with a capacity overflow, which the model
does not represent (idealisation I5). When there are no authorizations to collect, no allocation
occurs and `hcap` holds vacuously. The assumptions about `flat_map` and its `next` are those of
this call, with its outer closure and its inner iterator.
Intent: the doc comment of `key_characteristics_to_internal` (utils.rs:243-244: it converts the key
characteristics returned by KeyMint into the internal representation), with every parameter
tagged by the security level of its entry (security_level.rs:174); the conversion of each
authorization with the tag mapping and the `Invalid` fallback of key_parameter.rs:545-555. -/
@[step]
theorem key_characteristics_to_internal_spec
    (key_characteristics : Vec KeyCharacteristics.KeyCharacteristics)
    (srcI : KcInner → into_iter.IntoIter KeyParameter.KeyParameter)
    (fnI : KcInner → closure.closure)
    (src : KcFlatMap → into_iter.IntoIter KeyCharacteristics.KeyCharacteristics)
    (fn : KcFlatMap → closure) (front : KcFlatMap → Option KcInner) (valid : KcFlatMap → Prop)
    (hmapDef : MapDefaultSpec innerFnMut srcI fnI) (hmapNext : MapNextSpec innerFnMut srcI fnI)
    (hflatDef : FlatMapDefaultSpec src fn front valid)
    (hflatNext : FlatMapNextSpec src fn front valid)
    (hconv : Keystore2Verify.KeyParameter.ValueFromKmParamContract)
    (hcap :
      key_characteristics.val.flatMap (fun kc => kc.authorizations.val) ≠ [] →
        ∃ sz : Std.Usize,
          core.mem.size_of key_parameter.KeyParameter = ok sz ∧
          0 < sz.val ∧
          max 4
              (2 * (key_characteristics.val.flatMap (fun kc => kc.authorizations.val)).length) *
            sz.val ≤ Std.Isize.max) :
    key_characteristics_to_internal key_characteristics
      ⦃ (result : Vec key_parameter.KeyParameter) =>
      List.Forall₂ (fun (ckp : KeyCharacteristics.KeyCharacteristics × KeyParameter.KeyParameter)
          (r : key_parameter.KeyParameter) =>
        Keystore2Verify.KeyParameter.DecodesTo ckp.2 r.value ∧
          r.security_level = ckp.1.securityLevel)
        (key_characteristics.val.flatMap
          (fun kc => (kc.authorizations).val.map (fun kp => (kc, kp)))) result.val ⦄ := by
  let outer := open closure.Insts in
    CoreOpsFunctionFnMutTupleKeyCharacteristicsMapIntoIterKeyParameterGlobalclosure
  let iter := flatten.FlatMap.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorVecIntoIter KeyCharacteristics.KeyCharacteristics)
    (core.iter.traits.collect.IntoIterator.Blanket kcInnerIter) outer
  let rel (p : KeyCharacteristics.KeyCharacteristics × KeyParameter.KeyParameter)
      (k : key_parameter.KeyParameter) :=
    Keystore2Verify.KeyParameter.DecodesTo p.2 k.value ∧ k.security_level = p.1.securityLevel
  let pairs (kc : KeyCharacteristics.KeyCharacteristics) (xs : List KeyParameter.KeyParameter) :=
    xs.map (fun x => (kc, x))
  let entries (ks : List KeyCharacteristics.KeyCharacteristics) :=
    ks.flatMap (fun kc => pairs kc kc.authorizations.val)
  have sameNext (m m' : KcFlatMap) (acc : List key_parameter.KeyParameter)
      (h : iter.next m = iter.next m') :
      FromIteratorVec.iterToList iter m acc = FromIteratorVec.iterToList iter m' acc := by
    conv_lhs => rw [FromIteratorVec.iterToList]
    conv_rhs => rw [FromIteratorVec.iterToList]
    rw [h]
  have pending (kc : KeyCharacteristics.KeyCharacteristics)
      (ks : List KeyCharacteristics.KeyCharacteristics)
      (resume : ∀ m acc, (src m).val = ks → front m = none → valid m →
        ∃ ys, FromIteratorVec.iterToList iter m acc = ok (acc.reverse ++ ys) ∧
          List.Forall₂ rel (entries ks) ys)
      (xs : List KeyParameter.KeyParameter) :
      ∀ m j acc, (src m).val = ks → front m = some j → valid m →
        (srcI j).val = xs → fnI j = kc.securityLevel →
        ∃ ys, FromIteratorVec.iterToList iter m acc = ok (acc.reverse ++ ys) ∧
          List.Forall₂ rel (pairs kc xs ++ entries ks) ys := by
    induction xs with
    | nil =>
      intro m j acc hs hf hv hi _
      have hnone : into_iter.IteratorIntoIter.next (srcI j) = ok (none, srcI j) := by
        unfold into_iter.IteratorIntoIter.next
        split <;> first | rfl | simp_all
      obtain ⟨j', hj', -, -⟩ := (hmapNext j (srcI j)).2.2 hnone
      obtain ⟨m', hs', -, hf', hv', hm'⟩ := (hflatNext m hv).2.1 j hf j' hj' trivial
      obtain ⟨ys, hy, hrel⟩ := resume m' acc (hs' ▸ hs) hf' hv'
      exact ⟨ys, (sameNext m m' acc hm').trans hy, hrel⟩
    | cons x xs ih =>
      intro m j acc hs hf hv hi hlevel
      let tail : into_iter.IntoIter KeyParameter.KeyParameter :=
        Vec.from xs (by
          have hb := (srcI j).property; rw [hi] at hb; simpa using Nat.le_of_succ_le hb)
      have hsnext : into_iter.IteratorIntoIter.next (srcI j) = ok (some x, tail) := by
        unfold into_iter.IteratorIntoIter.next
        split
        · rename_i heq
          have h := heq.symm.trans hi
          cases h
        · rename_i hd tl heq
          obtain ⟨rfl, rfl⟩ := List.cons.inj (heq.symm.trans hi)
          rfl
      obtain ⟨value, hvalue, hdecode⟩ := hconv x
      let y : key_parameter.KeyParameter := { value := value, security_level := kc.securityLevel }
      have hc : innerFnMut.call_mut (fnI j) x = ok (y, kc.securityLevel) := by
        open utils.key_characteristics_to_internal.closure.closure.Insts in
        unfold CoreOpsFunctionFnMutTupleKeyParameterKeyParameter.call_mut
        simp [core.convert.IntoFrom.into, hvalue, hlevel, key_parameter.KeyParameter.new, y]
      obtain ⟨j', hj', hi', hlevel'⟩ := (hmapNext j tail).1 x hsnext y _ hc
      obtain ⟨m', hstep, hs', -, hf', hv'⟩ := (hflatNext m hv).1 j hf y j' hj'
      have htail : (srcI j').val = xs := by rw [hi']; exact Vec.from_val _ _
      obtain ⟨ys, hy, hrel⟩ := ih m' j' (y :: acc) (hs' ▸ hs) hf' hv' htail hlevel'
      refine ⟨y :: ys, ?_, .cons ⟨hdecode, rfl⟩ hrel⟩
      rw [FromIteratorVec.iterToList]
      have hnext : iter.next m = ok (some y, m') := hstep
      erw [hnext, bind_ok]
      change FromIteratorVec.iterToList iter m' (y :: acc) = ok (acc.reverse ++ y :: ys)
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hy
  have walk (ks : List KeyCharacteristics.KeyCharacteristics) :
      ∀ m acc, (src m).val = ks → front m = none → valid m →
        ∃ ys, FromIteratorVec.iterToList iter m acc = ok (acc.reverse ++ ys) ∧
          List.Forall₂ rel (entries ks) ys := by
    induction ks with
    | nil =>
      intro m acc hs hf hv
      have hnone : into_iter.IteratorIntoIter.next (src m) = ok (none, src m) := by
        unfold into_iter.IteratorIntoIter.next
        split <;> first | rfl | simp_all
      obtain ⟨m', hnext, -, -, -, -⟩ := (hflatNext m hv).2.2.2.1 hf (src m) hnone
      refine ⟨[], ?_, .nil⟩
      rw [FromIteratorVec.iterToList]
      have hstep : iter.next m = ok (none, m') := hnext
      simp [hstep]
    | cons kc ks ih =>
      intro m acc hs hf hv
      let tail : into_iter.IntoIter KeyCharacteristics.KeyCharacteristics :=
        Vec.from ks (by
          have hb := (src m).property; rw [hs] at hb; simpa using Nat.le_of_succ_le hb)
      have hsnext : into_iter.IteratorIntoIter.next (src m) = ok (some kc, tail) := by
        unfold into_iter.IteratorIntoIter.next
        split
        · rename_i heq
          have h := heq.symm.trans hs
          cases h
        · rename_i hd tl heq
          obtain ⟨rfl, rfl⟩ := List.cons.inj (heq.symm.trans hs)
          rfl
      obtain ⟨j, hj, hi, hlevel⟩ := hmapDef kc.authorizations kc.securityLevel
      have hc : outer.call_mut (fn m) kc = ok (j, fn m) := by
        open utils.key_characteristics_to_internal.closure.Insts in
        change
          CoreOpsFunctionFnMutTupleKeyCharacteristicsMapIntoIterKeyParameterGlobalclosure.call_mut
            (fn m) kc = _
        open utils.key_characteristics_to_internal.closure.Insts in
        unfold
          CoreOpsFunctionFnMutTupleKeyCharacteristicsMapIntoIterKeyParameterGlobalclosure.call_mut
        erw [IntoIteratorVec.into_iter, bind_ok, hj, bind_ok]
      obtain ⟨m', hs', -, hf', hv', hstep⟩ :=
        (hflatNext m hv).2.2.2.2.2 hf kc tail hsnext j (fn m) hc
      obtain ⟨ys, hy, hrel⟩ :=
        pending kc ks ih kc.authorizations.val m' j acc
          (by rw [hs']; exact Vec.from_val _ _) hf' hv'
          (congrArg (fun it : into_iter.IntoIter _ => it.val) hi) hlevel
      exact ⟨ys, (sameNext m m' acc hstep).trans hy, hrel⟩
  obtain ⟨m, hm, hs, -, hf, hv⟩ := hflatDef key_characteristics ()
  obtain ⟨ys, hy, hrel⟩ :=
    walk key_characteristics.val m [] (congrArg (fun it : into_iter.IntoIter _ => it.val) hs) hf hv
  have hlen : (entries key_characteristics.val).length =
      (key_characteristics.val.flatMap (fun kc => kc.authorizations.val)).length := by
    generalize key_characteristics.val = ks
    induction ks with
    | nil => rfl
    | cons kc ks ih => simp [entries, pairs, List.length_flatMap, List.length_map] at ih ⊢
  have hb : ys.length ≤ Usize.max := by
    rw [← hrel.length_eq, hlen]
    by_cases hempty : key_characteristics.val.flatMap (fun kc => kc.authorizations.val) = []
    · simp only [hempty, List.length_nil]
      exact Nat.zero_le _
    · obtain ⟨sz, -, hpos, hbound⟩ := hcap hempty
      have hmono := Nat.le_mul_of_pos_right (max 4 (2 *
        (key_characteristics.val.flatMap (fun kc => kc.authorizations.val)).length)) hpos
      have hmax := Nat.le_max_right 4 (2 *
        (key_characteristics.val.flatMap (fun kc => kc.authorizations.val)).length)
      have hsize : Std.Isize.max ≤ Std.Usize.max := by
        rcases System.Platform.numBits_eq with h | h <;>
          simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]
      omega
  unfold key_characteristics_to_internal
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr
    (rfl : IntoIteratorVec.into_iter key_characteristics = ok key_characteristics) as ⟨ii, hii⟩
  subst ii
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hm as ⟨m', hm'⟩
  subst m'
  unfold core.iter.traits.iterator.Iterator.collect.default
  change FromIteratorVec.from_iter (core.iter.traits.collect.IntoIterator.Blanket iter) m ⦃ _ ⦄
  unfold FromIteratorVec.from_iter
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr
    (rfl : (core.iter.traits.collect.IntoIterator.Blanket iter).into_iter m = ok m) as ⟨it, hit⟩
  subst it
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hy as ⟨ys', hys'⟩
  subst ys'
  simp only [List.reverse_nil, List.nil_append, hb, ↓reduceDIte, WP.spec_ok, Vec.from_val]
  exact hrel

end keystore2.utils

namespace keystore2.utils.key_characteristics_to_internal.closure.Insts
namespace CoreOpsFunctionFnMutTupleKeyCharacteristicsMapIntoIterKeyParameterGlobalclosure
open Aeneas Aeneas.Std Result
open Keystore2Verify.Utils
open core.iter.adapters
open alloc.vec
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open utils.key_characteristics_to_internal.closure.closure.Insts renaming
  CoreOpsFunctionFnMutTupleKeyParameterKeyParameter → innerFnMut

/-- **Spec theorem for
`keystore2::utils::key_characteristics_to_internal::{impl core::ops::function::FnMut<(
android_hardware_security_keymint::aidl::android::hardware::security::keymint::
KeyCharacteristics::KeyCharacteristics,),
core::iter::adapters::map::Map<alloc::vec::into_iter::IntoIter<
android_hardware_security_keymint::aidl::android::hardware::security::keymint::
KeyParameter::KeyParameter, alloc::alloc::Global>,
keystore2::utils::key_characteristics_to_internal::{closure}::{closure}>> for
keystore2::utils::key_characteristics_to_internal::{closure}}::call_mut`**

conditional: the outer closure of `key_characteristics_to_internal` (utils.rs:250-256), called
on an entry `kc`, returns the `map` adapter over the iterator of the authorizations of `kc` whose
closure holds the security level of `kc`, and keeps its own state `()` (it captures nothing). The
iterator of a vector is the vector itself in the model. Hypothesis: the assumption about
`Iterator::map` (`MapDefaultSpec`, with the observations `srcI` and `fnI`).
Intent: the code utils.rs:251-255 (`sec_level` is the security level of the entry, and each
authorization of the entry is mapped by the inner closure, which captures `sec_level`) and the doc
comment utils.rs:243-244 (the key characteristics returned by KeyMint in the internal
representation). -/
@[step]
theorem call_mut_spec (kc : KeyCharacteristics.KeyCharacteristics)
    (srcI : map.Map (into_iter.IntoIter KeyParameter.KeyParameter)
        utils.key_characteristics_to_internal.closure.closure →
      into_iter.IntoIter KeyParameter.KeyParameter)
    (fnI : map.Map (into_iter.IntoIter KeyParameter.KeyParameter)
        utils.key_characteristics_to_internal.closure.closure →
      utils.key_characteristics_to_internal.closure.closure)
    (hmapDef : MapDefaultSpec innerFnMut srcI fnI) :
    call_mut () kc
      ⦃ (result : map.Map (into_iter.IntoIter KeyParameter.KeyParameter)
          utils.key_characteristics_to_internal.closure.closure ×
          utils.key_characteristics_to_internal.closure) =>
      ∃ m, result = (m, ()) ∧ srcI m = kc.authorizations ∧ fnI m = kc.securityLevel ⦄ := by
  obtain ⟨m, hm, hs, hf⟩ := hmapDef kc.authorizations kc.securityLevel
  unfold call_mut
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr
    (rfl : IntoIteratorVec.into_iter kc.authorizations = ok kc.authorizations) as ⟨ii, hii⟩
  subst ii
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hm as ⟨m', hm'⟩
  subst m'
  step*

end CoreOpsFunctionFnMutTupleKeyCharacteristicsMapIntoIterKeyParameterGlobalclosure
end keystore2.utils.key_characteristics_to_internal.closure.Insts
