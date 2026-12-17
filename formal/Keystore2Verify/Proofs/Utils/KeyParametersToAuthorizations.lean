/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Specs.Defs.Utils
import Keystore2Verify.Specs.Defs.KeyParameter

/-!
# Spec theorem for `keystore2::utils::key_parameters_to_authorizations`

`key_parameters_to_authorizations` converts internal key parameters into the `Authorization` wire
type of the keystore2 AIDL interface, one for each parameter and in the same order, each with the
security level of its parameter.

Source: "keystore2/src/utils.rs"
-/

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open Keystore2Verify.Utils
open utils.key_parameters_to_authorizations
open closure.Insts renaming CoreOpsFunctionFnMutTupleKeyParameterAuthorization → authFnMut
open core.iter.adapters
open alloc.vec

/-- **Spec theorem for `keystore2::utils::key_parameters_to_authorizations`**

conditional: `key_parameters_to_authorizations` returns one authorization for each parameter,
in the order of the parameters. The authorization of a parameter `p` has the security level of `p`
and the KeyMint key parameter with the tag of the value of `p` (`tagNum`) and its union arm
(`kmArm`). The result has as many elements as the input vector, so it needs no bound of its own.
Hypotheses: the assumptions about external functions `MapDefaultSpec` and `MapNextSpec` for the
closure, with the observations `src` and `fn` of the adapter `Map`; the contract for the conversion
`From<KeyParameterValue>` for the KeyMint `KeyParameter`, which the extraction leaves opaque.
Intent: the doc comment of `into_authorization` (key_parameter.rs:1110-1112: an internal parameter
becomes the `Authorization` wire type with its security level) and the expansion of the conversion
documented at key_parameter.rs:557-570. -/
@[step]
theorem key_parameters_to_authorizations_spec (parameters : Vec key_parameter.KeyParameter)
    (src : map.Map (into_iter.IntoIter key_parameter.KeyParameter) closure →
      into_iter.IntoIter key_parameter.KeyParameter)
    (fn : map.Map (into_iter.IntoIter key_parameter.KeyParameter) closure → closure)
    (hdef : MapDefaultSpec authFnMut src fn) (hnext : MapNextSpec authFnMut src fn)
    (hconv : Keystore2Verify.KeyParameter.KmParamFromValueContract) :
    key_parameters_to_authorizations parameters
      ⦃ (result : Vec
          android_system_keystore2.aidl.android.system.keystore2.Authorization.Authorization) =>
      List.Forall₂ (fun p a =>
        a.keyParameter =
            { tag := Keystore2Verify.KeyParameter.tagNum p.value,
              value := Keystore2Verify.KeyParameter.kmArm p.value } ∧
          a.securityLevel = p.security_level) parameters.val result.val ⦄ := by
  let iter := map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorVecIntoIter key_parameter.KeyParameter) authFnMut
  let rel (p : key_parameter.KeyParameter)
      (a : android_system_keystore2.aidl.android.system.keystore2.Authorization.Authorization) :=
    a.keyParameter = {
      tag := Keystore2Verify.KeyParameter.tagNum p.value,
      value := Keystore2Verify.KeyParameter.kmArm p.value } ∧
    a.securityLevel = p.security_level
  have walk (xs : List key_parameter.KeyParameter) :
      ∀ m acc, (src m).val = xs →
      ∃ ys, FromIteratorVec.iterToList iter m acc = ok (acc.reverse ++ ys) ∧
        List.Forall₂ rel xs ys := by
    induction xs with
    | nil =>
      intro m acc hsrc
      have hnextSrc : into_iter.IteratorIntoIter.next (src m) = ok (none, src m) := by
        unfold into_iter.IteratorIntoIter.next
        split <;> first | rfl | simp_all
      obtain ⟨m', hm, -, -⟩ := (hnext m (src m)).2.2 hnextSrc
      refine ⟨[], ?_, .nil⟩
      rw [FromIteratorVec.iterToList]
      have hstep : iter.next m = ok (none, m') := hm
      simp [hstep]
    | cons x xs ih =>
      intro m acc hsrc
      let tail : into_iter.IntoIter key_parameter.KeyParameter :=
        Vec.from xs (by
          have hb := (src m).property; rw [hsrc] at hb; simpa using Nat.le_of_succ_le hb)
      have hnextSrc : into_iter.IteratorIntoIter.next (src m) = ok (some x, tail) := by
        unfold into_iter.IteratorIntoIter.next
        split
        · rename_i heq
          have h := heq.symm.trans hsrc
          cases h
        · rename_i hd tl heq
          obtain ⟨rfl, rfl⟩ := List.cons.inj (heq.symm.trans hsrc)
          rfl
      let y : android_system_keystore2.aidl.android.system.keystore2.Authorization.Authorization :=
        {
          keyParameter := {
            tag := Keystore2Verify.KeyParameter.tagNum x.value
            value := Keystore2Verify.KeyParameter.kmArm x.value }
          securityLevel := x.security_level }
      have hc : authFnMut.call_mut (fn m) x = ok (y, fn m) := by
        have hp := hconv x.value
        open utils.key_parameters_to_authorizations.closure.Insts in
        change CoreOpsFunctionFnMutTupleKeyParameterAuthorization.call_mut (fn m) x = _
        open utils.key_parameters_to_authorizations.closure.Insts in
        unfold CoreOpsFunctionFnMutTupleKeyParameterAuthorization.call_mut
        simp [key_parameter.KeyParameter.into_authorization, core.convert.IntoFrom.into, hp, y]
      obtain ⟨m', hm, hs, -⟩ := (hnext m tail).1 x hnextSrc y (fn m) hc
      have htail : (src m').val = xs := by rw [hs]; exact Vec.from_val _ _
      obtain ⟨ys, hy, hrel⟩ := ih m' (y :: acc) htail
      refine ⟨y :: ys, ?_, .cons ⟨rfl, rfl⟩ hrel⟩
      rw [FromIteratorVec.iterToList]
      have hstep : iter.next m = ok (some y, m') := hm
      erw [hstep, bind_ok]
      change FromIteratorVec.iterToList iter m' (y :: acc) = ok (acc.reverse ++ y :: ys)
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hy
  obtain ⟨m, hm, hs, -⟩ := hdef parameters ()
  obtain ⟨ys, hy, hrel⟩ :=
    walk parameters.val m [] (congrArg (fun it : into_iter.IntoIter _ => it.val) hs)
  have hb : ys.length ≤ Usize.max := hrel.length_eq ▸ parameters.property
  unfold key_parameters_to_authorizations
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr
    (rfl : IntoIteratorVec.into_iter parameters = ok parameters) as ⟨ii, hii⟩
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
