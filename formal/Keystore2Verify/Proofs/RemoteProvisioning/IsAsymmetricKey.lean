/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.RemoteProvisioning
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `keystore2::remote_provisioning::RemProvState::is_asymmetric_key`

`is_asymmetric_key` says whether a list of key parameters asks for an asymmetric key: it returns
`true` exactly when some parameter is `Tag::ALGORITHM` with the algorithm RSA, EC or ML_DSA.

Source: "keystore2/src/remote_provisioning.rs"
-/

namespace keystore2.remote_provisioning.RemProvState
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open Keystore2Verify.RemoteProvisioning (CoreSliceIterAnySpec IsAsymParam)
open keystore2.remote_provisioning.RemProvState.is_asymmetric_key.closure.Insts
  renaming CoreOpsFunctionFnMutTupleShared0KeyParameterBool → asymClosure

open Classical in
private lemma asymClosure_call (x : KeyParameter.KeyParameter) :
    asymClosure.call_mut () x = ok (decide (IsAsymParam x), ()) := by
  obtain ⟨tag, value⟩ := x
  unfold asymClosure.call_mut
  dsimp only
  by_cases ht : tag = 268435458#i32
  · subst ht
    cases value with
    | Algorithm a =>
      by_cases h1 : a = 1#i32
      · subst h1; simp [IsAsymParam]; rfl
      · by_cases h3 : a = 3#i32
        · subst h3; simp [IsAsymParam]; rfl
        · by_cases h4 : a = 4#i32
          · subst h4; simp [IsAsymParam]; rfl
          · have hna : ¬ IsAsymParam ⟨268435458#i32, .Algorithm a⟩ := by
              simp [IsAsymParam, h1, h3, h4]
            rw [decide_eq_false hna]
            split
            · dsimp only
              split
              · exact (h1 rfl).elim
              · exact (h3 rfl).elim
              · exact (h4 rfl).elim
              · rfl
            · rfl
    | _ =>
      simp [IsAsymParam]
      all_goals rfl
  · have hna : ¬ IsAsymParam ⟨tag, value⟩ := by simp [IsAsymParam, ht]
    rw [decide_eq_false hna]
    split
    · exact (ht rfl).elim
    · rfl

/-- **Spec theorem for
`keystore2::remote_provisioning::{keystore2::remote_provisioning::RemProvState}::
is_asymmetric_key`**

conditional: `is_asymmetric_key` returns `true` exactly when some parameter is
`Tag::ALGORITHM` with an algorithm value of RSA, EC or ML_DSA (`IsAsymParam`). For the empty
slice, an `ALGORITHM` tag with another value type, another algorithm (such as AES), or such a
value under another tag, it returns `false`. Hypothesis: the assumption about `Iter::any`
(`CoreSliceIterAnySpec`) for the closure of this function.
Intent: the body remote_provisioning.rs:75-91 (`params.iter().any(..)` with a `matches!` on
`Tag::ALGORITHM` and the algorithms RSA, EC and ML_DSA). -/
@[step]
theorem is_asymmetric_key_spec (self : RemProvState) (params : Slice KeyParameter.KeyParameter)
    (hany : CoreSliceIterAnySpec asymClosure) :
    is_asymmetric_key self params ⦃ (result : Bool) =>
      (result = true ↔ ∃ p ∈ params.val, IsAsymParam p) ⦄ := by
  classical
  have hit : core.slice.Slice.iter params = ok ⟨params, 0⟩ := by
    rfl
  obtain ⟨it', hit', -⟩ := hany .captureless ⟨params, 0⟩ ()
    (fun x => decide (IsAsymParam x)) (fun x _ => asymClosure_call x)
  unfold is_asymmetric_key
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hit as ⟨i, hi⟩
  subst hi
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hit' as ⟨b, it, hb, _⟩
  subst hb
  simp [Keystore2Verify.RemoteProvisioning.remaining, List.any_eq_true]
end keystore2.remote_provisioning.RemProvState
