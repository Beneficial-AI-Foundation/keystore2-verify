/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `Enforcements::super_encryption_required`

`super_encryption_required` chooses the super encryption of a key from its key flags, its
domain and its key parameters.

Source: "keystore2/src/enforcements.rs"
-/

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open android_system_keystore2.aidl.android.system.keystore2
open IKeystoreSecurityLevel renaming
  KEY_FLAG_AUTH_BOUND_WITHOUT_CRYPTOGRAPHIC_LSKF_BINDING → lskfFlag
open Domain.Domain renaming APP → domainApp
open Domain.Domain.Insts.CoreCmpPartialEqDomain renaming eq → domainEq
open super_key

/-! `superEncChoose isApp kps (0, None)` is the choice of the loop: see `Specs/Defs/Enforcements`.
`isApp` is the value that the comparison of the domain with `Domain::APP` returns. -/

private lemma super_enc_body_step (domain a : Domain.Domain) (isApp : Bool)
    (s : Slice key_parameter.KeyParameter) (idx : Nat) (kp : key_parameter.KeyParameter)
    (hnext : core.slice.iter.IteratorSliceIter.next ⟨s, idx⟩ = ok (some kp, ⟨s, idx + 1⟩))
    (p : Std.U32) (set : SuperEncryptionType)
    (hdom : DomainDependent kp.value → domainApp = ok a ∧ domainEq domain a = ok isApp) :
    ∃ p' : Std.U32, ∃ set' : SuperEncryptionType,
      super_encryption_required_loop0.body domain ⟨s, idx⟩ p set =
        ok (.cont (⟨s, idx + 1⟩, p', set')) ∧
      (p'.val, set') =
        if (superEncCandidate isApp kp.value).1 > p.val then
          superEncCandidate isApp kp.value
        else (p.val, set) := by
  unfold super_encryption_required_loop0.body
  rw [hnext]
  simp only [key_parameter.KeyParameter.key_parameter_value, bind_ok]
  rcases kp with ⟨kpv, sec⟩
  cases kpv
  case UserSecureID _ =>
    obtain ⟨happ, heq⟩ := hdom trivial
    cases isApp
    · refine ⟨p, set, ?_, ?_⟩
      · simp [happ, heq]
      · simp [superEncCandidate]
    · by_cases hgt : p.val < 1
      · refine ⟨1#u32, .CredentialEncrypted, ?_, ?_⟩
        · simp [happ, heq]; omega
        · simp [superEncCandidate, hgt]
      · refine ⟨p, set, ?_, ?_⟩
        · simp [happ, heq]; omega
        · simp [superEncCandidate, hgt]
  case UnlockedDeviceRequired =>
    obtain ⟨happ, heq⟩ := hdom trivial
    cases isApp
    · refine ⟨p, set, ?_, ?_⟩
      · simp [happ, heq]
      · simp [superEncCandidate]
    · by_cases hgt : p.val < 2
      · refine ⟨2#u32, .UnlockedDeviceRequired, ?_, ?_⟩
        · simp [happ, heq]; omega
        · simp [superEncCandidate, hgt]
      · refine ⟨p, set, ?_, ?_⟩
        · simp [happ, heq]; omega
        · simp [superEncCandidate, hgt]
  case MaxBootLevel level =>
    by_cases hgt : p.val < 3
    · refine ⟨3#u32, .BootLevel (IScalar.hcast .Usize level), ?_, ?_⟩
      · simp [lift]; omega
      · simp [superEncCandidate, hgt]
    · refine ⟨p, set, ?_, ?_⟩
      · simp [lift]; omega
      · simp [superEncCandidate, hgt]
  all_goals
    refine ⟨p, set, ?_, ?_⟩
    · simp
    · simp [superEncCandidate]

private lemma super_enc_loop0_eq (domain a : Domain.Domain) (isApp : Bool)
    (s : Slice key_parameter.KeyParameter) :
    ∀ (n idx : Nat) (p : Std.U32) (set : SuperEncryptionType),
      n = s.val.length - idx →
      ((∃ kp ∈ s.val.drop idx, DomainDependent kp.value) →
        domainApp = ok a ∧ domainEq domain a = ok isApp) →
      super_encryption_required_loop0 ⟨s, idx⟩ domain p set =
        ok (superEncChoose isApp (s.val.drop idx) (p.val, set))
  | 0, idx, p, set, hn, _ => by
    have hge : s.val.length ≤ idx := by omega
    have hnotlt : ¬ (idx < s.val.length) := by omega
    have hdrop : s.val.drop idx = [] := List.drop_eq_nil_of_le hge
    unfold super_encryption_required_loop0
    rw [loop]
    simp [super_encryption_required_loop0.body, core.slice.iter.IteratorSliceIter.next,
      hnotlt, hdrop, superEncChoose]
  | n + 1, idx, p, set, hn, hdom => by
    have hlt : idx < s.val.length := by omega
    have hdrop : s.val.drop idx = s.val[idx] :: s.val.drop (idx + 1) :=
      List.drop_eq_getElem_cons hlt
    have hdom_rest : (∃ kp ∈ s.val.drop (idx + 1), DomainDependent kp.value) →
        domainApp = ok a ∧ domainEq domain a = ok isApp := by
      intro ⟨kp, hmem, hdep⟩
      exact hdom ⟨kp, by rw [hdrop]; exact List.mem_cons_of_mem _ hmem, hdep⟩
    have hdom_head : DomainDependent s.val[idx].value →
        domainApp = ok a ∧ domainEq domain a = ok isApp := by
      intro hdep
      exact hdom ⟨s.val[idx], by rw [hdrop]; exact List.mem_cons_self, hdep⟩
    have hn' : n = s.val.length - (idx + 1) := by omega
    have hnext : core.slice.iter.IteratorSliceIter.next ⟨s, idx⟩ =
        ok (some s.val[idx], ⟨s, idx + 1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next, hlt]
      rfl
    obtain ⟨p', set', hbody, hpair⟩ :=
      super_enc_body_step domain a isApp s idx s.val[idx] hnext p set hdom_head
    unfold super_encryption_required_loop0
    rw [loop]
    simp only [hbody, bind_ok]
    change super_encryption_required_loop0 ⟨s, idx + 1⟩ domain p' set' = _
    rw [super_enc_loop0_eq domain a isApp s n (idx + 1) p' set' hn' hdom_rest]
    rw [hdrop, superEncChoose, hpair]
    split <;> rfl

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::Enforcements}::super_encryption_required`**

boundary(KEY_FLAG_AUTH_BOUND_WITHOUT_CRYPTOGRAPHIC_LSKF_BINDING): the statement pins the value `k`
of the AIDL constant, which the translation keeps opaque (BD-118).
conditional: if the flags are `Some f` and `f` has a bit of the flag
`KEY_FLAG_AUTH_BOUND_WITHOUT_CRYPTOGRAPHIC_LSKF_BINDING` (whose constant is `k`),
`super_encryption_required` returns `SuperEncryptionType::None`, whatever the parameters. In the
Rust source this path returns before the parameters are read. Otherwise (the flags are `None`, or
`Some f` where `f &&& k` is 0), it returns the choice of the loop, where `isApp` is the value that
the comparison of the domain with `Domain::APP` returns. `MaxBootLevel(level)` has priority 3 and
gives `BootLevel(level as usize)`. `UnlockedDeviceRequired` has priority 2 and gives
`UnlockedDeviceRequired`, and `UserSecureID` has priority 1 and gives `CredentialEncrypted`, both
only when the domain is `APP`. Every other parameter has priority 0 and gives `None`. The first
parameter of the highest priority wins, and an empty list gives `None`. When no parameter is
`UnlockedDeviceRequired` or `UserSecureID`, the domain does not matter: the hypothesis on the
domain is empty and every `isApp` gives the same choice.
Hypotheses: if the flags are `Some f`, the constant of the flag is `k`; and only when the flag
bit is clear (or there are no flags) and some parameter is `UnlockedDeviceRequired` or
`UserSecureID`, the constant `Domain::APP` is `a` and the comparison of `domain` with `a` returns
`isApp`. In the Rust source these two calls run only for such a parameter.
Intent: the doc comment enforcements.rs:743 ("Given the set of key parameters and flags, check if
super encryption is required") and the loop enforcements.rs:748-778. -/
@[step]
theorem super_encryption_required_spec (domain : Domain.Domain)
    (key_parameters : Slice key_parameter.KeyParameter) (flags : Option Std.I32)
    (k : Std.I32) (a : Domain.Domain) (isApp : Bool)
    (hk : ∀ f, flags = some f → lskfFlag = ok k)
    (hdom : (∀ f, flags = some f → (f &&& k) = 0#i32) →
      (∃ kp ∈ key_parameters.val, DomainDependent kp.value) →
      domainApp = ok a ∧ domainEq domain a = ok isApp) :
    super_encryption_required domain key_parameters flags ⦃ (result : SuperEncryptionType) =>
      (∀ f, flags = some f → (f &&& k) ≠ 0#i32 → result = SuperEncryptionType.None) ∧
      ((∀ f, flags = some f → (f &&& k) = 0#i32) →
        result = superEncChoose isApp key_parameters.val (0, SuperEncryptionType.None)) ⦄ := by
  unfold super_encryption_required
  cases flags with
  | none =>
    have hloop := super_enc_loop0_eq domain a isApp key_parameters key_parameters.val.length
      0 0#u32 .None (by omega) (by simpa using hdom (fun _ h => by cases h))
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
    step*
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hloop
    exact ⟨fun _ h => (by cases h), fun _ => result_post⟩
  | some f =>
    have hfk := hk f rfl
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hfk as ⟨k', hk'⟩
    subst hk'
    step
    split
    · rename_i hne
      step*
    · rename_i heq
      have hzero : (f &&& k') = 0#i32 := by
        have hival : i1 = 0#i32 := by scalar_tac
        have hval : (f &&& k').val = 0 := by rw [← i1_post, hival]; rfl
        scalar_tac
      have hloop0 := super_enc_loop0_eq domain a isApp key_parameters key_parameters.val.length
        0 0#u32 .None (by omega) (by simpa using hdom (fun f' hf' => by cases hf'; exact hzero))
      have hloop1 := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr
        (show super_encryption_required_loop1 ⟨key_parameters, 0⟩ domain 0#u32 .None =
          ok (superEncChoose isApp key_parameters.val (0, SuperEncryptionType.None)) from hloop0)
      unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
      step*

end keystore2.enforcements.Enforcements
