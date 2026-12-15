import Keystore2Verify.Specs.Defs.RemoteProvisioning
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorem for `keystore2::remote_provisioning::RemProvState::is_rkp_enabled`

`is_rkp_enabled` says whether RKP is enabled on the system: it reads the system property
`remote_provisioning.hostname`, and it returns `true` exactly when the property is set to a
non-empty string.

Source: "keystore2/src/remote_provisioning.rs"
-/

namespace keystore2.remote_provisioning.RemProvState
open Aeneas Aeneas.Std Result
open keystore2.rustutils.android.system_properties
open Keystore2Verify.RemoteProvisioning (StringIsEmptySpec)

/-- **Spec theorem for `keystore2::remote_provisioning::{keystore2::remote_provisioning::RemProvState}::is_rkp_enabled`**

boundary(rustutils::android::system_properties::read): the statement pins the property name
`remote_provisioning.hostname` and the outcome `r` of the read (one read, idealisation I3); the
property store is ambient state.
conditional: if the property `remote_provisioning.hostname` is set to the string `value`,
`is_rkp_enabled` returns `true` exactly when `value` is not empty. If the property is not set, or
cannot be read, `is_rkp_enabled` returns `false`. Hypotheses: the read returns, and the assumption
about `String::is_empty` (`StringIsEmptySpec`) when the read gives a value.
Intent: the body remote_provisioning.rs:66-72 (`Ok(Some(value)) => !value.is_empty()`) and its
caller remote_provisioning.rs:99-111: RKP is enabled when the hostname property is set to a
non-empty string. -/
@[step]
theorem is_rkp_enabled_spec (self : RemProvState)
    (h_read : read (toStr "remote_provisioning.hostname") ⦃ fun _ => True ⦄)
    (hie : ∀ value, read (toStr "remote_provisioning.hostname") = ok (.Ok (some value)) →
      StringIsEmptySpec) :
    is_rkp_enabled self ⦃ (result : Bool) =>
      ∃ r, read (toStr "remote_provisioning.hostname") = ok r ∧
      (∀ value, r = .Ok (some value) → result = decide (value ≠ "")) ∧
      (r = .Ok none ∨ (∃ e, r = .Err e) → result = false) ⦄ := by
  obtain ⟨r, hr, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.1 h_read
  cases r with
  | Ok o =>
    cases o with
    | none =>
      refine Keystore2Verify.SpecStyle.spec_of_ok (v := false) ?_ ⟨_, hr, by simp, by simp⟩
      unfold is_rkp_enabled
      rw [hr]
      simp
    | some v =>
      have he : alloc.string.String.is_empty v = ok (decide (v = "")) := hie v hr v
      refine Keystore2Verify.SpecStyle.spec_of_ok (v := decide (v ≠ "")) ?_ ⟨_, hr, ?_, by simp⟩
      · unfold is_rkp_enabled
        rw [hr]
        simp [he]
      · intro w hw
        cases hw
        rfl
  | Err e =>
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := false) ?_ ⟨_, hr, by simp, by simp⟩
    unfold is_rkp_enabled
    rw [hr]
    simp

end keystore2.remote_provisioning.RemProvState
