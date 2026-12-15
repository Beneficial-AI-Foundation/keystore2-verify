import Keystore2Verify.Specs.Defs.RemoteProvisioning
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorem for `keystore2::remote_provisioning::RemProvState::is_rkp_only`

`is_rkp_only` says whether RKP is the only source of attestation keys for the security level of the
state: for `STRONGBOX` and `TRUSTED_ENVIRONMENT` it reads a boolean system property (default
`false`), and for every other level it returns `false`.

Source: "keystore2/src/remote_provisioning.rs"
-/

namespace keystore2.remote_provisioning.RemProvState
open Aeneas Aeneas.Std Result
open keystore2.rustutils.android.system_properties
open Keystore2Verify.RemoteProvisioning (propBool)

/-- **Spec theorem for `keystore2::remote_provisioning::{keystore2::remote_provisioning::RemProvState}::is_rkp_only`**

boundary(rustutils::android::system_properties::read_bool): the statement pins the property name
and the default `false` passed to `read_bool`, and the outcome `r` of the read (one read,
idealisation I3); the property store is ambient state.
conditional: for `STRONGBOX` (2), `is_rkp_only` returns the value of the boolean system property
`remote_provisioning.strongbox.rkp_only`, and for `TRUSTED_ENVIRONMENT` (1) the value of
`remote_provisioning.tee.rkp_only`, with the default `false` if the property cannot be read
(`unwrap_or(false)`). Hypothesis: the read of the property of the level returns.
exact: for every other security level (`SOFTWARE` 0, `KEYSTORE` 100 and any other number),
`is_rkp_only` returns `false`. In the Rust source it reads no property.
Intent: the body remote_provisioning.rs:54-65 (the property of the level, read with the default
`false`, and `return default_value` for every other level). -/
@[step]
theorem is_rkp_only_spec (self : RemProvState)
    (h_strongbox : self.security_level = 2#i32 →
      read_bool (toStr "remote_provisioning.strongbox.rkp_only") false ⦃ fun _ => True ⦄)
    (h_tee : self.security_level = 1#i32 →
      read_bool (toStr "remote_provisioning.tee.rkp_only") false ⦃ fun _ => True ⦄) :
    is_rkp_only self ⦃ (result : Bool) =>
      (self.security_level = 2#i32 → ∃ r,
        read_bool (toStr "remote_provisioning.strongbox.rkp_only") false = ok r ∧
        result = propBool r) ∧
      (self.security_level = 1#i32 → ∃ r,
        read_bool (toStr "remote_provisioning.tee.rkp_only") false = ok r ∧
        result = propBool r) ∧
      (self.security_level ≠ 1#i32 → self.security_level ≠ 2#i32 → result = false) ⦄ := by
  unfold is_rkp_only
  dsimp only
  split
  · rename_i heq
    have h2 : self.security_level = 2#i32 := heq
    have h1 : self.security_level ≠ 1#i32 := by rw [h2]; decide
    obtain ⟨r, hr, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.1 (h_strongbox h2)
    simp only [hr, bind_ok]
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := propBool r) ?_ ?_
    · cases r <;> rfl
    · exact ⟨fun _ => ⟨r, rfl, rfl⟩, fun h => absurd h h1, fun _ h => absurd h2 h⟩
  · rename_i heq
    have h1 : self.security_level = 1#i32 := heq
    have h2 : self.security_level ≠ 2#i32 := by rw [h1]; decide
    obtain ⟨r, hr, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.1 (h_tee h1)
    simp only [hr, bind_ok]
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := propBool r) ?_ ?_
    · cases r <;> rfl
    · exact ⟨fun h => absurd h h2, fun _ => ⟨r, rfl, rfl⟩, fun h _ => absurd h1 h⟩
  · rename_i n2 n1
    have h2 : self.security_level ≠ 2#i32 := fun h => n2 (by rw [h]; rfl)
    have h1 : self.security_level ≠ 1#i32 := fun h => n1 (by rw [h]; rfl)
    exact Keystore2Verify.SpecStyle.spec_of_ok (v := false) rfl
      ⟨fun h => absurd h h2, fun h => absurd h h1, fun _ _ => rfl⟩

end keystore2.remote_provisioning.RemProvState
