/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.RemoteProvisioning
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::remote_provisioning::RemProvState` (`default` and `new`)

`RemProvState` holds the security level of the remotely provisioned component. `new` builds the
state for a security level, and the derived `Default` builds the state for the default security
level, `SecurityLevel::SOFTWARE` (0).

Source: "keystore2/src/remote_provisioning.rs"
-/

namespace keystore2.remote_provisioning.RemProvState.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open Keystore2Verify.RemoteProvisioning (SecurityLevelDefaultSpec)

/-- **Spec theorem for `keystore2::remote_provisioning::{impl core::default::Default for
keystore2::remote_provisioning::RemProvState}::default`**

conditional: the derived `default` of `RemProvState` returns the state with the security level
0, `SecurityLevel::SOFTWARE`. Hypothesis: the assumption about `SecurityLevel::default`.
Intent: the derived `Default` of `RemProvState` (remote_provisioning.rs:43-46) and of the AIDL
enum `SecurityLevel`, whose default is the backing value 0, `SOFTWARE` (SecurityLevel.aidl). -/
@[step]
theorem default_spec (h : SecurityLevelDefaultSpec) :
    default ⦃ (result : RemProvState) =>
      result = { security_level := (0#i32 : SecurityLevel.SecurityLevel) } ⦄ := by
  unfold default
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h as ⟨x, hx⟩
  rw [hx]
end keystore2.remote_provisioning.RemProvState.Insts.CoreDefaultDefault

namespace keystore2.remote_provisioning.RemProvState
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for
`keystore2::remote_provisioning::{keystore2::remote_provisioning::RemProvState}::new`**

exact: `RemProvState::new` never fails and keeps the security level.
Intent: the body remote_provisioning.rs:49-51 (`Self { security_level }`). -/
@[step]
theorem new_spec (security_level : SecurityLevel.SecurityLevel) :
    new security_level ⦃ (result : RemProvState) =>
      result = { security_level := security_level } ⦄ := by
  unfold new
  step*
end keystore2.remote_provisioning.RemProvState
