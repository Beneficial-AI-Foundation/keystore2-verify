/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.KmCompat
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for the constructors `KeyMintV1::new` and `Keymaster::new`

`KeyMintV1::new` stores the security level, and `Keymaster::new` wraps a `KeyMintV1` with that
security level.

Source: "keystore2/src/km_compat.rs"
-/

namespace keystore2.km_compat.KeyMintV1
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for `keystore2::km_compat::{keystore2::km_compat::KeyMintV1}::new`**

exact: `KeyMintV1::new` stores the security level.
Intent: the body km_compat.rs:341-343 (`Self { sec_level }`). -/
@[step]
theorem new_spec (sec_level : SecurityLevel.SecurityLevel) :
    new sec_level ⦃ (result : KeyMintV1) =>
      result = { sec_level := sec_level } ⦄ := by
  unfold new
  step*

end keystore2.km_compat.KeyMintV1

namespace keystore2.km_compat.Keymaster
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for `keystore2::km_compat::{keystore2::km_compat::Keymaster}::new`**

exact: `Keymaster::new` holds a `KeyMintV1` with the given security level.
Intent: the body km_compat.rs:383-385 (`Self { v1: KeyMintV1::new(sec_level) }`). -/
@[step]
theorem new_spec (sec_level : SecurityLevel.SecurityLevel) :
    new sec_level ⦃ (result : Keymaster) =>
      result = { v1 := { sec_level := sec_level } } ⦄ := by
  unfold new
  step*

end keystore2.km_compat.Keymaster
