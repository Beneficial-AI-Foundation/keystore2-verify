/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `UserSuperKeys::default`

The derived `Default` of `UserSuperKeys` has no key in any of its four fields.

Source: "keystore2/src/super_key.rs"
-/

namespace keystore2.super_key.UserSuperKeys.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey

/-- **Spec theorem for
`keystore2::super_key::{impl core::default::Default for
keystore2::super_key::UserSuperKeys}::default`**

conditional: the default `UserSuperKeys` has no key in any of its four fields. Hypotheses: the
assumption about `Option::default` at `Option<Arc<SuperKey>>` (used for the first three fields) and
at `Option<BiometricUnlock>`.
Intent: the derived `Default` of `UserSuperKeys` (super_key.rs:264), the default `None` of each
`Option` field. -/
@[step]
theorem default_spec (harc : OptionDefaultSpec SuperKeyArc)
    (hbio : OptionDefaultSpec BiometricUnlock) :
    «default» ⦃ (result : UserSuperKeys) =>
      result = { credential_encrypted := none, unlocked_device_required_symmetric := none,
                 unlocked_device_required_private := none, biometric_unlock := none } ⦄ := by
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr harc
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hbio
  unfold «default»
  step*

end keystore2.super_key.UserSuperKeys.Insts.CoreDefaultDefault
