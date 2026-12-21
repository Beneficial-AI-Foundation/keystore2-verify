/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.SwKeyblobMore.KeyBlob

/-!
# Exported statements for `SwKeyblobMore`

The statements of `Proofs/SwKeyblobMore/`, restated with `recall`.
-/

namespace keystore2.sw_keyblob.KeyBlob.Insts.CoreCmpPartialEqKeyBlob
open Aeneas Aeneas.Std Result
open Keystore2Verify.SwKeyblob

recall eq_spec (self other : sw_keyblob.KeyBlob)
    (hEq : self.key_material.val = other.key_material.val →
      (self.hw_enforced.val.length = other.hw_enforced.val.length ∧
          0 < self.hw_enforced.val.length ∨
        self.hw_enforced.val = other.hw_enforced.val ∧
          self.sw_enforced.val.length = other.sw_enforced.val.length ∧
          0 < self.sw_enforced.val.length) →
      KeyParameterEqSpec) :
    eq self other ⦃ (result : Bool) =>
      (result = true ↔ self.key_material.val = other.key_material.val ∧
        self.hw_enforced.val = other.hw_enforced.val ∧
        self.sw_enforced.val = other.sw_enforced.val) ⦄

/-- info: 'keystore2.sw_keyblob.KeyBlob.Insts.CoreCmpPartialEqKeyBlob.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyParameter.KeyParameter.Insts.CoreCmpPartialEqKeyParameter.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.sw_keyblob.KeyBlob.Insts.CoreCmpPartialEqKeyBlob
