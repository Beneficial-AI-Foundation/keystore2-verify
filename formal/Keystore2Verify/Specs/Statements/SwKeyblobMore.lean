import Keystore2Verify.Proofs.SwKeyblobMore.KeyBlob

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

end keystore2.sw_keyblob.KeyBlob.Insts.CoreCmpPartialEqKeyBlob
