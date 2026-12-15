import Keystore2Verify.Specs.Defs.SwKeyblobMore

/-!
# Spec theorem for `keystore2::sw_keyblob::{impl PartialEq for KeyBlob}::eq`

The equality of two software key blobs compares the key material, then the hardware enforced
parameters, then the software enforced parameters.

Source: "keystore2/src/sw_keyblob.rs"
-/

namespace keystore2.sw_keyblob.KeyBlob.Insts.CoreCmpPartialEqKeyBlob
open Aeneas Aeneas.Std Result
open Keystore2Verify.SwKeyblob

/-- **Spec theorem for
`keystore2::sw_keyblob::{impl core::cmp::PartialEq<keystore2::sw_keyblob::KeyBlob> for keystore2::sw_keyblob::KeyBlob}::eq`**

`eq` never fails and is `true` exactly when the key material, the hardware enforced parameters
and the software enforced parameters are all equal. If the key material differs, the result is
`false` and, in the Rust source, the two parameter lists are not compared. The assumption
`KeyParameterEqSpec` (the equality of two `KeyParameter` values never fails and decides equality)
is taken only on the paths that compare two `KeyParameter` values: the key material is equal and
either the hardware enforced lists have the same positive length, or they are equal and the
software enforced lists have the same positive length. A vector comparison of lists of different
lengths, or of two empty lists, compares no element.
Intent: sw_keyblob.rs:207-215 (`#[derive(PartialEq, Eq)]` on `KeyBlob`): two blobs are equal
exactly when their three fields are equal. -/
@[step]
theorem eq_spec (self other : sw_keyblob.KeyBlob)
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
        self.sw_enforced.val = other.sw_enforced.val) ⦄ := by
  sorry

end keystore2.sw_keyblob.KeyBlob.Insts.CoreCmpPartialEqKeyBlob
