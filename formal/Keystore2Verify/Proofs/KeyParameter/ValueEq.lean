import Keystore2Verify.Specs.Defs.KeyParameter

/-!
# Spec theorem for `KeyParameterValue::eq`

The derived `PartialEq` of `KeyParameterValue` is `false` for values of different variants, and
for values of the same variant it compares the payloads. Each assumption about the equality of an
AIDL enum is taken only when both values hold that enum, because only that path compares them.

Source: "keystore2/src/key_parameter.rs"
-/

namespace keystore2.key_parameter.KeyParameterValue.Insts.CoreCmpPartialEqKeyParameterValue
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open Keystore2Verify Keystore2Verify.KeyParameter

/-- **Spec theorem for
`keystore2::key_parameter::{impl core::cmp::PartialEq<keystore2::key_parameter::KeyParameterValue> for keystore2::key_parameter::KeyParameterValue}::eq`**

`eq` never fails and is `true` exactly when the two values are equal. Two values with different
variants are not equal, and two values of the same variant without payload are equal. For the
variants with an `i32`, an `i64` or a `Vec<u8>` payload (`IsI32Ctor`, `IsI64Ctor`, `IsVecCtor` list
them) the values are equal exactly when the payloads are. For the variants that hold an AIDL enum
the values are equal exactly when the enum payloads are. Hypotheses: the assumption about the
traits of each AIDL enum (`KeyPurpose`, `Algorithm`, `BlockMode`, `Digest` for the `Digest` and
`RsaOaepMgfDigest` variants, `PaddingMode`, `EcCurve`, `MlDsaVariant`, `KeyOrigin`) and the
assumption about the equality of `HardwareAuthenticatorType`, each taken only when both values are
of the variant that holds it.
Intent: the derived `PartialEq` of `KeyParameterValue` (key_parameter.rs:825) and of the AIDL
enum (fvs-harness/binder/src/lib.rs:471), and the round-trip test
`key_parameter_serialization_test` (key_parameter/generated_key_parameter_tests.rs:91-100),
which compares parameters with `==`. -/
@[step]
theorem eq_spec (self other : KeyParameterValue)
    (hKeyPurpose : ∀ a b, self = .KeyPurpose a → other = .KeyPurpose b → KeyPurposeTraitsSpec)
    (hAlgorithm : ∀ a b, self = .Algorithm a → other = .Algorithm b → AlgorithmTraitsSpec)
    (hBlockMode : ∀ a b, self = .BlockMode a → other = .BlockMode b → BlockModeTraitsSpec)
    (hDigest : ∀ a b, self = .Digest a → other = .Digest b → DigestTraitsSpec)
    (hRsaOaepMgfDigest : ∀ a b, self = .RsaOaepMgfDigest a → other = .RsaOaepMgfDigest b →
      DigestTraitsSpec)
    (hPaddingMode : ∀ a b, self = .PaddingMode a → other = .PaddingMode b →
      PaddingModeTraitsSpec)
    (hEcCurve : ∀ a b, self = .EcCurve a → other = .EcCurve b → EcCurveTraitsSpec)
    (hMlDsaVariant : ∀ a b, self = .MlDsaVariant a → other = .MlDsaVariant b →
      MlDsaVariantTraitsSpec)
    (hHardwareAuthenticatorType : ∀ a b, self = .HardwareAuthenticatorType a →
      other = .HardwareAuthenticatorType b → DatabasePerboot.HardwareAuthenticatorTypeEqSpec)
    (hKeyOrigin : ∀ a b, self = .KeyOrigin a → other = .KeyOrigin b → KeyOriginTraitsSpec) :
    eq self other ⦃ (result : Bool) =>
      (result = true ↔ self = other) ⦄ := by
  sorry

end keystore2.key_parameter.KeyParameterValue.Insts.CoreCmpPartialEqKeyParameterValue
