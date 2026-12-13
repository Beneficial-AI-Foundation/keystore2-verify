import Keystore2Verify.Specs.Defs.KeyParameter

/-!
# Spec theorem for `KeyParameterValue::cmp`

The derived `Ord` of `KeyParameterValue` orders two values by the order of their variants in the
Rust enum, and two values of the same variant by their payloads. Each assumption about the order
of a payload type is taken only when both values hold that type, because only that path compares
them.

Source: "keystore2/src/key_parameter.rs"
-/

namespace keystore2.key_parameter.KeyParameterValue.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open Keystore2Verify Keystore2Verify.KeyParameter

/-- **Spec theorem for
`keystore2::key_parameter::{impl core::cmp::Ord for keystore2::key_parameter::KeyParameterValue}::cmp`**

`cmp` never fails. A value of an earlier variant is less than a value of a later one, and a value
of a later variant is greater than a value of an earlier one; the order of the variants is the
order of the Rust enum. Two values of the same variant without payload are equal in the order. Two
values of the same variant with a `i32` or a `i64` payload (`IsI32Ctor`, `IsI64Ctor`) are ordered
as the numbers are. Two values of the same variant with a `Vec<u8>` payload (`IsVecCtor`) are
ordered by the lexicographic order of the bytes, a proper prefix first. Two values of the same
variant that hold an AIDL enum are ordered by the signed order of their payloads. Hypotheses: the
assumption about the `Ord` of `Vec<u8>`, taken only when both values are of the same variant with
a `Vec<u8>` payload; the assumption about the traits of each AIDL enum (`KeyPurpose`, `Algorithm`,
`BlockMode`, `Digest` for the `Digest` and `RsaOaepMgfDigest` variants, `PaddingMode`, `EcCurve`,
`MlDsaVariant`, `HardwareAuthenticatorType`, `KeyOrigin`), each taken only when both values are of
the variant that holds it.
Intent: the derived `Ord` of `KeyParameterValue` (key_parameter.rs:825), of the AIDL enum
(fvs-harness/binder/src/lib.rs:471), which orders by the backing `i32`, and the `Ord` of `Vec`
(`alloc/src/vec/mod.rs`, lexicographic). -/
@[step]
theorem cmp_spec (self other : KeyParameterValue)
    (hVec : ∀ c x y, IsVecCtor c → self = c x → other = c y → Database.VecU8CmpSpec)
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
      other = .HardwareAuthenticatorType b → ExternalsMore.HardwareAuthenticatorTypeTraitsSpec)
    (hKeyOrigin : ∀ a b, self = .KeyOrigin a → other = .KeyOrigin b → KeyOriginTraitsSpec) :
    cmp self other ⦃ (result : Ordering) =>
      (self.ctorIdx < other.ctorIdx → result = Ordering.lt) ∧
      (other.ctorIdx < self.ctorIdx → result = Ordering.gt) ∧
      (IsUnitValue self → self.ctorIdx = other.ctorIdx → result = Ordering.eq) ∧
      (∀ c x y, IsI32Ctor c → self = c x → other = c y → result = compare x.val y.val) ∧
      (∀ c x y, IsI64Ctor c → self = c x → other = c y → result = compare x.val y.val) ∧
      (∀ c x y, IsVecCtor c → self = c x → other = c y →
        result = Database.lexCmp x.val y.val) ∧
      (∀ a b, self = .KeyPurpose a → other = .KeyPurpose b →
        result = compare (a : Std.I32).val (b : Std.I32).val) ∧
      (∀ a b, self = .Algorithm a → other = .Algorithm b →
        result = compare (a : Std.I32).val (b : Std.I32).val) ∧
      (∀ a b, self = .BlockMode a → other = .BlockMode b →
        result = compare (a : Std.I32).val (b : Std.I32).val) ∧
      (∀ a b, self = .Digest a → other = .Digest b →
        result = compare (a : Std.I32).val (b : Std.I32).val) ∧
      (∀ a b, self = .RsaOaepMgfDigest a → other = .RsaOaepMgfDigest b →
        result = compare (a : Std.I32).val (b : Std.I32).val) ∧
      (∀ a b, self = .PaddingMode a → other = .PaddingMode b →
        result = compare (a : Std.I32).val (b : Std.I32).val) ∧
      (∀ a b, self = .EcCurve a → other = .EcCurve b →
        result = compare (a : Std.I32).val (b : Std.I32).val) ∧
      (∀ a b, self = .MlDsaVariant a → other = .MlDsaVariant b →
        result = compare (a : Std.I32).val (b : Std.I32).val) ∧
      (∀ a b, self = .HardwareAuthenticatorType a → other = .HardwareAuthenticatorType b →
        result = compare (a : Std.I32).val (b : Std.I32).val) ∧
      (∀ a b, self = .KeyOrigin a → other = .KeyOrigin b →
        result = compare (a : Std.I32).val (b : Std.I32).val) ⦄ := by
  sorry

end keystore2.key_parameter.KeyParameterValue.Insts.CoreCmpOrd
