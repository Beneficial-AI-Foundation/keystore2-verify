import Keystore2Verify.Proofs.KeyParameter.GetTag
import Keystore2Verify.Proofs.KeyParameter.ValueEq
import Keystore2Verify.Proofs.KeyParameter.ValueClone
import Keystore2Verify.Proofs.KeyParameter.ValueCmp
import Keystore2Verify.Proofs.KeyParameter.ParamTraits
import Keystore2Verify.Proofs.KeyParameter.Param

namespace keystore2.key_parameter.KeyParameterValue
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open Keystore2Verify.KeyParameter

recall get_tag_spec (self : KeyParameterValue)
    (h : (∀ a, self ≠ .Algorithm a) → (∀ c, self ≠ .EcCurve c) → TagConstantsSpec) :
    get_tag self ⦃ (result : Tag.Tag) =>
      result = tagNum self ⦄

end keystore2.key_parameter.KeyParameterValue

namespace keystore2.key_parameter.KeyParameterValue.Insts.CoreCmpPartialEqKeyParameterValue
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open Keystore2Verify Keystore2Verify.KeyParameter

recall eq_spec (self other : KeyParameterValue)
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
      (result = true ↔ self = other) ⦄

end keystore2.key_parameter.KeyParameterValue.Insts.CoreCmpPartialEqKeyParameterValue

namespace keystore2.key_parameter.KeyParameterValue.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open Keystore2Verify Keystore2Verify.KeyParameter

recall clone_spec (self : KeyParameterValue)
    (hKeyPurpose : ∀ a, self = .KeyPurpose a → KeyPurposeTraitsSpec)
    (hAlgorithm : ∀ a, self = .Algorithm a → AlgorithmTraitsSpec)
    (hBlockMode : ∀ a, self = .BlockMode a → BlockModeTraitsSpec)
    (hDigest : ∀ a, self = .Digest a → DigestTraitsSpec)
    (hRsaOaepMgfDigest : ∀ a, self = .RsaOaepMgfDigest a → DigestTraitsSpec)
    (hPaddingMode : ∀ a, self = .PaddingMode a → PaddingModeTraitsSpec)
    (hEcCurve : ∀ a, self = .EcCurve a → EcCurveTraitsSpec)
    (hMlDsaVariant : ∀ a, self = .MlDsaVariant a → MlDsaVariantTraitsSpec)
    (hHardwareAuthenticatorType : ∀ a, self = .HardwareAuthenticatorType a →
      ExternalsMore.HardwareAuthenticatorTypeTraitsSpec)
    (hKeyOrigin : ∀ a, self = .KeyOrigin a → KeyOriginTraitsSpec) :
    clone self ⦃ (result : KeyParameterValue) =>
      result = self ⦄

end keystore2.key_parameter.KeyParameterValue.Insts.CoreCloneClone

namespace keystore2.key_parameter.KeyParameterValue.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open Keystore2Verify Keystore2Verify.KeyParameter

recall cmp_spec (self other : KeyParameterValue)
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
        result = compare (a : Std.I32).val (b : Std.I32).val) ⦄

end keystore2.key_parameter.KeyParameterValue.Insts.CoreCmpOrd

namespace keystore2.key_parameter.KeyParameter.Insts.CoreCmpPartialEqKeyParameter
open Aeneas Aeneas.Std Result
open keystore2.key_parameter.KeyParameterValue.Insts.CoreCmpPartialEqKeyParameterValue
  renaming eq → valueEq
open Keystore2Verify.KeyParameter

recall eq_spec (self other : key_parameter.KeyParameter)
    (hValue : valueEq self.value other.value ⦃ fun _ => True ⦄)
    (hLevel : valueEq self.value other.value = ok true → SecurityLevelTraitsSpec) :
    eq self other ⦃ (result : Bool) =>
      ∃ b, valueEq self.value other.value = ok b ∧
        (result = true ↔ b = true ∧ self.security_level = other.security_level) ⦄

end keystore2.key_parameter.KeyParameter.Insts.CoreCmpPartialEqKeyParameter

namespace keystore2.key_parameter.KeyParameter.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open keystore2.key_parameter.KeyParameterValue.Insts.CoreCloneClone renaming clone → valueClone
open Keystore2Verify.KeyParameter

recall clone_spec (self : key_parameter.KeyParameter)
    (hValue : valueClone self.value ⦃ fun _ => True ⦄)
    (hLevel : SecurityLevelTraitsSpec) :
    clone self ⦃ (result : key_parameter.KeyParameter) =>
      ∃ v, valueClone self.value = ok v ∧
        result = { value := v, security_level := self.security_level } ⦄

end keystore2.key_parameter.KeyParameter.Insts.CoreCloneClone

namespace keystore2.key_parameter.KeyParameter.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open keystore2.key_parameter.KeyParameterValue.Insts.CoreCmpOrd renaming cmp → valueCmp
open Keystore2Verify.KeyParameter

recall cmp_spec (self other : key_parameter.KeyParameter)
    (hValue : valueCmp self.value other.value ⦃ fun _ => True ⦄)
    (hLevel : valueCmp self.value other.value = ok Ordering.eq → SecurityLevelTraitsSpec) :
    cmp self other ⦃ (result : Ordering) =>
      ∃ o, valueCmp self.value other.value = ok o ∧
        result = o.then (compare (self.security_level : Std.I32).val
          (other.security_level : Std.I32).val) ⦄

end keystore2.key_parameter.KeyParameter.Insts.CoreCmpOrd

namespace keystore2.key_parameter.KeyParameter.Insts.CoreCmpPartialOrdKeyParameter
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : key_parameter.KeyParameter)
    (h : CoreCmpOrd.cmp self other ⦃ fun _ => True ⦄) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      ∃ o, CoreCmpOrd.cmp self other = ok o ∧ result = some o ⦄

end keystore2.key_parameter.KeyParameter.Insts.CoreCmpPartialOrdKeyParameter

namespace keystore2.key_parameter.KeyParameter
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open keystore2.android_system_keystore2.aidl.android.system.keystore2
open Keystore2Verify.KeyParameter

recall new_spec (value : key_parameter.KeyParameterValue)
    (security_level : SecurityLevel.SecurityLevel) :
    new value security_level ⦃ (result : key_parameter.KeyParameter) =>
      result = { value := value, security_level := security_level } ⦄

recall key_parameter_value_spec (self : key_parameter.KeyParameter) :
    key_parameter_value self ⦃ (result : key_parameter.KeyParameterValue) =>
      result = self.value ⦄

recall into_key_parameter_spec (self : key_parameter.KeyParameter)
    (h : KmParamFromValueContract) :
    into_key_parameter self ⦃ (result : KeyParameter.KeyParameter) =>
      result = { tag := tagNum self.value, value := kmArm self.value } ⦄

recall into_authorization_spec (self : key_parameter.KeyParameter)
    (h : KmParamFromValueContract) :
    into_authorization self ⦃ (result : Authorization.Authorization) =>
      result = { securityLevel := self.security_level,
                 keyParameter := { tag := tagNum self.value, value := kmArm self.value } } ⦄

end keystore2.key_parameter.KeyParameter

namespace keystore2.key_parameter.KeyParameter.impl
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

recall security_level_spec (self : key_parameter.KeyParameter) :
    security_level self ⦃ (result : SecurityLevel.SecurityLevel) =>
      result = self.security_level ⦄

end keystore2.key_parameter.KeyParameter.impl

namespace Keystore2Verify.KeyParameter
open Aeneas Aeneas.Std Result keystore2
open key_parameter.KeyParameterValue renaming get_tag → valueGetTag
open key_parameter.KeyParameter renaming get_tag → paramGetTag

recall key_parameter_get_tag (p : key_parameter.KeyParameter) :
    paramGetTag p = valueGetTag p.value

end Keystore2Verify.KeyParameter
