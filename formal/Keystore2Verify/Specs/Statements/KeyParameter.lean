/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.KeyParameter.GetTag
import Keystore2Verify.Proofs.KeyParameter.ValueEq
import Keystore2Verify.Proofs.KeyParameter.ValueClone
import Keystore2Verify.Proofs.KeyParameter.ValueCmp
import Keystore2Verify.Proofs.KeyParameter.ParamTraits
import Keystore2Verify.Proofs.KeyParameter.Param

/-!
# Exported statements for `KeyParameter`

The statements of `Proofs/KeyParameter/`, restated with `recall`.
-/

namespace keystore2.key_parameter.KeyParameterValue
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open Keystore2Verify.KeyParameter

recall get_tag_spec (self : KeyParameterValue)
    (h : (∀ a, self ≠ .Algorithm a) → (∀ c, self ≠ .EcCurve c) → TagConstantsSpec) :
    get_tag self ⦃ (result : Tag.Tag) =>
      result = tagNum self ⦄

/-- info: 'keystore2.key_parameter.KeyParameterValue.get_tag_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Tag.Tag.ACTIVE_DATETIME,
 Tag.Tag.ALLOW_WHILE_ON_BODY,
 Tag.Tag.APPLICATION_DATA,
 Tag.Tag.APPLICATION_ID,
 Tag.Tag.ASSOCIATED_DATA,
 Tag.Tag.ATTESTATION_APPLICATION_ID,
 Tag.Tag.ATTESTATION_CHALLENGE,
 Tag.Tag.ATTESTATION_ID_BRAND,
 Tag.Tag.ATTESTATION_ID_DEVICE,
 Tag.Tag.ATTESTATION_ID_IMEI,
 Tag.Tag.ATTESTATION_ID_MANUFACTURER,
 Tag.Tag.ATTESTATION_ID_MEID,
 Tag.Tag.ATTESTATION_ID_MODEL,
 Tag.Tag.ATTESTATION_ID_PRODUCT,
 Tag.Tag.ATTESTATION_ID_SECOND_IMEI,
 Tag.Tag.ATTESTATION_ID_SERIAL,
 Tag.Tag.AUTH_TIMEOUT,
 Tag.Tag.BLOCK_MODE,
 Tag.Tag.BOOTLOADER_ONLY,
 Tag.Tag.BOOT_PATCHLEVEL,
 Tag.Tag.CALLER_NONCE,
 Tag.Tag.CERTIFICATE_NOT_AFTER,
 Tag.Tag.CERTIFICATE_NOT_BEFORE,
 Tag.Tag.CERTIFICATE_SERIAL,
 Tag.Tag.CERTIFICATE_SUBJECT,
 Tag.Tag.CONFIRMATION_TOKEN,
 Tag.Tag.CREATION_DATETIME,
 Tag.Tag.DIGEST,
 Tag.Tag.EARLY_BOOT_ONLY,
 Tag.Tag.INCLUDE_UNIQUE_ID,
 Tag.Tag.INVALID,
 Tag.Tag.KEY_SIZE,
 Tag.Tag.MAC_LENGTH,
 Tag.Tag.MAX_BOOT_LEVEL,
 Tag.Tag.MAX_USES_PER_BOOT,
 Tag.Tag.MIN_MAC_LENGTH,
 Tag.Tag.MIN_SECONDS_BETWEEN_OPS,
 Tag.Tag.ML_DSA_VARIANT,
 Tag.Tag.NONCE,
 Tag.Tag.NO_AUTH_REQUIRED,
 Tag.Tag.ORIGIN,
 Tag.Tag.ORIGINATION_EXPIRE_DATETIME,
 Tag.Tag.OS_PATCHLEVEL,
 Tag.Tag.OS_VERSION,
 Tag.Tag.PADDING,
 Tag.Tag.PURPOSE,
 Tag.Tag.RESET_SINCE_ID_ROTATION,
 Tag.Tag.ROLLBACK_RESISTANCE,
 Tag.Tag.ROOT_OF_TRUST,
 Tag.Tag.RSA_OAEP_MGF_DIGEST,
 Tag.Tag.RSA_PUBLIC_EXPONENT,
 Tag.Tag.TRUSTED_CONFIRMATION_REQUIRED,
 Tag.Tag.TRUSTED_USER_PRESENCE_REQUIRED,
 Tag.Tag.UNIQUE_ID,
 Tag.Tag.UNLOCKED_DEVICE_REQUIRED,
 Tag.Tag.USAGE_COUNT_LIMIT,
 Tag.Tag.USAGE_EXPIRE_DATETIME,
 Tag.Tag.USER_AUTH_TYPE,
 Tag.Tag.USER_ID,
 Tag.Tag.USER_SECURE_ID,
 Tag.Tag.VENDOR_PATCHLEVEL] -/
#guard_msgs (whitespace := lax) in
#print axioms get_tag_spec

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

/-- info: 'keystore2.key_parameter.KeyParameterValue.Insts.CoreCmpPartialEqKeyParameterValue.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Algorithm.Algorithm.Insts.CoreCloneClone.clone,
 Algorithm.Algorithm.Insts.CoreCmpOrd.cmp,
 Algorithm.Algorithm.Insts.CoreCmpPartialEqAlgorithm.eq,
 BlockMode.BlockMode.Insts.CoreCloneClone.clone,
 BlockMode.BlockMode.Insts.CoreCmpOrd.cmp,
 BlockMode.BlockMode.Insts.CoreCmpPartialEqBlockMode.eq,
 Digest.Digest.Insts.CoreCloneClone.clone,
 Digest.Digest.Insts.CoreCmpOrd.cmp,
 Digest.Digest.Insts.CoreCmpPartialEqDigest.eq,
 EcCurve.EcCurve.Insts.CoreCloneClone.clone,
 EcCurve.EcCurve.Insts.CoreCmpOrd.cmp,
 EcCurve.EcCurve.Insts.CoreCmpPartialEqEcCurve.eq,
 HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpPartialEqHardwareAuthenticatorType.eq,
 KeyOrigin.KeyOrigin.Insts.CoreCloneClone.clone,
 KeyOrigin.KeyOrigin.Insts.CoreCmpOrd.cmp,
 KeyOrigin.KeyOrigin.Insts.CoreCmpPartialEqKeyOrigin.eq,
 KeyPurpose.KeyPurpose.Insts.CoreCloneClone.clone,
 KeyPurpose.KeyPurpose.Insts.CoreCmpOrd.cmp,
 KeyPurpose.KeyPurpose.Insts.CoreCmpPartialEqKeyPurpose.eq,
 MlDsaVariant.MlDsaVariant.Insts.CoreCloneClone.clone,
 MlDsaVariant.MlDsaVariant.Insts.CoreCmpOrd.cmp,
 MlDsaVariant.MlDsaVariant.Insts.CoreCmpPartialEqMlDsaVariant.eq,
 PaddingMode.PaddingMode.Insts.CoreCloneClone.clone,
 PaddingMode.PaddingMode.Insts.CoreCmpOrd.cmp,
 PaddingMode.PaddingMode.Insts.CoreCmpPartialEqPaddingMode.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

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

/-- info: 'keystore2.key_parameter.KeyParameterValue.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Algorithm.Algorithm.Insts.CoreCloneClone.clone,
 Algorithm.Algorithm.Insts.CoreCmpOrd.cmp,
 Algorithm.Algorithm.Insts.CoreCmpPartialEqAlgorithm.eq,
 BlockMode.BlockMode.Insts.CoreCloneClone.clone,
 BlockMode.BlockMode.Insts.CoreCmpOrd.cmp,
 BlockMode.BlockMode.Insts.CoreCmpPartialEqBlockMode.eq,
 Digest.Digest.Insts.CoreCloneClone.clone,
 Digest.Digest.Insts.CoreCmpOrd.cmp,
 Digest.Digest.Insts.CoreCmpPartialEqDigest.eq,
 EcCurve.EcCurve.Insts.CoreCloneClone.clone,
 EcCurve.EcCurve.Insts.CoreCmpOrd.cmp,
 EcCurve.EcCurve.Insts.CoreCmpPartialEqEcCurve.eq,
 HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCloneClone.clone,
 HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpOrd.cmp,
 KeyOrigin.KeyOrigin.Insts.CoreCloneClone.clone,
 KeyOrigin.KeyOrigin.Insts.CoreCmpOrd.cmp,
 KeyOrigin.KeyOrigin.Insts.CoreCmpPartialEqKeyOrigin.eq,
 KeyPurpose.KeyPurpose.Insts.CoreCloneClone.clone,
 KeyPurpose.KeyPurpose.Insts.CoreCmpOrd.cmp,
 KeyPurpose.KeyPurpose.Insts.CoreCmpPartialEqKeyPurpose.eq,
 MlDsaVariant.MlDsaVariant.Insts.CoreCloneClone.clone,
 MlDsaVariant.MlDsaVariant.Insts.CoreCmpOrd.cmp,
 MlDsaVariant.MlDsaVariant.Insts.CoreCmpPartialEqMlDsaVariant.eq,
 PaddingMode.PaddingMode.Insts.CoreCloneClone.clone,
 PaddingMode.PaddingMode.Insts.CoreCmpOrd.cmp,
 PaddingMode.PaddingMode.Insts.CoreCmpPartialEqPaddingMode.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.key_parameter.KeyParameterValue.Insts.CoreCloneClone

namespace keystore2.key_parameter.KeyParameterValue.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open Keystore2Verify Keystore2Verify.KeyParameter

recall cmp_spec (self other : KeyParameterValue)
    (hVec : ∀ c x y, IsVecCtor c → self = c x → other = c y → Database.VecU8CmpSpec)
    (hEnum : KeyParameterEnumCmpContract self other) :
    cmp self other ⦃ (result : Ordering) =>
      (self.ctorIdx < other.ctorIdx → result = Ordering.lt) ∧
      (other.ctorIdx < self.ctorIdx → result = Ordering.gt) ∧
      (IsUnitValue self → self.ctorIdx = other.ctorIdx → result = Ordering.eq) ∧
      (∀ c x y, IsI32Ctor c → self = c x → other = c y → result = compare x.val y.val) ∧
      (∀ c x y, IsI64Ctor c → self = c x → other = c y → result = compare x.val y.val) ∧
      (∀ c x y, IsVecCtor c → self = c x → other = c y →
        result = Database.lexCmp x.val y.val) ∧
      KeyParameterEnumCmp self other result ⦄

/-- info: 'keystore2.key_parameter.KeyParameterValue.Insts.CoreCmpOrd.cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.vec.Vec.Insts.CoreCmpOrd.cmp,
 Algorithm.Algorithm.Insts.CoreCloneClone.clone,
 Algorithm.Algorithm.Insts.CoreCmpOrd.cmp,
 Algorithm.Algorithm.Insts.CoreCmpPartialEqAlgorithm.eq,
 BlockMode.BlockMode.Insts.CoreCloneClone.clone,
 BlockMode.BlockMode.Insts.CoreCmpOrd.cmp,
 BlockMode.BlockMode.Insts.CoreCmpPartialEqBlockMode.eq,
 Digest.Digest.Insts.CoreCloneClone.clone,
 Digest.Digest.Insts.CoreCmpOrd.cmp,
 Digest.Digest.Insts.CoreCmpPartialEqDigest.eq,
 EcCurve.EcCurve.Insts.CoreCloneClone.clone,
 EcCurve.EcCurve.Insts.CoreCmpOrd.cmp,
 EcCurve.EcCurve.Insts.CoreCmpPartialEqEcCurve.eq,
 HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCloneClone.clone,
 HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpOrd.cmp,
 KeyOrigin.KeyOrigin.Insts.CoreCloneClone.clone,
 KeyOrigin.KeyOrigin.Insts.CoreCmpOrd.cmp,
 KeyOrigin.KeyOrigin.Insts.CoreCmpPartialEqKeyOrigin.eq,
 KeyPurpose.KeyPurpose.Insts.CoreCloneClone.clone,
 KeyPurpose.KeyPurpose.Insts.CoreCmpOrd.cmp,
 KeyPurpose.KeyPurpose.Insts.CoreCmpPartialEqKeyPurpose.eq,
 MlDsaVariant.MlDsaVariant.Insts.CoreCloneClone.clone,
 MlDsaVariant.MlDsaVariant.Insts.CoreCmpOrd.cmp,
 MlDsaVariant.MlDsaVariant.Insts.CoreCmpPartialEqMlDsaVariant.eq,
 PaddingMode.PaddingMode.Insts.CoreCloneClone.clone,
 PaddingMode.PaddingMode.Insts.CoreCmpOrd.cmp,
 PaddingMode.PaddingMode.Insts.CoreCmpPartialEqPaddingMode.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms cmp_spec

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

/-- info: 'keystore2.key_parameter.KeyParameter.Insts.CoreCmpPartialEqKeyParameter.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Algorithm.Algorithm.Insts.CoreCmpPartialEqAlgorithm.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.BlockMode.BlockMode.Insts.CoreCmpPartialEqBlockMode.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Digest.Digest.Insts.CoreCmpPartialEqDigest.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.EcCurve.EcCurve.Insts.CoreCmpPartialEqEcCurve.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpPartialEqHardwareAuthenticatorType.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyOrigin.KeyOrigin.Insts.CoreCmpPartialEqKeyOrigin.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyPurpose.KeyPurpose.Insts.CoreCmpPartialEqKeyPurpose.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.MlDsaVariant.MlDsaVariant.Insts.CoreCmpPartialEqMlDsaVariant.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.PaddingMode.PaddingMode.Insts.CoreCmpPartialEqPaddingMode.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpPartialEqSecurityLevel.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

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

/-- info: 'keystore2.key_parameter.KeyParameter.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Algorithm.Algorithm.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.BlockMode.BlockMode.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Digest.Digest.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.EcCurve.EcCurve.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyOrigin.KeyOrigin.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyPurpose.KeyPurpose.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.MlDsaVariant.MlDsaVariant.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.PaddingMode.PaddingMode.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpPartialEqSecurityLevel.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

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

/-- info: 'keystore2.key_parameter.KeyParameter.Insts.CoreCmpOrd.cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.vec.Vec.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Algorithm.Algorithm.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.BlockMode.BlockMode.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Digest.Digest.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.EcCurve.EcCurve.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyOrigin.KeyOrigin.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyPurpose.KeyPurpose.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.MlDsaVariant.MlDsaVariant.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.PaddingMode.PaddingMode.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpPartialEqSecurityLevel.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms cmp_spec

end keystore2.key_parameter.KeyParameter.Insts.CoreCmpOrd

namespace keystore2.key_parameter.KeyParameter.Insts.CoreCmpPartialOrdKeyParameter
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : key_parameter.KeyParameter)
    (h : CoreCmpOrd.cmp self other ⦃ fun _ => True ⦄) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      ∃ o, CoreCmpOrd.cmp self other = ok o ∧ result = some o ⦄

/-- info: 'keystore2.key_parameter.KeyParameter.Insts.CoreCmpPartialOrdKeyParameter.partial_cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.vec.Vec.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Algorithm.Algorithm.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.BlockMode.BlockMode.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Digest.Digest.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.EcCurve.EcCurve.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyOrigin.KeyOrigin.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyPurpose.KeyPurpose.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.MlDsaVariant.MlDsaVariant.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.PaddingMode.PaddingMode.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpOrd.cmp] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_cmp_spec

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

/-- info: 'keystore2.key_parameter.KeyParameter.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms new_spec

recall key_parameter_value_spec (self : key_parameter.KeyParameter) :
    key_parameter_value self ⦃ (result : key_parameter.KeyParameterValue) =>
      result = self.value ⦄

/-- info: 'keystore2.key_parameter.KeyParameter.key_parameter_value_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_parameter_value_spec

recall into_key_parameter_spec (self : key_parameter.KeyParameter)
    (h : KmParamFromValueContract) :
    into_key_parameter self ⦃ (result : KeyParameter.KeyParameter) =>
      result = { tag := tagNum self.value, value := kmArm self.value } ⦄

/-- info: 'keystore2.key_parameter.KeyParameter.into_key_parameter_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 KeyParameter.KeyParameter.Insts.CoreConvertFromKeyParameterValue.from] -/
#guard_msgs (whitespace := lax) in
#print axioms into_key_parameter_spec

recall into_authorization_spec (self : key_parameter.KeyParameter)
    (h : KmParamFromValueContract) :
    into_authorization self ⦃ (result : Authorization.Authorization) =>
      result = { securityLevel := self.security_level,
                 keyParameter := { tag := tagNum self.value, value := kmArm self.value } } ⦄

/-- info: 'keystore2.key_parameter.KeyParameter.into_authorization_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 KeyParameter.KeyParameter.Insts.CoreConvertFromKeyParameterValue.from] -/
#guard_msgs (whitespace := lax) in
#print axioms into_authorization_spec

recall get_tag_spec (self : key_parameter.KeyParameter)
    (h : (∀ a, self.value ≠ .Algorithm a) → (∀ c, self.value ≠ .EcCurve c) → TagConstantsSpec) :
    get_tag self ⦃ (result : Tag.Tag) =>
      result = tagNum self.value ⦄

/-- info: 'keystore2.key_parameter.KeyParameter.get_tag_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Tag.Tag.ACTIVE_DATETIME,
 Tag.Tag.ALLOW_WHILE_ON_BODY,
 Tag.Tag.APPLICATION_DATA,
 Tag.Tag.APPLICATION_ID,
 Tag.Tag.ASSOCIATED_DATA,
 Tag.Tag.ATTESTATION_APPLICATION_ID,
 Tag.Tag.ATTESTATION_CHALLENGE,
 Tag.Tag.ATTESTATION_ID_BRAND,
 Tag.Tag.ATTESTATION_ID_DEVICE,
 Tag.Tag.ATTESTATION_ID_IMEI,
 Tag.Tag.ATTESTATION_ID_MANUFACTURER,
 Tag.Tag.ATTESTATION_ID_MEID,
 Tag.Tag.ATTESTATION_ID_MODEL,
 Tag.Tag.ATTESTATION_ID_PRODUCT,
 Tag.Tag.ATTESTATION_ID_SECOND_IMEI,
 Tag.Tag.ATTESTATION_ID_SERIAL,
 Tag.Tag.AUTH_TIMEOUT,
 Tag.Tag.BLOCK_MODE,
 Tag.Tag.BOOTLOADER_ONLY,
 Tag.Tag.BOOT_PATCHLEVEL,
 Tag.Tag.CALLER_NONCE,
 Tag.Tag.CERTIFICATE_NOT_AFTER,
 Tag.Tag.CERTIFICATE_NOT_BEFORE,
 Tag.Tag.CERTIFICATE_SERIAL,
 Tag.Tag.CERTIFICATE_SUBJECT,
 Tag.Tag.CONFIRMATION_TOKEN,
 Tag.Tag.CREATION_DATETIME,
 Tag.Tag.DIGEST,
 Tag.Tag.EARLY_BOOT_ONLY,
 Tag.Tag.INCLUDE_UNIQUE_ID,
 Tag.Tag.INVALID,
 Tag.Tag.KEY_SIZE,
 Tag.Tag.MAC_LENGTH,
 Tag.Tag.MAX_BOOT_LEVEL,
 Tag.Tag.MAX_USES_PER_BOOT,
 Tag.Tag.MIN_MAC_LENGTH,
 Tag.Tag.MIN_SECONDS_BETWEEN_OPS,
 Tag.Tag.ML_DSA_VARIANT,
 Tag.Tag.NONCE,
 Tag.Tag.NO_AUTH_REQUIRED,
 Tag.Tag.ORIGIN,
 Tag.Tag.ORIGINATION_EXPIRE_DATETIME,
 Tag.Tag.OS_PATCHLEVEL,
 Tag.Tag.OS_VERSION,
 Tag.Tag.PADDING,
 Tag.Tag.PURPOSE,
 Tag.Tag.RESET_SINCE_ID_ROTATION,
 Tag.Tag.ROLLBACK_RESISTANCE,
 Tag.Tag.ROOT_OF_TRUST,
 Tag.Tag.RSA_OAEP_MGF_DIGEST,
 Tag.Tag.RSA_PUBLIC_EXPONENT,
 Tag.Tag.TRUSTED_CONFIRMATION_REQUIRED,
 Tag.Tag.TRUSTED_USER_PRESENCE_REQUIRED,
 Tag.Tag.UNIQUE_ID,
 Tag.Tag.UNLOCKED_DEVICE_REQUIRED,
 Tag.Tag.USAGE_COUNT_LIMIT,
 Tag.Tag.USAGE_EXPIRE_DATETIME,
 Tag.Tag.USER_AUTH_TYPE,
 Tag.Tag.USER_ID,
 Tag.Tag.USER_SECURE_ID,
 Tag.Tag.VENDOR_PATCHLEVEL] -/
#guard_msgs (whitespace := lax) in
#print axioms get_tag_spec

end keystore2.key_parameter.KeyParameter

namespace keystore2.key_parameter.KeyParameter.impl
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

recall security_level_spec (self : key_parameter.KeyParameter) :
    security_level self ⦃ (result : SecurityLevel.SecurityLevel) =>
      result = self.security_level ⦄

/-- info: 'keystore2.key_parameter.KeyParameter.impl.security_level_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms security_level_spec

end keystore2.key_parameter.KeyParameter.impl

namespace Keystore2Verify.KeyParameter
open Aeneas Aeneas.Std Result keystore2
open key_parameter.KeyParameterValue renaming get_tag → valueGetTag
open key_parameter.KeyParameter renaming get_tag → paramGetTag

recall key_parameter_get_tag (p : key_parameter.KeyParameter) :
    paramGetTag p = valueGetTag p.value

/-- info: 'Keystore2Verify.KeyParameter.key_parameter_get_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.ACTIVE_DATETIME,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.ALLOW_WHILE_ON_BODY,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.APPLICATION_DATA,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.APPLICATION_ID,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.ASSOCIATED_DATA,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.ATTESTATION_APPLICATION_ID,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.ATTESTATION_CHALLENGE,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.ATTESTATION_ID_BRAND,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.ATTESTATION_ID_DEVICE,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.ATTESTATION_ID_IMEI,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.ATTESTATION_ID_MANUFACTURER,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.ATTESTATION_ID_MEID,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.ATTESTATION_ID_MODEL,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.ATTESTATION_ID_PRODUCT,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.ATTESTATION_ID_SECOND_IMEI,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.ATTESTATION_ID_SERIAL,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.AUTH_TIMEOUT,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.BLOCK_MODE,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.BOOTLOADER_ONLY,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.BOOT_PATCHLEVEL,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.CALLER_NONCE,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.CERTIFICATE_NOT_AFTER,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.CERTIFICATE_NOT_BEFORE,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.CERTIFICATE_SERIAL,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.CERTIFICATE_SUBJECT,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.CONFIRMATION_TOKEN,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.CREATION_DATETIME,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.DIGEST,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.EARLY_BOOT_ONLY,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.INCLUDE_UNIQUE_ID,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.INVALID,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.KEY_SIZE,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.MAC_LENGTH,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.MAX_BOOT_LEVEL,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.MAX_USES_PER_BOOT,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.MIN_MAC_LENGTH,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.MIN_SECONDS_BETWEEN_OPS,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.ML_DSA_VARIANT,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.NONCE,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.NO_AUTH_REQUIRED,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.ORIGIN,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.ORIGINATION_EXPIRE_DATETIME,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.OS_PATCHLEVEL,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.OS_VERSION,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.PADDING,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.PURPOSE,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.RESET_SINCE_ID_ROTATION,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.ROLLBACK_RESISTANCE,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.ROOT_OF_TRUST,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.RSA_OAEP_MGF_DIGEST,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.RSA_PUBLIC_EXPONENT,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.TRUSTED_CONFIRMATION_REQUIRED,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.TRUSTED_USER_PRESENCE_REQUIRED,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.UNIQUE_ID,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.UNLOCKED_DEVICE_REQUIRED,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.USAGE_COUNT_LIMIT,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.USAGE_EXPIRE_DATETIME,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.USER_AUTH_TYPE,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.USER_ID,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.USER_SECURE_ID,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Tag.Tag.VENDOR_PATCHLEVEL] -/
#guard_msgs (whitespace := lax) in
#print axioms key_parameter_get_tag

end Keystore2Verify.KeyParameter
