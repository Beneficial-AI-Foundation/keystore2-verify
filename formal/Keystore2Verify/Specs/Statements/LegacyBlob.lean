/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.LegacyBlob.ErrorEq
import Keystore2Verify.Proofs.LegacyBlob.BlobValueEq
import Keystore2Verify.Proofs.LegacyBlob.LegacyKeyCharacteristics
import Keystore2Verify.Proofs.LegacyBlob.BlobEq
import Keystore2Verify.Proofs.LegacyBlob.BlobNew
import Keystore2Verify.Proofs.LegacyBlob.BlobGetFlags
import Keystore2Verify.Proofs.LegacyBlob.BlobIsFallback
import Keystore2Verify.Proofs.LegacyBlob.BlobIsEncrypted
import Keystore2Verify.Proofs.LegacyBlob.BlobIsCriticalToDeviceEncryption
import Keystore2Verify.Proofs.LegacyBlob.BlobIsStrongbox
import Keystore2Verify.Proofs.LegacyBlob.BlobValue
import Keystore2Verify.Proofs.LegacyBlob.BlobTakeValue
import Keystore2Verify.Proofs.LegacyBlob.LoaderNew
import Keystore2Verify.Proofs.LegacyBlob.DecodeAlias
import Keystore2Verify.Proofs.LegacyBlob.TagType
import Keystore2Verify.Proofs.LegacyBlob.ReadCharacteristicsFile
import Keystore2Verify.Proofs.LegacyBlob.ReadLegacyKeystoreEntry
import Keystore2Verify.Proofs.LegacyBlob.RemoveLegacyKeystoreEntry
import Keystore2Verify.Proofs.LegacyBlob.ExtractLegacyAlias
import Keystore2Verify.Proofs.LegacyBlob.MakeLegacyKeystoreEntryFilename
import Keystore2Verify.Proofs.LegacyBlob.MakeBlobFilename
import Keystore2Verify.Proofs.LegacyBlob.MakeChrFilename
import Keystore2Verify.Proofs.LegacyBlob.MakeSuperKeyFilename
import Keystore2Verify.Proofs.LegacyBlob.MakeUserPathName
import Keystore2Verify.Proofs.LegacyBlob.IsEmptyUser
import Keystore2Verify.Proofs.LegacyBlob.ListUser
import Keystore2Verify.Proofs.LegacyBlob.WithRetryInterrupted
import Keystore2Verify.Proofs.LegacyBlob.MoveKeystoreFileIfExists
import Keystore2Verify.Proofs.LegacyBlob.RemoveUserDirIfEmpty
import Keystore2Verify.Proofs.LegacyBlob.HasSuperKey
import Keystore2Verify.Proofs.LegacyBlob.LoadSuperKey
import Keystore2Verify.Proofs.LegacyBlob.RemoveSuperKey
import Keystore2Verify.Specs.OpenIntent.LegacyBlob

/-!
# Exported statements for `LegacyBlob`

The statements of `Proofs/LegacyBlob/`, restated with `recall`.
-/

namespace keystore2.legacy_blob.Error.Insts.CoreCmpPartialEqError
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall eq_spec (self other : legacy_blob.Error) :
    eq self other ⦃ (result : Bool) =>
      result = decide (errorIndex self = errorIndex other) ⦄

/-- info: 'keystore2.legacy_blob.Error.Insts.CoreCmpPartialEqError.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.legacy_blob.Error.Insts.CoreCmpPartialEqError

namespace keystore2.legacy_blob.BlobValue.Insts.CoreCmpPartialEqBlobValue
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall eq_spec {α : Type} (self other : legacy_blob.BlobValue)
    (view : keystore2_crypto.zvec.ZVec → α)
    (h : ∀ a b, self = .Decrypted a → other = .Decrypted b → ZVecEqSpec view) :
    eq self other ⦃ (result : Bool) =>
      (blobValueIndex self ≠ blobValueIndex other → result = false) ∧
      (∀ a b, self = .Generic a → other = .Generic b →
        result = decide (a.val = b.val)) ∧
      (∀ a b, self = .Characteristics a → other = .Characteristics b →
        result = decide (a.val = b.val)) ∧
      (∀ iv tag data iv' tag' data', self = .EncryptedCharacteristics iv tag data →
        other = .EncryptedCharacteristics iv' tag' data' →
        result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val)) ∧
      (∀ a b, self = .CharacteristicsCache a → other = .CharacteristicsCache b →
        result = decide (a.val = b.val)) ∧
      (∀ iv tag data salt n iv' tag' data' salt' n', self = .PwEncrypted iv tag data salt n →
        other = .PwEncrypted iv' tag' data' salt' n' →
        result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val ∧
          salt.val = salt'.val ∧ n.val = n'.val)) ∧
      (∀ iv tag data iv' tag' data', self = .Encrypted iv tag data →
        other = .Encrypted iv' tag' data' →
        result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val)) ∧
      (∀ iv tag data iv' tag' data', self = .EncryptedGeneric iv tag data →
        other = .EncryptedGeneric iv' tag' data' →
        result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val)) ∧
      (∀ a b, self = .Decrypted a → other = .Decrypted b →
        (result = true ↔ view a = view b)) ⦄

/-- info: 'keystore2.legacy_blob.BlobValue.Insts.CoreCmpPartialEqBlobValue.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec,
 keystore2_crypto.zvec.ZVec.Insts.CoreCmpPartialEqZVec.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.legacy_blob.BlobValue.Insts.CoreCmpPartialEqBlobValue

namespace keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCloneClone.clone → kpClone

recall clone_spec (self : legacy_blob.LegacyKeyCharacteristics)
    (hkp : ∀ x ∈ lkcList self, kpClone x = ok x) :
    clone self ⦃ (result : legacy_blob.LegacyKeyCharacteristics) =>
      result = self ⦄

/-- info: 'keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext,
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
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCloneClone.clone] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCloneClone

namespace keystore2.legacy_blob.LegacyKeyCharacteristics.Insts
namespace CoreCmpPartialEqLegacyKeyCharacteristics
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCmpPartialEqKeyParameter → kpEqInst

recall eq_spec (self other : legacy_blob.LegacyKeyCharacteristics)
    (hkp : characteristicsIndex self = characteristicsIndex other →
      (lkcList self).length = (lkcList other).length →
      ∀ i (h1 : i < (lkcList self).length) (h2 : i < (lkcList other).length),
        (lkcList self).take i = (lkcList other).take i →
        ∃ r, kpEqInst.eq ((lkcList self)[i]) ((lkcList other)[i]) = ok r ∧
          (r = true ↔ (lkcList self)[i] = (lkcList other)[i])) :
    eq self other ⦃ (result : Bool) =>
      (characteristicsIndex self ≠ characteristicsIndex other → result = false) ∧
      (characteristicsIndex self = characteristicsIndex other →
        (result = true ↔ lkcList self = lkcList other)) ⦄

/-- info: 'keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpPartialEqLegacyKeyCharacteristics.eq_spec' depends on axioms: [propext,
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
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpPartialEqSecurityLevel.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end CoreCmpPartialEqLegacyKeyCharacteristics
end keystore2.legacy_blob.LegacyKeyCharacteristics.Insts

namespace keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCmpOrd → kpOrdInst

recall cmp_spec (self other : legacy_blob.LegacyKeyCharacteristics)
    (c : key_parameter.KeyParameter → key_parameter.KeyParameter → Ordering)
    (hcmp : ∀ a b,
      (self = .Cache a ∧ other = .Cache b ∨ self = .File a ∧ other = .File b) →
      alloc.vec.Vec.Insts.CoreCmpOrd.cmp alloc.alloc.Global kpOrdInst a b =
        ok (lexOrd c a.val b.val)) :
    cmp self other ⦃ (result : Ordering) =>
      result = lkcOrder c self other ⦄

/-- info: 'keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpOrd.cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.vec.Vec.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Algorithm.Algorithm.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Algorithm.Algorithm.Insts.CoreCmpPartialEqAlgorithm.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.BlockMode.BlockMode.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.BlockMode.BlockMode.Insts.CoreCmpPartialEqBlockMode.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Digest.Digest.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Digest.Digest.Insts.CoreCmpPartialEqDigest.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.EcCurve.EcCurve.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.EcCurve.EcCurve.Insts.CoreCmpPartialEqEcCurve.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpPartialEqHardwareAuthenticatorType.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyOrigin.KeyOrigin.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyOrigin.KeyOrigin.Insts.CoreCmpPartialEqKeyOrigin.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyPurpose.KeyPurpose.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyPurpose.KeyPurpose.Insts.CoreCmpPartialEqKeyPurpose.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.MlDsaVariant.MlDsaVariant.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.MlDsaVariant.MlDsaVariant.Insts.CoreCmpPartialEqMlDsaVariant.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.PaddingMode.PaddingMode.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.PaddingMode.PaddingMode.Insts.CoreCmpPartialEqPaddingMode.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpPartialEqSecurityLevel.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms cmp_spec

end keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpOrd

namespace keystore2.legacy_blob.LegacyKeyCharacteristics.Insts
namespace CoreCmpPartialOrdLegacyKeyCharacteristics
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCmpOrd → kpOrdInst

recall partial_cmp_spec (self other : legacy_blob.LegacyKeyCharacteristics)
    (c : key_parameter.KeyParameter → key_parameter.KeyParameter → Ordering)
    (hcmp : ∀ a b,
      (self = .Cache a ∧ other = .Cache b ∨ self = .File a ∧ other = .File b) →
      alloc.vec.Vec.Insts.CoreCmpOrd.cmp alloc.alloc.Global kpOrdInst a b =
        ok (lexOrd c a.val b.val)) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (lkcOrder c self other) ⦄

/-- info: 'keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpPartialOrdLegacyKeyCharacteristics.partial_cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.vec.Vec.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Algorithm.Algorithm.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Algorithm.Algorithm.Insts.CoreCmpPartialEqAlgorithm.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.BlockMode.BlockMode.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.BlockMode.BlockMode.Insts.CoreCmpPartialEqBlockMode.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Digest.Digest.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Digest.Digest.Insts.CoreCmpPartialEqDigest.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.EcCurve.EcCurve.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.EcCurve.EcCurve.Insts.CoreCmpPartialEqEcCurve.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpPartialEqHardwareAuthenticatorType.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyOrigin.KeyOrigin.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyOrigin.KeyOrigin.Insts.CoreCmpPartialEqKeyOrigin.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyPurpose.KeyPurpose.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyPurpose.KeyPurpose.Insts.CoreCmpPartialEqKeyPurpose.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.MlDsaVariant.MlDsaVariant.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.MlDsaVariant.MlDsaVariant.Insts.CoreCmpPartialEqMlDsaVariant.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.PaddingMode.PaddingMode.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.PaddingMode.PaddingMode.Insts.CoreCmpPartialEqPaddingMode.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpPartialEqSecurityLevel.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_cmp_spec

end CoreCmpPartialOrdLegacyKeyCharacteristics
end keystore2.legacy_blob.LegacyKeyCharacteristics.Insts

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open legacy_blob.LegacyKeyCharacteristics.Insts
open CoreCmpOrd renaming cmp → lkcCmp
open CoreCmpPartialOrdLegacyKeyCharacteristics renaming partial_cmp → lkcPartialCmp

recall lkc_partial_cmp (a b : legacy_blob.LegacyKeyCharacteristics)
    (r : Option Ordering) :
    lkcPartialCmp a b = ok r ↔ ∃ o, lkcCmp a b = ok o ∧ r = some o

/-- info: 'Keystore2Verify.LegacyBlob.lkc_partial_cmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.vec.Vec.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Algorithm.Algorithm.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Algorithm.Algorithm.Insts.CoreCmpPartialEqAlgorithm.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.BlockMode.BlockMode.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.BlockMode.BlockMode.Insts.CoreCmpPartialEqBlockMode.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Digest.Digest.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Digest.Digest.Insts.CoreCmpPartialEqDigest.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.EcCurve.EcCurve.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.EcCurve.EcCurve.Insts.CoreCmpPartialEqEcCurve.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpPartialEqHardwareAuthenticatorType.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyOrigin.KeyOrigin.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyOrigin.KeyOrigin.Insts.CoreCmpPartialEqKeyOrigin.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyPurpose.KeyPurpose.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyPurpose.KeyPurpose.Insts.CoreCmpPartialEqKeyPurpose.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.MlDsaVariant.MlDsaVariant.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.MlDsaVariant.MlDsaVariant.Insts.CoreCmpPartialEqMlDsaVariant.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.PaddingMode.PaddingMode.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.PaddingMode.PaddingMode.Insts.CoreCmpPartialEqPaddingMode.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpPartialEqSecurityLevel.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms lkc_partial_cmp

end Keystore2Verify.LegacyBlob

namespace keystore2.legacy_blob.Blob.Insts.CoreCmpPartialEqBlob
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall eq_spec {α : Type} (self other : legacy_blob.Blob)
    (view : keystore2_crypto.zvec.ZVec → α)
    (h : self.flags = other.flags →
      ∀ a b, self.value = .Decrypted a → other.value = .Decrypted b → ZVecEqSpec view) :
    eq self other ⦃ (result : Bool) =>
      (self.flags ≠ other.flags → result = false) ∧
      (self.flags = other.flags →
        (blobValueIndex self.value ≠ blobValueIndex other.value → result = false) ∧
        (∀ a b, self.value = .Generic a → other.value = .Generic b →
          result = decide (a.val = b.val)) ∧
        (∀ a b, self.value = .Characteristics a → other.value = .Characteristics b →
          result = decide (a.val = b.val)) ∧
        (∀ iv tag data iv' tag' data', self.value = .EncryptedCharacteristics iv tag data →
          other.value = .EncryptedCharacteristics iv' tag' data' →
          result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val)) ∧
        (∀ a b, self.value = .CharacteristicsCache a → other.value = .CharacteristicsCache b →
          result = decide (a.val = b.val)) ∧
        (∀ iv tag data salt n iv' tag' data' salt' n',
          self.value = .PwEncrypted iv tag data salt n →
          other.value = .PwEncrypted iv' tag' data' salt' n' →
          result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val ∧
            salt.val = salt'.val ∧ n.val = n'.val)) ∧
        (∀ iv tag data iv' tag' data', self.value = .Encrypted iv tag data →
          other.value = .Encrypted iv' tag' data' →
          result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val)) ∧
        (∀ iv tag data iv' tag' data', self.value = .EncryptedGeneric iv tag data →
          other.value = .EncryptedGeneric iv' tag' data' →
          result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val)) ∧
        (∀ a b, self.value = .Decrypted a → other.value = .Decrypted b →
          (result = true ↔ view a = view b))) ⦄

/-- info: 'keystore2.legacy_blob.Blob.Insts.CoreCmpPartialEqBlob.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec,
 keystore2_crypto.zvec.ZVec.Insts.CoreCmpPartialEqZVec.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.legacy_blob.Blob.Insts.CoreCmpPartialEqBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open legacy_blob.Blob.Insts renaming CoreCmpPartialEqBlob.eq → blobEq
open legacy_blob.BlobValue.Insts renaming CoreCmpPartialEqBlobValue.eq → blobValueEq

recall blob_eq_flags_eq (a b : legacy_blob.Blob) (h : a.flags = b.flags) :
    blobEq a b = blobValueEq a.value b.value

/-- info: 'Keystore2Verify.LegacyBlob.blob_eq_flags_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec,
 keystore2_crypto.zvec.ZVec.Insts.CoreCmpPartialEqZVec.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms blob_eq_flags_eq

end Keystore2Verify.LegacyBlob

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result

recall new_spec (flags : Std.U8) (value : legacy_blob.BlobValue) :
    new flags value ⦃ (result : legacy_blob.Blob) =>
      result = { flags := flags, value := value } ⦄

/-- info: 'keystore2.legacy_blob.Blob.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec] -/
#guard_msgs (whitespace := lax) in
#print axioms new_spec

end keystore2.legacy_blob.Blob

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result

recall get_flags_spec (self : legacy_blob.Blob) :
    get_flags self ⦃ (result : Std.U8) =>
      result = self.flags ⦄

/-- info: 'keystore2.legacy_blob.Blob.get_flags_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec] -/
#guard_msgs (whitespace := lax) in
#print axioms get_flags_spec

end keystore2.legacy_blob.Blob

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall is_fallback_spec (self : legacy_blob.Blob) :
    is_fallback self ⦃ (result : Bool) =>
      result = flagSet self 1 ⦄

/-- info: 'keystore2.legacy_blob.Blob.is_fallback_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec] -/
#guard_msgs (whitespace := lax) in
#print axioms is_fallback_spec

end keystore2.legacy_blob.Blob

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall is_encrypted_spec (self : legacy_blob.Blob) :
    is_encrypted self ⦃ (result : Bool) =>
      result = (flagSet self 2 || flagSet self 0) ⦄

/-- info: 'keystore2.legacy_blob.Blob.is_encrypted_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec] -/
#guard_msgs (whitespace := lax) in
#print axioms is_encrypted_spec

end keystore2.legacy_blob.Blob

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall is_critical_to_device_encryption_spec (self : legacy_blob.Blob) :
    is_critical_to_device_encryption self ⦃ (result : Bool) =>
      result = flagSet self 3 ⦄

/-- info: 'keystore2.legacy_blob.Blob.is_critical_to_device_encryption_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec] -/
#guard_msgs (whitespace := lax) in
#print axioms is_critical_to_device_encryption_spec

end keystore2.legacy_blob.Blob

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall is_strongbox_spec (self : legacy_blob.Blob) :
    is_strongbox self ⦃ (result : Bool) =>
      result = flagSet self 4 ⦄

/-- info: 'keystore2.legacy_blob.Blob.is_strongbox_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec] -/
#guard_msgs (whitespace := lax) in
#print axioms is_strongbox_spec

end keystore2.legacy_blob.Blob

namespace keystore2.legacy_blob.Blob.impl
open Aeneas Aeneas.Std Result

recall value_spec (self : legacy_blob.Blob) :
    value self ⦃ (result : legacy_blob.BlobValue) =>
      result = self.value ⦄

/-- info: 'keystore2.legacy_blob.Blob.impl.value_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec] -/
#guard_msgs (whitespace := lax) in
#print axioms value_spec

end keystore2.legacy_blob.Blob.impl

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result

recall take_value_spec (self : legacy_blob.Blob) :
    take_value self ⦃ (result : legacy_blob.BlobValue) =>
      result = self.value ⦄

/-- info: 'keystore2.legacy_blob.Blob.take_value_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec] -/
#guard_msgs (whitespace := lax) in
#print axioms take_value_spec

end keystore2.legacy_blob.Blob

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall new_spec (path : std.path.Path)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hown : PathToOwnedSpec pview view) :
    new path ⦃ (result : legacy_blob.LegacyBlobLoader) =>
      ∃ pb, result = { path := pb } ∧ view pb = pview path ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.path.Path,
 std.path.PathBuf,
 std.path.Path.Insts.AllocBorrowToOwnedPathBuf.to_owned] -/
#guard_msgs (whitespace := lax) in
#print axioms new_spec

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob

recall decode_alias_spec (nm : Str) (root : anyhow.Error → ErrRoot)
    (view : StrBytesIter → List Std.U8)
    (hbytes : StrBytesSpec view) (hnext : BytesNextSpec view) (hmsg : MessageSpecs)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hctx : decodeNat none (nm.val.map (·.val)) [] = none → LegacyErrCtxSpec root String)
    (hdet : decodeNat none (nm.val.map (·.val)) [] = none →
      LegacyErrDetailCtxSpec detail String)
    (hutf : ∀ acc, decodeNat none (nm.val.map (·.val)) [] = some acc → StringFromUtf8Spec)
    (hctxu : ∀ acc, decodeNat none (nm.val.map (·.val)) [] = some acc →
      Utf8ErrCtxSpec root String)
    (hdetu : ∀ acc, decodeNat none (nm.val.map (·.val)) [] = some acc →
      (¬ ∃ s, (utf8Bytes s).map (·.val) = acc) → Utf8ErrDetailCtxSpec detail String) :
    decode_alias nm ⦃ (result : core.result.Result String anyhow.Error) =>
      match result with
      | .Ok s => ∃ acc, decodeNat none (nm.val.map (·.val)) [] = some acc ∧
          (utf8Bytes s).map (·.val) = acc ∧
          ∀ a, nm.val = encodeAlias (utf8Bytes a) → 2 * nm.val.length ≤ Std.Isize.max →
            s = a
      | .Err e => root e = ErrRoot.other ∧
          ((decodeNat none (nm.val.map (·.val)) [] = none ∧
              detail e = .legacy legacy_blob.Error.BadEncoding) ∨
            ∃ acc, decodeNat none (nm.val.map (·.val)) [] = some acc ∧
              (¬ ∃ s, (utf8Bytes s).map (·.val) = acc) ∧ ∃ u, detail e = .utf8 u) ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.decode_alias_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 alloc.fmt.format,
 alloc.string.FromUtf8Error,
 std.path.PathBuf,
 std.time.SystemTime,
 alloc.string.String.from_utf8,
 core.fmt.Arguments.from_str_nonconst,
 core.str.Str.bytes,
 core.str.iter.Bytes,
 alloc.string.FromUtf8Error.Insts.CoreFmtDebug.fmt,
 alloc.string.FromUtf8Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.next] -/
#guard_msgs (whitespace := lax) in
#print axioms decode_alias_spec

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

recall tag_type_spec (tag : Tag.Tag) :
    tag_type tag ⦃ (result : TagType.TagType) =>
      result.bv = tag.bv &&& 4278190080#32 ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.tag_type_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tag_type_spec

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
open android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel
open keystore2.core.iter.traits.iterator.Iterator.map renaming default → mapDefault

recall read_characteristics_file_spec (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64)
    (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw_sec_level : SecurityLevel)
    (super_key : Option (alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn))))
    (user : utils.AndroidUserId)
    (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (fr : FileRead)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = some fr)
    (v : legacy_blob.BlobValue)
    (hv : ∀ bs, fr = .bytes bs → BlobHeaderOk bs → (∃ v', BlobValueOf bs v') → BlobValueOf bs v)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdir : (∃ bs, fr = .bytes bs ∧ (BlobHeaderOk bs ∧ BlobValueOf bs v ∨
        BlobKmPlain bs ∧ ∃ z, zconv (blobPayload bs) = .Ok z)) →
      DecryptIfRequiredContract root detail walks ∧ AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (hvc : ∀ bs, fr = .bytes bs → BlobCorrupted bs → ValueCorruptedSpec)
    (hks : (∃ bs, fr = .bytes bs ∧ (BlobHeaderOk bs ∧ BlobValueOf bs v ∧ (∃ d, v = .Generic d) ∨
        BlobKmPlain bs ∧ ∃ z, zconv (blobPayload bs) = .Ok z)) →
      KsErrCtxSpec root legacy_blob.LegacyKeyCharacteristics ∧ ValueCorruptedSpec)
    (hdctx : ∀ bs, fr = .bytes bs → BlobHeaderOk bs → BlobValueOf bs v →
      LegacyValueLocked super_key v → AnyDetailCtxSpec walks detail legacy_blob.Blob)
    (viewHw : HwMap → List key_parameter.KeyParameter)
    (viewSw : SwMap → List key_parameter.KeyParameter) (viewOpt : HwOpt → List HwMap)
    (viewFlat : HwFlat → List key_parameter.KeyParameter)
    (viewChain : ParamChain → List key_parameter.KeyParameter) (sz : Std.Usize)
    (hchar : ∀ bs, fr = .bytes bs → BlobHeaderOk bs → BlobValueOf bs v → ∀ d,
      v = .Characteristics d →
      CharacteristicsDecodeContract root walks viewHw viewSw viewOpt viewFlat viewChain sz d.val)
    (hcache : ∀ bs, fr = .bytes bs → BlobHeaderOk bs → BlobValueOf bs v → ∀ d,
      v = .CharacteristicsCache d →
      CharacteristicsCacheDecodeContract root walks viewHw viewSw viewOpt viewFlat viewChain sz
        d.val)
    (hdec : ∀ k, super_key = some k → ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      BlobValueOf bs v → ∀ iv tag d, EncryptedBlobValue v iv tag d →
      SuperKeyArc k ∧ ∃ r, superKeyDecrypt k (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref iv)
        (alloc.vec.Vec.deref tag) = ok r ∧ (∀ x, r = .Err x → walks x) ∧
      ∀ z, r = .Ok z →
        (v = .EncryptedCharacteristics iv tag d → ∃ s, zvecSlice z = ok s ∧
          CharacteristicsDecodeContract root walks viewHw viewSw viewOpt viewFlat viewChain sz
            s.val) ∧
        (v = .EncryptedGeneric iv tag d → ∃ s, zvecSlice z = ok s) ∧
        (v = .Encrypted iv tag d →
          decrypt_if_required (some k) { flags := bs.getD 2 0#u8, value := v } =
            ok (.Ok { flags := bs.getD 2 0#u8, value := .Decrypted z })) ∧
        (v ≠ .EncryptedCharacteristics iv tag d →
          KsErrCtxSpec root legacy_blob.LegacyKeyCharacteristics ∧ ValueCorruptedSpec)) :
    read_characteristics_file self uid pre al hw_sec_level super_key
      ⦃ (result : core.result.Result legacy_blob.LegacyKeyCharacteristics anyhow.Error) =>
      (fr = .absent → ∃ params, result = .Ok (.Cache params) ∧ params.val = []) ∧
      (LegacyBlobReadFailed zconv fr → ErrWithRoot root result ErrRoot.other) ∧
      (∀ bs, fr = .bytes bs → BlobCorrupted bs →
        ErrWithRoot root result (ErrRoot.ks (error.Error.Rc 8#i32))) ∧
      (∀ bs, fr = .bytes bs → BlobKmPlain bs → (∃ z, zconv (blobPayload bs) = .Ok z) →
        ErrWithRoot root result (ErrRoot.ks (error.Error.Rc 8#i32))) ∧
      (∀ bs, fr = .bytes bs → BlobHeaderOk bs → BlobValueOf bs v →
        CharacteristicsBlobOutcome root detail hw_sec_level super_key v result) ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 super_key.SuperKey,
 alloc.fmt.format,
 alloc.string.FromUtf8Error,
 alloc.sync.Arc,
 core.mem.size_of,
 core.option.IntoIter,
 keystore2_crypto.zvec.ZVec,
 decrypt_if_required,
 encode_alias,
 read_generic_blob,
 read_key_parameters,
 std.path.Path,
 std.path.PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.push_str,
 core.fmt.Arguments.from_str_nonconst,
 rustutils.android.users.multiuser_get_user_id,
 std.path.PathBuf.as_path,
 std.path.PathBuf.push,
 alloc.string.ToString.Blanket.to_string,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.iter.adapters.chain.Chain,
 core.iter.adapters.flatten.Flatten,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 super_key.SuperKey.Insts.Keystore2UtilsAesGcm.decrypt,
 super_key.SuperKey.Insts.Keystore2UtilsAesGcm.encrypt,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
 core.option.Option.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 core.iter.traits.iterator.Iterator.chain.default,
 core.iter.traits.iterator.Iterator.flatten.default,
 core.iter.traits.iterator.Iterator.map.default,
 VALUE_CORRUPTED,
 core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next,
 core.iter.adapters.flatten.Flatten.Insts.CoreIterTraitsIteratorIterator.next,
 core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
 SecurityLevel.KEYSTORE] -/
#guard_msgs (whitespace := lax) in
#print axioms read_characteristics_file_spec

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file.closure.Insts
namespace CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.LegacyBlob

recall call_mut_spec (sl : SecLevel) (value : key_parameter.KeyParameterValue) :
    call_mut sl value
      ⦃ (result : key_parameter.KeyParameter ×
          legacy_blob.LegacyBlobLoader.read_characteristics_file.closure) =>
      result = (mkKeyParameter value sl, sl) ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file.closure.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter.call_mut_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms call_mut_spec

end CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter
end keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file.closure.Insts

namespace keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file.closure_1.Insts
namespace CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.LegacyBlob

recall call_mut_spec (hks : KeystoreSecurityLevelSpec)
    (value : key_parameter.KeyParameterValue) :
    call_mut () value
      ⦃ (result : key_parameter.KeyParameter ×
          legacy_blob.LegacyBlobLoader.read_characteristics_file.closure_1) =>
      result = (mkKeyParameter value 100#i32, ()) ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file.closure_1.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter.call_mut_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.KEYSTORE] -/
#guard_msgs (whitespace := lax) in
#print axioms call_mut_spec

end CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter
end keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file.closure_1.Insts

namespace keystore2.legacy_blob.LegacyBlobLoader.read_legacy_keystore_entry.closure.Insts
namespace CoreOpsFunctionFnOnceTupleBlobOptionVecU8
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob

recall call_once_spec {F : Type} (inst : DecryptFn F)
    (c : read_legacy_keystore_entry.closure F) (blob : legacy_blob.Blob)
    (hlog : (∀ d, blob.value ≠ .Generic d) →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Info) :
    call_once inst c blob ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      (∀ d, blob.value = .Generic d → result = some d) ∧
      ((∀ d, blob.value ≠ .Generic d) → result = none) ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.read_legacy_keystore_entry.closure.Insts.CoreOpsFunctionFnOnceTupleBlobOptionVecU8.call_once_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 log.Metadata,
 log.Record,
 log.max_level,
 keystore2_crypto.zvec.ZVec,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 core.panic.location.Location,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log] -/
#guard_msgs (whitespace := lax) in
#print axioms call_once_spec

end CoreOpsFunctionFnOnceTupleBlobOptionVecU8
end keystore2.legacy_blob.LegacyBlobLoader.read_legacy_keystore_entry.closure.Insts

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open read_legacy_keystore_entry.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleBlobOptionVecU8 → entryClosureInst

recall read_legacy_keystore_entry_spec {F : Type} (inst : DecryptFn F)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : F)
    (hik : IsKeystoreAliasContract) (root : anyhow.Error → ErrRoot)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : hasKnownPrefix al.val = false → PathSpecs pview view)
    (henc : hasKnownPrefix al.val = false → EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (drops : F → Prop) (zconv : ZVecConv)
    (called : std.path.Path → F → Bool) (user : utils.AndroidUserId) (fr : FileRead)
    (v : legacy_blob.BlobValue) (a : DecryptArgs)
    (hwarn : hasKnownPrefix al.val = true →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Warn)
    (hinfo : hasKnownPrefix al.val = false → LegacyEntryIgnored inst decrypt zconv fr v a →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Info)
    (hdrop : hasKnownPrefix al.val = true ∨
      ¬ (∃ bs, fr = .bytes bs ∧ BlobHeaderOk bs ∧ BlobValueOf bs v ∧ CallbackArgs v a) →
      drops decrypt)
    (hu : hasKnownPrefix al.val = false → utils.AppUid.owning_user uid = ok user)
    (hlen : hasKnownPrefix al.val = false →
      2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (hread : hasKnownPrefix al.val = false →
      LegacyEntryReadContract inst pview file root detail walks drops zconv called fr)
    (hfile : hasKnownPrefix al.val = false →
      file (entryFileBytes (view self.path) user uid al.val) = some fr)
    (hand : hasKnownPrefix al.val = false → LegacyEntryReadOk inst decrypt zconv fr v a →
      OptionAndThenSpec (entryClosureInst inst))
    (hv : hasKnownPrefix al.val = false → ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      (∃ v', BlobValueOf bs v') → BlobValueOf bs v)
    (ha : hasKnownPrefix al.val = false → ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      BlobValueOf bs v → (∃ a', CallbackArgs v a') → CallbackArgs v a)
    (hdec : hasKnownPrefix al.val = false → ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      BlobValueOf bs v → CallbackArgs v a →
      LegacyEntryDecryptContract inst decrypt pview
        (entryFileBytes (view self.path) user uid al.val) walks detail v a bs) :
    read_legacy_keystore_entry inst self uid al decrypt
      ⦃ (result : core.result.Result (Option (alloc.vec.Vec Std.U8)) anyhow.Error) =>
      (hasKnownPrefix al.val = true → result = .Ok none) ∧
      (hasKnownPrefix al.val = false →
        (fr = .absent → result = .Ok none) ∧
        (LegacyBlobReadFailed zconv fr → ErrWithRoot root result ErrRoot.other) ∧
        (∀ bs, fr = .bytes bs → BlobCorrupted bs →
          ErrWithRoot root result (ErrRoot.ks (error.Error.Rc 8#i32))) ∧
        (∀ bs, fr = .bytes bs → BlobKmPlain bs → (∃ z, zconv (blobPayload bs) = .Ok z) →
          result = .Ok none) ∧
        (∀ bs, fr = .bytes bs → BlobHeaderOk bs → BlobValueOf bs v →
          LegacyEntryBlobOutcome inst decrypt root detail v a result)) ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.read_legacy_keystore_entry_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 log.Metadata,
 log.Record,
 log.max_level,
 alloc.fmt.format,
 alloc.string.FromUtf8Error,
 keystore2_crypto.zvec.ZVec,
 encode_alias,
 is_keystore_alias,
 read_generic_blob_decrypt_with,
 log.__private_api.loc,
 log.__private_api.log,
 std.path.Path,
 std.path.PathBuf,
 std.time.SystemTime,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 alloc.string.String.push_str,
 core.fmt.Arguments.from_str_nonconst,
 core.option.Option.and_then,
 core.panic.location.Location,
 rustutils.android.users.multiuser_get_user_id,
 std.path.PathBuf.as_path,
 std.path.PathBuf.push,
 alloc.string.ToString.Blanket.to_string,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.VALUE_CORRUPTED] -/
#guard_msgs (whitespace := lax) in
#print axioms read_legacy_keystore_entry_spec

end keystore2.legacy_blob.LegacyBlobLoader

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open legacy_blob.LegacyBlobLoader
open core.ops.function
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
open read_legacy_keystore_entry.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleBlobOptionVecU8 → entryClosureInst

recall read_legacy_keystore_entry_decrypt_fails (inst : DecryptFn utils.AppUid)
    (root : anyhow.Error → ErrRoot) (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (walks : anyhow.Error → Prop) (hinst : EntryDecryptClosure root detail walks inst)
    (hmsg : MessageSpecs)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (drops : utils.AppUid → Prop)
    (zconv : ZVecConv) (called : DecryptFn utils.AppUid → std.path.Path → utils.AppUid → Bool)
    (h64 : System.Platform.numBits = 64)
    (hrd : ReadGenericBlobDecryptWithContract h64 pview file root detail walks drops zconv called)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : utils.AppUid)
    (hpre : hasKnownPrefix al.val = false)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (bs : List Std.U8)
    (hfile : file (entryFileBytes (view self.path) user uid al.val) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs)
    (v : legacy_blob.BlobValue) (hv : BlobValueOf bs v) (a : DecryptArgs) (ha : CallbackArgs v a)
    (er : Error) (hcall : inst.call_once decrypt a = fail er) :
    read_legacy_keystore_entry inst self uid al decrypt = fail er

/-- info: 'Keystore2Verify.LegacyBlob.read_legacy_keystore_entry_decrypt_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 log.Metadata,
 log.Record,
 log.max_level,
 super_key.SuperKey,
 alloc.fmt.format,
 alloc.string.FromUtf8Error,
 keystore2_crypto.zvec.ZVec,
 encode_alias,
 is_keystore_alias,
 read_generic_blob_decrypt_with,
 log.__private_api.loc,
 log.__private_api.log,
 std.path.Path,
 std.path.PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 alloc.string.String.push_str,
 core.fmt.Arguments.from_str_nonconst,
 core.option.Option.and_then,
 core.panic.location.Location,
 rustutils.android.users.multiuser_get_user_id,
 std.path.PathBuf.as_path,
 std.path.PathBuf.push,
 alloc.string.ToString.Blanket.to_string,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 super_key.SuperKey.Insts.Keystore2UtilsAesGcm.decrypt,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 VALUE_CORRUPTED] -/
#guard_msgs (whitespace := lax) in
#print axioms read_legacy_keystore_entry_decrypt_fails

end Keystore2Verify.LegacyBlob

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob

recall remove_legacy_keystore_entry_spec (hik : IsKeystoreAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : hasKnownPrefix al.val = false → PathSpecs pview view)
    (henc : hasKnownPrefix al.val = false → EncodeAliasContract)
    (user : utils.AndroidUserId) (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (walks : anyhow.Error → Prop) (rm : core.result.Result Unit IoError)
    (rdir : core.result.Result Unit anyhow.Error)
    (hlog : hasKnownPrefix al.val = true →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Warn)
    (hu : hasKnownPrefix al.val = false → utils.AppUid.owning_user uid = ok user)
    (hlen : hasKnownPrefix al.val = false →
      2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (hrm : hasKnownPrefix al.val = false →
      ∀ pb q, make_legacy_keystore_entry_filename self uid al = ok (some pb) →
        std.path.PathBuf.as_path pb = ok q → removeFileCall q = ok rm)
    (hcalls : hasKnownPrefix al.val = false →
      LegacyEntryRemovalContract self user root rootIo walks rm rdir) :
    remove_legacy_keystore_entry self uid al
      ⦃ (result : core.result.Result Bool anyhow.Error) =>
      (hasKnownPrefix al.val = true → result = .Ok false) ∧
      (hasKnownPrefix al.val = false →
        (∀ e, rm = .Err e → ioErrorKind e = ok ioNotFound → result = .Ok false) ∧
        (∀ e k, rm = .Err e → ioErrorKind e = ok k → k ≠ ioNotFound →
          ∃ e', result = .Err e' ∧ root e' = ErrRoot.other) ∧
        (rm = .Ok () → rdir = .Ok () → result = .Ok true) ∧
        (rm = .Ok () → ∀ e, rdir = .Err e → ∃ e', result = .Err e' ∧ root e' = root e)) ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.remove_legacy_keystore_entry_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 log.Metadata,
 log.Record,
 log.max_level,
 alloc.fmt.format,
 encode_alias,
 is_keystore_alias,
 log.__private_api.loc,
 log.__private_api.log,
 std.fs.DirEntry,
 std.fs.File,
 std.fs.Metadata,
 std.fs.ReadDir,
 std.fs.metadata,
 std.fs.read_dir,
 std.fs.remove_dir,
 std.fs.remove_file,
 std.fs.rename,
 std.path.Path,
 std.path.PathBuf,
 std.time.SystemTime,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 alloc.string.String.push_str,
 core.fmt.Arguments.from_str_nonconst,
 core.io.error.Error,
 core.panic.location.Location,
 rustutils.android.users.multiuser_get_user_id,
 std.fs.File.create,
 std.fs.Metadata.modified,
 std.path.Path.is_dir,
 std.path.Path.read_dir,
 std.path.PathBuf.as_path,
 std.path.PathBuf.push,
 alloc.string.ToString.Blanket.to_string,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.io.error.Error.kind,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log,
 std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next,
 std.path.Path.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 core.io.error.Error.Insts.CoreErrorError.source,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms remove_legacy_keystore_entry_spec

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.LegacyBlob

recall extract_legacy_alias_spec (hik : IsKeystoreAliasContract) (encoded_alias : Str)
    (r : core.result.Result String anyhow.Error)
    (hdec : hasKnownPrefix encoded_alias.val = false → decode_alias encoded_alias = ok r) :
    extract_legacy_alias encoded_alias ⦃ (result : Option String) =>
      (hasKnownPrefix encoded_alias.val = true → result = none) ∧
      (hasKnownPrefix encoded_alias.val = false →
        (∀ a, r = .Ok a → result = some a) ∧ (∀ e, r = .Err e → result = none)) ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.extract_legacy_alias_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 alloc.fmt.format,
 alloc.string.FromUtf8Error,
 is_keystore_alias,
 alloc.string.String.from_utf8,
 core.fmt.Arguments.from_str_nonconst,
 core.str.Str.bytes,
 core.str.iter.Bytes,
 alloc.string.FromUtf8Error.Insts.CoreFmtDebug.fmt,
 alloc.string.FromUtf8Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.next] -/
#guard_msgs (whitespace := lax) in
#print axioms extract_legacy_alias_spec

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob

recall make_legacy_keystore_entry_filename_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hik : IsKeystoreAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (user : utils.AndroidUserId)
    (hlog : hasKnownPrefix al.val = true →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Warn)
    (hps : hasKnownPrefix al.val = false → PathSpecs pview view)
    (henc : hasKnownPrefix al.val = false → EncodeAliasContract)
    (hu : hasKnownPrefix al.val = false → utils.AppUid.owning_user uid = ok user)
    (hlen : hasKnownPrefix al.val = false →
      2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max) :
    make_legacy_keystore_entry_filename self uid al ⦃ (result : Option std.path.PathBuf) =>
      (hasKnownPrefix al.val = true → result = none) ∧
      (hasKnownPrefix al.val = false → ∃ p, result = some p ∧
        view p = entryFileBytes (view self.path) user uid al.val) ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.make_legacy_keystore_entry_filename_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 log.Metadata,
 log.Record,
 log.max_level,
 encode_alias,
 is_keystore_alias,
 log.__private_api.loc,
 log.__private_api.log,
 std.path.Path,
 std.path.PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 alloc.string.String.push_str,
 core.panic.location.Location,
 rustutils.android.users.multiuser_get_user_id,
 std.path.PathBuf.as_path,
 std.path.PathBuf.push,
 alloc.string.ToString.Blanket.to_string,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms make_legacy_keystore_entry_filename_spec

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall make_blob_filename_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (henc : EncodeAliasContract) (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (al pre : Str) (ta tp : String) (hal : utf8Bytes ta = al.val)
    (hpre : utf8Bytes tp = pre.val)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (blobFileBytes (view self.path) user uid pre.val al.val).length ≤
      Std.Isize.max) :
    make_blob_filename self uid al pre ⦃ (result : std.path.PathBuf) =>
      view result = blobFileBytes (view self.path) user uid pre.val al.val ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.make_blob_filename_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encode_alias,
 std.path.Path,
 std.path.PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.push_str,
 rustutils.android.users.multiuser_get_user_id,
 std.path.PathBuf.as_path,
 std.path.PathBuf.push,
 alloc.string.ToString.Blanket.to_string,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms make_blob_filename_spec

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall make_chr_filename_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (henc : EncodeAliasContract) (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (al pre : Str) (ta tp : String) (hal : utf8Bytes ta = al.val)
    (hpre : utf8Bytes tp = pre.val)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤
      Std.Isize.max) :
    make_chr_filename self uid al pre ⦃ (result : std.path.PathBuf) =>
      view result = chrFileBytes (view self.path) user uid pre.val al.val ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.make_chr_filename_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 encode_alias,
 std.path.Path,
 std.path.PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.push_str,
 rustutils.android.users.multiuser_get_user_id,
 std.path.PathBuf.as_path,
 std.path.PathBuf.push,
 alloc.string.ToString.Blanket.to_string,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms make_chr_filename_spec

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall make_super_key_filename_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId) :
    make_super_key_filename self user ⦃ (result : std.path.PathBuf) =>
      view result = superKeyFileBytes (view self.path) user ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.make_super_key_filename_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.path.Path,
 std.path.PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.push_str,
 std.path.PathBuf.as_path,
 std.path.PathBuf.push,
 alloc.string.ToString.Blanket.to_string,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms make_super_key_filename_spec

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall make_user_path_name_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId) :
    make_user_path_name self user ⦃ (result : std.path.PathBuf) =>
      view result = userDirBytes (view self.path) user ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.make_user_path_name_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.path.Path,
 std.path.PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.push_str,
 std.path.PathBuf.as_path,
 std.path.PathBuf.push,
 alloc.string.ToString.Blanket.to_string,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms make_user_path_name_spec

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError renaming
  next → readDirNextFn
open std.path.Path renaming is_dir → pathIsDir

recall is_empty_user_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId) (b : Bool)
    (hdir : ∀ pb p, make_user_path_name self user = ok pb →
      std.path.PathBuf.as_path pb = ok p → pathIsDir p = ok b)
    (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (dropsDir : std.fs.ReadDir → Prop)
    (hmsg : b = true → MessageSpecs)
    (hctx : b = true → IoErrCtxSpec rootIo root std.fs.ReadDir)
    (hrd : b = true → ∃ rd,
      (∀ pb p, make_user_path_name self user = ok pb →
        std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref pb = ok p →
        pathReadDirCall p = ok rd) ∧
      (∀ dir, rd = .Ok dir → ∃ o dir', readDirNextFn dir = ok (o, dir') ∧ dropsDir dir') ∧
      (∀ e, rd = .Err e →
        (∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted) ∧ ExternalsMore.IoRootSpec rootIo)) :
    is_empty_user self user ⦃ (result : core.result.Result Bool anyhow.Error) =>
      match result with
      | .Ok v => (b = false ∧ v = true) ∨
          (b = true ∧ ∀ rd,
            (∀ pb p, make_user_path_name self user = ok pb →
              std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref pb = ok p →
              pathReadDirCall p = ok rd) →
            ∃ dir, rd = .Ok dir ∧ ∀ o dir', readDirNextFn dir = ok (o, dir') → v = o.isNone)
      | .Err e' => b = true ∧ root e' = ErrRoot.other ∧ ∀ rd,
          (∀ pb p, make_user_path_name self user = ok pb →
            std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref pb = ok p →
            pathReadDirCall p = ok rd) →
          ∃ e, rd = .Err e ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.is_empty_user_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 alloc.fmt.format,
 std.fs.DirEntry,
 std.fs.File,
 std.fs.Metadata,
 std.fs.ReadDir,
 std.fs.metadata,
 std.fs.read_dir,
 std.fs.remove_file,
 std.fs.rename,
 std.path.Path,
 std.path.PathBuf,
 std.time.SystemTime,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.push_str,
 core.fmt.Arguments.from_str_nonconst,
 core.io.error.Error,
 std.fs.File.create,
 std.fs.Metadata.modified,
 std.path.Path.is_dir,
 std.path.Path.read_dir,
 std.path.PathBuf.as_path,
 std.path.PathBuf.push,
 alloc.string.ToString.Blanket.to_string,
 core.io.error.Error.kind,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 core.io.error.Error.Insts.CoreErrorError.source,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms is_empty_user_spec

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open std.fs.ReadDir.Insts renaming
  CoreIterTraitsIteratorIteratorResultDirEntryError.next → readDirNext

recall list_user_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (osBytes : std.ffi.os_str.OsStr → List Std.U8) (dropsDir : std.fs.ReadDir → Prop)
    (nm : std.fs.DirEntry → Option Str) (sz : Std.Usize)
    (hrd : ∃ rd, ReadsUserDirectory pview view self user rd ∧
      UserDirListingContract root rootIo osBytes dropsDir nm sz rd) :
    list_user self user ⦃ (result : core.result.Result (alloc.vec.Vec String) anyhow.Error) =>
      match result with
      | .Ok v => ∀ rd, ReadsUserDirectory pview view self user rd → UserDirListed nm rd v
      | .Err e' => root e' = ErrRoot.other ∧
          ∀ rd, ReadsUserDirectory pview view self user rd → UserDirListingFailed rd ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.list_user_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 alloc.fmt.format,
 core.mem.size_of,
 std.fs.DirEntry,
 std.fs.File,
 std.fs.Metadata,
 std.fs.ReadDir,
 std.fs.metadata,
 std.fs.read_dir,
 std.fs.remove_file,
 std.fs.rename,
 std.path.Path,
 std.path.PathBuf,
 std.time.SystemTime,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.push_str,
 core.fmt.Arguments.from_str_nonconst,
 core.io.error.Error,
 std.ffi.os_str.OsStr,
 std.ffi.os_str.OsString,
 std.fs.DirEntry.file_name,
 std.fs.File.create,
 std.fs.Metadata.modified,
 std.path.Path.read_dir,
 std.path.PathBuf.as_path,
 std.path.PathBuf.push,
 alloc.string.ToString.Blanket.to_string,
 core.io.error.Error.kind,
 std.ffi.os_str.OsStr.to_str,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next,
 std.path.Path.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreFmtDebug.fmt,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 core.io.error.Error.Insts.CoreErrorError.source,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt,
 std.ffi.os_str.OsString.Insts.CoreOpsDerefDerefOsStr.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms list_user_spec

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.LegacyBlob

recall with_retry_interrupted_spec {F T : Type}
    (inst : RetryFn F T) (hds : ExternalsMore.DropSafe F)
    (f : F) (r : core.result.Result T IoError) (h : inst.call f () = ok r)
    (hk : ∀ e, r = .Err e → ∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted) :
    with_retry_interrupted inst f ⦃ (result : core.result.Result T core.io.error.Error) =>
      result = r ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.with_retry_interrupted_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.path.PathBuf,
 std.time.SystemTime,
 core.io.error.Error,
 core.io.error.Error.kind] -/
#guard_msgs (whitespace := lax) in
#print axioms with_retry_interrupted_spec

recall with_retry_interrupted_not_interrupted {F T : Type}
    (inst : RetryFn F T) (f : F) (y : core.result.Result T IoError)
    (h : with_retry_interrupted inst f = ok y) :
    (∃ v, y = .Ok v) ∨
      ∃ e k, y = .Err e ∧ ioErrorKind e = ok k ∧ k ≠ ioInterrupted

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.with_retry_interrupted_not_interrupted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.io.error.Error,
 core.io.error.Error.kind] -/
#guard_msgs (whitespace := lax) in
#print axioms with_retry_interrupted_not_interrupted

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open core.ops.function renaming Fn → functionFn

recall move_keystore_file_if_exists_spec (root : anyhow.Error → ErrRoot)
    (hmsg : MessageSpecs) (rootIo : IoError → ErrRoot)
    (hctx : IoErrCtxSpec rootIo root Unit)
    (inst : functionFn legacy_blob.LegacyBlobLoader (utils.AppUid × Str × Str) std.path.PathBuf)
    (hmk : MakeFilenameClosure inst)
    (src_uid dest_uid : utils.AppUid) (src_alias dest_alias pre : Str)
    (l : legacy_blob.LegacyBlobLoader) (src dest : std.path.PathBuf)
    (hsrc : inst.call l (src_uid, src_alias, pre) = ok src)
    (hdest : inst.call l (dest_uid, dest_alias, pre) = ok dest)
    (r : core.result.Result Unit IoError) (hr : renameCall src dest = ok r)
    (hkeq : ∀ e, r = .Err e → IoKindEqSpec)
    (hk : ∀ e, r = .Err e → ∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted)
    (hroot : ∀ e k, r = .Err e → ioErrorKind e = ok k → k ≠ ioNotFound →
      ExternalsMore.IoRootSpec rootIo) :
    move_keystore_file_if_exists inst src_uid dest_uid src_alias dest_alias pre l
      ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok _ => r = .Ok () ∨ ∃ e, r = .Err e ∧ ioErrorKind e = ok ioNotFound
      | .Err e' =>
          (∃ e k, r = .Err e ∧ ioErrorKind e = ok k ∧ k ≠ ioNotFound) ∧
          root e' = ErrRoot.other ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.move_keystore_file_if_exists_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 alloc.fmt.format,
 encode_alias,
 std.fs.DirEntry,
 std.fs.File,
 std.fs.Metadata,
 std.fs.ReadDir,
 std.fs.metadata,
 std.fs.read_dir,
 std.fs.remove_file,
 std.fs.rename,
 std.path.Path,
 std.path.PathBuf,
 std.time.SystemTime,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.string.String.push_str,
 core.fmt.Arguments.from_str_nonconst,
 core.io.error.Error,
 rustutils.android.users.multiuser_get_user_id,
 std.fs.File.create,
 std.fs.Metadata.modified,
 std.path.Path.read_dir,
 std.path.PathBuf.push,
 alloc.string.ToString.Blanket.to_string,
 core.io.error.Error.kind,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
 core.io.error.Error.Insts.CoreErrorError.source,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt,
 core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms move_keystore_file_if_exists_spec

end keystore2.legacy_blob.LegacyBlobLoader

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open legacy_blob.LegacyBlobLoader
open core.ops.function renaming Fn → functionFn

recall move_keystore_file_if_exists_not_found (hkeq : IoKindEqSpec)
    (inst : functionFn legacy_blob.LegacyBlobLoader (utils.AppUid × Str × Str) std.path.PathBuf)
    (src_uid dest_uid : utils.AppUid) (src_alias dest_alias pre : Str)
    (l : legacy_blob.LegacyBlobLoader) (src dest : std.path.PathBuf)
    (hsrc : inst.call l (src_uid, src_alias, pre) = ok src)
    (hdest : inst.call l (dest_uid, dest_alias, pre) = ok dest)
    (e : IoError) (hr : renameCall src dest = ok (.Err e))
    (hk : ioErrorKind e = ok ioNotFound) :
    move_keystore_file_if_exists inst src_uid dest_uid src_alias dest_alias pre l = ok (.Ok ())

/-- info: 'Keystore2Verify.LegacyBlob.move_keystore_file_if_exists_not_found' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 alloc.fmt.format,
 std.fs.rename,
 std.path.Path,
 std.path.PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 core.fmt.Arguments.from_str_nonconst,
 core.io.error.Error,
 core.io.error.Error.kind,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt,
 core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms move_keystore_file_if_exists_not_found

end Keystore2Verify.LegacyBlob

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob

recall remove_user_dir_if_empty_spec (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Bool)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (r : core.result.Result Bool anyhow.Error) (his : is_empty_user self user = ok r)
    (hwalk : ∀ e, r = .Err e → walks e)
    (hps : r = .Ok true → PathSpecs pview view)
    (hr : r = .Ok true →
      ∀ pb q, make_user_path_name self user = ok pb →
        std.path.PathBuf.as_path pb = ok q → CallReturns (removeDirCall q)) :
    remove_user_dir_if_empty self user ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok _ => ∃ b, r = .Ok b
      | .Err e' => ∃ e, r = .Err e ∧ root e' = root e ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.remove_user_dir_if_empty_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 alloc.fmt.format,
 std.fs.DirEntry,
 std.fs.ReadDir,
 std.fs.remove_dir,
 std.path.Path,
 std.path.PathBuf,
 std.time.SystemTime,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.push_str,
 core.fmt.Arguments.from_str_nonconst,
 core.io.error.Error,
 std.path.Path.is_dir,
 std.path.Path.read_dir,
 std.path.PathBuf.as_path,
 std.path.PathBuf.push,
 alloc.string.ToString.Blanket.to_string,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 core.io.error.Error.kind,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next,
 std.path.Path.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms remove_user_dir_if_empty_spec

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open std.path.Path renaming is_file → pathIsFile

recall has_super_key_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId) (b : Bool)
    (hf : ∀ pb p, make_super_key_filename self user = ok pb →
      std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref pb = ok p → pathIsFile p = ok b) :
    has_super_key self user ⦃ (result : Bool) =>
      result = b ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.has_super_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.path.Path,
 std.path.PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.push_str,
 std.path.Path.is_file,
 std.path.PathBuf.as_path,
 std.path.PathBuf.push,
 alloc.string.ToString.Blanket.to_string,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms has_super_key_spec

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open Aeneas.Std.alloc.vec.Vec renaming deref → vecDeref
open keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error renaming try_from → tryFromVec

recall load_super_key_spec (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password) (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64)
    (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (fr : FileRead) (hfile : file (superKeyFileBytes (view self.path) user) = some fr)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hv : ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      (∃ iv' tag' data' salt' n', BlobValueOf bs (.PwEncrypted iv' tag' data' salt' n')) →
      BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (hvc : ∀ bs, fr = .bytes bs →
      (BlobCorrupted bs ∨ BlobHeaderOk bs ∧ LegacySuperKeyWrongBlob zconv bs) → ValueCorruptedSpec)
    (hks : ∀ bs, fr = .bytes bs → BlobHeaderOk bs → LegacySuperKeyWrongBlob zconv bs →
      KsErrCtxSpec root (Option keystore2_crypto.zvec.ZVec))
    (hkey : ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      BlobValueOf bs (.PwEncrypted iv tag data salt n) →
      LegacySuperKeyLoadContract root kdf pw data salt n bs) :
    load_super_key self user pw
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) =>
      (fr = .absent → result = .Ok none) ∧
      (LegacyBlobReadFailed zconv fr → ErrWithRoot root result ErrRoot.other) ∧
      (∀ bs, fr = .bytes bs → BlobCorrupted bs →
        ErrWithRoot root result (ErrRoot.ks (error.Error.Rc 8#i32))) ∧
      (∀ bs, fr = .bytes bs → BlobHeaderOk bs → LegacySuperKeyWrongBlob zconv bs →
        ErrWithRoot root result (ErrRoot.ks (error.Error.Rc 8#i32))) ∧
      (∀ bs, fr = .bytes bs → BlobHeaderOk bs →
        BlobValueOf bs (.PwEncrypted iv tag data salt n) →
        (Nat.testBit (blobByte bs 2) 0 = true →
          EncryptedLegacySuperKeyOutcome root pw salt n result) ∧
        (Nat.testBit (blobByte bs 2) 0 = false →
          PlainLegacySuperKeyOutcome root data bs result)) ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.load_super_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_crypto.aes_gcm_decrypt,
 alloc.fmt.format,
 keystore2_crypto.Password.derive_key_pbkdf2,
 keystore2_crypto.zvec.ZVec,
 read_generic_blob,
 std.path.Path,
 std.path.PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.push_str,
 core.fmt.Arguments.from_str_nonconst,
 std.path.PathBuf.as_path,
 std.path.PathBuf.push,
 alloc.string.ToString.Blanket.to_string,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.zvec.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error.try_from,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.VALUE_CORRUPTED] -/
#guard_msgs (whitespace := lax) in
#print axioms load_super_key_spec

end keystore2.legacy_blob.LegacyBlobLoader

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open legacy_blob.LegacyBlobLoader
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
open Aeneas.Std.alloc.vec.Vec renaming deref → vecDeref
open keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error renaming try_from → tryFromVec

recall load_super_key_decrypted (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64)
    (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hcc : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8)
    (gcmOpen : List Std.U8 → List Std.U8 → List Std.U8 → List Std.U8 → Option (List Std.U8))
    (hdl : DeriveKeyPbkdf2Spec kdf) (hgcm : AesGcmOpenSpec gcmOpen)
    (hglen : EcCrypto.AesGcmDecryptSpec) (pwb : List Std.U8) (hpw : PasswordBytes pw pwb)
    (bs : List Std.U8) (hfile : file (superKeyFileBytes (view self.path) user) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hv : BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (hfl : Nat.testBit (blobByte bs 2) 0 = true) (key plain : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8)
    (hder : keystore2_crypto.Password.derive_key_pbkdf2 pw (vecDeref salt) n = ok (.Ok key))
    (hk : zvecSlice key = ok ks)
    (hdec : keystore2_crypto.aes_gcm_decrypt (vecDeref data) (vecDeref iv) (vecDeref tag) ks =
      ok (.Ok plain)) :
    load_super_key self user pw
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) =>
      result = .Ok (some plain) ∧ ks.val.length = n.val ∧
      ks.val = kdf pwb salt.val n.val ∧
      ∃ s, zvecSlice plain = ok s ∧
        gcmOpen ks.val (iv.val.take 12) data.val tag.val = some s.val ∧
        s.val.length = data.val.length ⦄

/-- info: 'Keystore2Verify.LegacyBlob.load_super_key_decrypted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_crypto.aes_gcm_decrypt,
 alloc.fmt.format,
 keystore2_crypto.Password.derive_key_pbkdf2,
 keystore2_crypto.zvec.ZVec,
 read_generic_blob,
 std.path.Path,
 std.path.PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.push_str,
 core.fmt.Arguments.from_str_nonconst,
 std.path.PathBuf.as_path,
 std.path.PathBuf.push,
 alloc.string.ToString.Blanket.to_string,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.zvec.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error.try_from,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 VALUE_CORRUPTED] -/
#guard_msgs (whitespace := lax) in
#print axioms load_super_key_decrypted

example : load_super_key_decrypt_err_intent =
    (∀ (root : anyhow.Error → ErrRoot) (_hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (_hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (_hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64)
    (_hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (_hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (_hcc : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8)
    (gcmOpen : List Std.U8 → List Std.U8 → List Std.U8 → List Std.U8 → Option (List Std.U8))
    (_hdl : DeriveKeyPbkdf2Spec kdf) (_hgcm : AesGcmOpenSpec gcmOpen) (pwb : List Std.U8)
    (_hpw : PasswordBytes pw pwb)
    (bs : List Std.U8) (_hfile : file (superKeyFileBytes (view self.path) user) = some (.bytes bs))
    (_hhdr : BlobHeaderOk bs)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (_hv : BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (_hfl : Nat.testBit (blobByte bs 2) 0 = true) (key : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8) (e : keystore2_crypto.error.Error)
    (_hder : keystore2_crypto.Password.derive_key_pbkdf2 pw (vecDeref salt) n = ok (.Ok key))
    (_hk : zvecSlice key = ok ks)
    (_hdec : keystore2_crypto.aes_gcm_decrypt (vecDeref data) (vecDeref iv) (vecDeref tag) ks =
      ok (.Err e)),
    load_super_key self user pw
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = ErrRoot.crypto e ∧
        ks.val = kdf pwb salt.val n.val ∧
        ((e = .DecryptionFailed ∧ gcmOpen ks.val (iv.val.take 12) data.val tag.val = none) ∨
          ∃ ze, e = .ZVec ze) ⦄) := rfl

/-- info: 'Keystore2Verify.LegacyBlob.load_super_key_decrypt_err_intent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_crypto.aes_gcm_decrypt,
 alloc.fmt.format,
 keystore2_crypto.Password.derive_key_pbkdf2,
 keystore2_crypto.zvec.ZVec,
 read_generic_blob,
 std.path.Path,
 std.path.PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.push_str,
 core.fmt.Arguments.from_str_nonconst,
 std.path.PathBuf.as_path,
 std.path.PathBuf.push,
 alloc.string.ToString.Blanket.to_string,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.zvec.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error.try_from,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 VALUE_CORRUPTED] -/
#guard_msgs (whitespace := lax) in
#print axioms load_super_key_decrypt_err_intent

recall load_super_key_decrypt_err_lt_2g (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64)
    (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hcc : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8)
    (gcmOpen : List Std.U8 → List Std.U8 → List Std.U8 → List Std.U8 → Option (List Std.U8))
    (hdl : DeriveKeyPbkdf2Spec kdf) (hgcm : AesGcmOpenSpec gcmOpen) (pwb : List Std.U8)
    (hpw : PasswordBytes pw pwb)
    (bs : List Std.U8) (hfile : file (superKeyFileBytes (view self.path) user) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hv : BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (hfl : Nat.testBit (blobByte bs 2) 0 = true) (key : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8) (e : keystore2_crypto.error.Error)
    (hder : keystore2_crypto.Password.derive_key_pbkdf2 pw (vecDeref salt) n = ok (.Ok key))
    (hk : zvecSlice key = ok ks)
    (hdec : keystore2_crypto.aes_gcm_decrypt (vecDeref data) (vecDeref iv) (vecDeref tag) ks =
      ok (.Err e))
    (hdata_lt : data.val.length < 2 ^ 31) :
    load_super_key self user pw
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = ErrRoot.crypto e ∧
        ks.val = kdf pwb salt.val n.val ∧
        ((e = .DecryptionFailed ∧ gcmOpen ks.val (iv.val.take 12) data.val tag.val = none) ∨
          ∃ ze, e = .ZVec ze) ⦄

/-- info: 'Keystore2Verify.LegacyBlob.load_super_key_decrypt_err_lt_2g' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_crypto.aes_gcm_decrypt,
 alloc.fmt.format,
 keystore2_crypto.Password.derive_key_pbkdf2,
 keystore2_crypto.zvec.ZVec,
 read_generic_blob,
 std.path.Path,
 std.path.PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.push_str,
 core.fmt.Arguments.from_str_nonconst,
 std.path.PathBuf.as_path,
 std.path.PathBuf.push,
 alloc.string.ToString.Blanket.to_string,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.zvec.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error.try_from,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 VALUE_CORRUPTED] -/
#guard_msgs (whitespace := lax) in
#print axioms load_super_key_decrypt_err_lt_2g

end Keystore2Verify.LegacyBlob

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall remove_super_key_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hr1 : ∀ pb q, make_super_key_filename self user = ok pb →
      std.path.PathBuf.as_path pb = ok q → CallReturns (removeFileCall q))
    (r : core.result.Result Bool anyhow.Error) (his : is_empty_user self user = ok r)
    (hr2 : r = .Ok true →
      ∀ pb q, make_user_path_name self user = ok pb →
        std.path.PathBuf.as_path pb = ok q → CallReturns (removeDirCall q)) :
    remove_super_key self user ⦃ (result : Unit) =>
      result = () ⦄

/-- info: 'keystore2.legacy_blob.LegacyBlobLoader.remove_super_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 alloc.fmt.format,
 std.fs.DirEntry,
 std.fs.ReadDir,
 std.fs.remove_dir,
 std.fs.remove_file,
 std.path.Path,
 std.path.PathBuf,
 std.time.SystemTime,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.push_str,
 core.fmt.Arguments.from_str_nonconst,
 core.io.error.Error,
 std.path.Path.is_dir,
 std.path.Path.read_dir,
 std.path.PathBuf.as_path,
 std.path.PathBuf.push,
 alloc.string.ToString.Blanket.to_string,
 core.io.error.Error.kind,
 alloc.string.String.Insts.CoreConvertAsRefPath.as_ref,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next,
 std.path.Path.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.Insts.CoreCloneClone.clone,
 std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms remove_super_key_spec

end keystore2.legacy_blob.LegacyBlobLoader
