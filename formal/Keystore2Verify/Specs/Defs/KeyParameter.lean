import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Specs.Defs.DatabasePerboot

/-!
# Definitions for the statements about `key_parameter.rs`

`tagOf` is the table that pairs each variant of `KeyParameterValue` with its KeyMint tag. It is
read off the `#[key_param(tag = ...)]` attributes of the Rust enum. The four predicates sort
the variants by the shape of their payload (none, `i32`, `i64`, `Vec<u8>`); the other ten
variants hold an AIDL enum. The last section holds the assumptions about the derived
traits of those enums. Nothing here is an axiom.
-/

namespace Keystore2Verify.KeyParameter
open Aeneas Aeneas.Std Result keystore2
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open key_parameter (KeyParameterValue)

/-- The tag of a variant of `KeyParameterValue`, as the `tag = ...` attribute of the Rust enum
gives it. The payload is not looked at. Of the 63 tags, `ALGORITHM` and `EC_CURVE` are known
numbers and the other 61 are constants of the translation that can themselves fail;
`TagConstantsSpec` gives their values. -/
noncomputable def tagOf : KeyParameterValue → Result Tag.Tag
  | .Invalid => Tag.Tag.INVALID
  | .KeyPurpose _ => Tag.Tag.PURPOSE
  | .Algorithm _ => ok Tag.Tag.ALGORITHM
  | .KeySize _ => Tag.Tag.KEY_SIZE
  | .BlockMode _ => Tag.Tag.BLOCK_MODE
  | .Digest _ => Tag.Tag.DIGEST
  | .RsaOaepMgfDigest _ => Tag.Tag.RSA_OAEP_MGF_DIGEST
  | .PaddingMode _ => Tag.Tag.PADDING
  | .CallerNonce => Tag.Tag.CALLER_NONCE
  | .MinMacLength _ => Tag.Tag.MIN_MAC_LENGTH
  | .EcCurve _ => ok Tag.Tag.EC_CURVE
  | .MlDsaVariant _ => Tag.Tag.ML_DSA_VARIANT
  | .RSAPublicExponent _ => Tag.Tag.RSA_PUBLIC_EXPONENT
  | .IncludeUniqueID => Tag.Tag.INCLUDE_UNIQUE_ID
  | .BootLoaderOnly => Tag.Tag.BOOTLOADER_ONLY
  | .RollbackResistance => Tag.Tag.ROLLBACK_RESISTANCE
  | .EarlyBootOnly => Tag.Tag.EARLY_BOOT_ONLY
  | .ActiveDateTime _ => Tag.Tag.ACTIVE_DATETIME
  | .OriginationExpireDateTime _ => Tag.Tag.ORIGINATION_EXPIRE_DATETIME
  | .UsageExpireDateTime _ => Tag.Tag.USAGE_EXPIRE_DATETIME
  | .MinSecondsBetweenOps _ => Tag.Tag.MIN_SECONDS_BETWEEN_OPS
  | .MaxUsesPerBoot _ => Tag.Tag.MAX_USES_PER_BOOT
  | .UsageCountLimit _ => Tag.Tag.USAGE_COUNT_LIMIT
  | .UserID _ => Tag.Tag.USER_ID
  | .UserSecureID _ => Tag.Tag.USER_SECURE_ID
  | .NoAuthRequired => Tag.Tag.NO_AUTH_REQUIRED
  | .HardwareAuthenticatorType _ => Tag.Tag.USER_AUTH_TYPE
  | .AuthTimeout _ => Tag.Tag.AUTH_TIMEOUT
  | .AllowWhileOnBody => Tag.Tag.ALLOW_WHILE_ON_BODY
  | .TrustedUserPresenceRequired => Tag.Tag.TRUSTED_USER_PRESENCE_REQUIRED
  | .TrustedConfirmationRequired => Tag.Tag.TRUSTED_CONFIRMATION_REQUIRED
  | .UnlockedDeviceRequired => Tag.Tag.UNLOCKED_DEVICE_REQUIRED
  | .ApplicationID _ => Tag.Tag.APPLICATION_ID
  | .ApplicationData _ => Tag.Tag.APPLICATION_DATA
  | .CreationDateTime _ => Tag.Tag.CREATION_DATETIME
  | .KeyOrigin _ => Tag.Tag.ORIGIN
  | .RootOfTrust _ => Tag.Tag.ROOT_OF_TRUST
  | .OSVersion _ => Tag.Tag.OS_VERSION
  | .OSPatchLevel _ => Tag.Tag.OS_PATCHLEVEL
  | .UniqueID _ => Tag.Tag.UNIQUE_ID
  | .AttestationChallenge _ => Tag.Tag.ATTESTATION_CHALLENGE
  | .AttestationApplicationID _ => Tag.Tag.ATTESTATION_APPLICATION_ID
  | .AttestationIdBrand _ => Tag.Tag.ATTESTATION_ID_BRAND
  | .AttestationIdDevice _ => Tag.Tag.ATTESTATION_ID_DEVICE
  | .AttestationIdProduct _ => Tag.Tag.ATTESTATION_ID_PRODUCT
  | .AttestationIdSerial _ => Tag.Tag.ATTESTATION_ID_SERIAL
  | .AttestationIdIMEI _ => Tag.Tag.ATTESTATION_ID_IMEI
  | .AttestationIdSecondIMEI _ => Tag.Tag.ATTESTATION_ID_SECOND_IMEI
  | .AttestationIdMEID _ => Tag.Tag.ATTESTATION_ID_MEID
  | .AttestationIdManufacturer _ => Tag.Tag.ATTESTATION_ID_MANUFACTURER
  | .AttestationIdModel _ => Tag.Tag.ATTESTATION_ID_MODEL
  | .VendorPatchLevel _ => Tag.Tag.VENDOR_PATCHLEVEL
  | .BootPatchLevel _ => Tag.Tag.BOOT_PATCHLEVEL
  | .AssociatedData _ => Tag.Tag.ASSOCIATED_DATA
  | .Nonce _ => Tag.Tag.NONCE
  | .MacLength _ => Tag.Tag.MAC_LENGTH
  | .ResetSinceIdRotation => Tag.Tag.RESET_SINCE_ID_ROTATION
  | .ConfirmationToken _ => Tag.Tag.CONFIRMATION_TOKEN
  | .CertificateSerial _ => Tag.Tag.CERTIFICATE_SERIAL
  | .CertificateSubject _ => Tag.Tag.CERTIFICATE_SUBJECT
  | .CertificateNotBefore _ => Tag.Tag.CERTIFICATE_NOT_BEFORE
  | .CertificateNotAfter _ => Tag.Tag.CERTIFICATE_NOT_AFTER
  | .MaxBootLevel _ => Tag.Tag.MAX_BOOT_LEVEL

/-- The number of the tag of a variant of `KeyParameterValue`: the value of the constant that
`tagOf` names, as the generated AIDL code gives it
(fvs-harness/aidl/android_hardware_security_keymint/src/lib.rs:493-562, the values of Tag.aidl). -/
def tagNum : KeyParameterValue → Std.I32
  | .Invalid => 0#i32
  | .KeyPurpose _ => 536870913#i32
  | .Algorithm _ => 268435458#i32
  | .KeySize _ => 805306371#i32
  | .BlockMode _ => 536870916#i32
  | .Digest _ => 536870917#i32
  | .RsaOaepMgfDigest _ => 536871115#i32
  | .PaddingMode _ => 536870918#i32
  | .CallerNonce => 1879048199#i32
  | .MinMacLength _ => 805306376#i32
  | .EcCurve _ => 268435466#i32
  | .MlDsaVariant _ => 268435467#i32
  | .RSAPublicExponent _ => 1342177480#i32
  | .IncludeUniqueID => 1879048394#i32
  | .BootLoaderOnly => 1879048494#i32
  | .RollbackResistance => 1879048495#i32
  | .EarlyBootOnly => 1879048497#i32
  | .ActiveDateTime _ => 1610613136#i32
  | .OriginationExpireDateTime _ => 1610613137#i32
  | .UsageExpireDateTime _ => 1610613138#i32
  | .MinSecondsBetweenOps _ => 805306771#i32
  | .MaxUsesPerBoot _ => 805306772#i32
  | .UsageCountLimit _ => 805306773#i32
  | .UserID _ => 805306869#i32
  | .UserSecureID _ => (-1610612234)#i32
  | .NoAuthRequired => 1879048695#i32
  | .HardwareAuthenticatorType _ => 268435960#i32
  | .AuthTimeout _ => 805306873#i32
  | .AllowWhileOnBody => 1879048698#i32
  | .TrustedUserPresenceRequired => 1879048699#i32
  | .TrustedConfirmationRequired => 1879048700#i32
  | .UnlockedDeviceRequired => 1879048701#i32
  | .ApplicationID _ => (-1879047591)#i32
  | .ApplicationData _ => (-1879047492)#i32
  | .CreationDateTime _ => 1610613437#i32
  | .KeyOrigin _ => 268436158#i32
  | .RootOfTrust _ => (-1879047488)#i32
  | .OSVersion _ => 805307073#i32
  | .OSPatchLevel _ => 805307074#i32
  | .UniqueID _ => (-1879047485)#i32
  | .AttestationChallenge _ => (-1879047484)#i32
  | .AttestationApplicationID _ => (-1879047483)#i32
  | .AttestationIdBrand _ => (-1879047482)#i32
  | .AttestationIdDevice _ => (-1879047481)#i32
  | .AttestationIdProduct _ => (-1879047480)#i32
  | .AttestationIdSerial _ => (-1879047479)#i32
  | .AttestationIdIMEI _ => (-1879047478)#i32
  | .AttestationIdSecondIMEI _ => (-1879047469)#i32
  | .AttestationIdMEID _ => (-1879047477)#i32
  | .AttestationIdManufacturer _ => (-1879047476)#i32
  | .AttestationIdModel _ => (-1879047475)#i32
  | .VendorPatchLevel _ => 805307086#i32
  | .BootPatchLevel _ => 805307087#i32
  | .AssociatedData _ => (-1879047192)#i32
  | .Nonce _ => (-1879047191)#i32
  | .MacLength _ => 805307371#i32
  | .ResetSinceIdRotation => 1879049196#i32
  | .ConfirmationToken _ => (-1879047187)#i32
  | .CertificateSerial _ => (-2147482642)#i32
  | .CertificateSubject _ => (-1879047185)#i32
  | .CertificateNotBefore _ => 1610613744#i32
  | .CertificateNotAfter _ => 1610613745#i32
  | .MaxBootLevel _ => 805307378#i32

/-- Assumption about external constants: the 61 constants of the AIDL enum `Tag` that `tagOf`
names have the values of Tag.aidl (records
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-invalid`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-purpose`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-key-size`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-block-mode`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-digest`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-rsa-oaep-mgf-digest`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-padding`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-caller-nonce`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-min-mac-length`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-ml-dsa-variant`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-rsa-public-exponent`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-include-unique-id`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-bootloader-only`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-rollback-resistance`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-early-boot-only`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-active-datetime`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-origination-expire-datetime`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-usage-expire-datetime`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-min-seconds-between-ops`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-max-uses-per-boot`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-usage-count-limit`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-user-id`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-user-secure-id`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-no-auth-required`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-user-auth-type`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-auth-timeout`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-allow-while-on-body`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-trusted-user-presence-required`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-trusted-confirmation-required`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-unlocked-device-required`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-application-id`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-application-data`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-creation-datetime`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-origin`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-root-of-trust`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-os-version`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-os-patchlevel`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-unique-id`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-attestation-challenge`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-attestation-application-id`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-attestation-id-brand`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-attestation-id-device`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-attestation-id-product`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-attestation-id-serial`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-attestation-id-imei`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-attestation-id-second-imei`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-attestation-id-meid`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-attestation-id-manufacturer`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-attestation-id-model`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-vendor-patchlevel`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-boot-patchlevel`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-associated-data`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-nonce`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-mac-length`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-reset-since-id-rotation`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-confirmation-token`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-certificate-serial`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-certificate-subject`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-certificate-not-before`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-certificate-not-after`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-tag-tag-max-boot-level`).
Source: the generated code
(fvs-harness/aidl/android_hardware_security_keymint/src/lib.rs:493-562), which gives each constant
its number from Tag.aidl.
The constants are read by the `#[key_param(tag = ...)]` attributes of key_parameter.rs:825, which
`get_tag` and the conversions expand.
Domain: the 61 constants; call sites: all translated uses (not restricted). -/
def TagConstantsSpec : Prop :=
  ExternalsMore.AidlConstAssumption Tag.Tag.INVALID 0#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.PURPOSE 536870913#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.KEY_SIZE 805306371#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.BLOCK_MODE 536870916#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.DIGEST 536870917#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.RSA_OAEP_MGF_DIGEST 536871115#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.PADDING 536870918#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.CALLER_NONCE 1879048199#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.MIN_MAC_LENGTH 805306376#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.ML_DSA_VARIANT 268435467#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.RSA_PUBLIC_EXPONENT 1342177480#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.INCLUDE_UNIQUE_ID 1879048394#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.BOOTLOADER_ONLY 1879048494#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.ROLLBACK_RESISTANCE 1879048495#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.EARLY_BOOT_ONLY 1879048497#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.ACTIVE_DATETIME 1610613136#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.ORIGINATION_EXPIRE_DATETIME 1610613137#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.USAGE_EXPIRE_DATETIME 1610613138#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.MIN_SECONDS_BETWEEN_OPS 805306771#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.MAX_USES_PER_BOOT 805306772#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.USAGE_COUNT_LIMIT 805306773#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.USER_ID 805306869#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.USER_SECURE_ID (-1610612234)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.NO_AUTH_REQUIRED 1879048695#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.USER_AUTH_TYPE 268435960#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.AUTH_TIMEOUT 805306873#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.ALLOW_WHILE_ON_BODY 1879048698#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.TRUSTED_USER_PRESENCE_REQUIRED 1879048699#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.TRUSTED_CONFIRMATION_REQUIRED 1879048700#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.UNLOCKED_DEVICE_REQUIRED 1879048701#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.APPLICATION_ID (-1879047591)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.APPLICATION_DATA (-1879047492)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.CREATION_DATETIME 1610613437#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.ORIGIN 268436158#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.ROOT_OF_TRUST (-1879047488)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.OS_VERSION 805307073#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.OS_PATCHLEVEL 805307074#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.UNIQUE_ID (-1879047485)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.ATTESTATION_CHALLENGE (-1879047484)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.ATTESTATION_APPLICATION_ID (-1879047483)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.ATTESTATION_ID_BRAND (-1879047482)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.ATTESTATION_ID_DEVICE (-1879047481)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.ATTESTATION_ID_PRODUCT (-1879047480)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.ATTESTATION_ID_SERIAL (-1879047479)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.ATTESTATION_ID_IMEI (-1879047478)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.ATTESTATION_ID_SECOND_IMEI (-1879047469)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.ATTESTATION_ID_MEID (-1879047477)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.ATTESTATION_ID_MANUFACTURER (-1879047476)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.ATTESTATION_ID_MODEL (-1879047475)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.VENDOR_PATCHLEVEL 805307086#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.BOOT_PATCHLEVEL 805307087#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.ASSOCIATED_DATA (-1879047192)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.NONCE (-1879047191)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.MAC_LENGTH 805307371#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.RESET_SINCE_ID_ROTATION 1879049196#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.CONFIRMATION_TOKEN (-1879047187)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.CERTIFICATE_SERIAL (-2147482642)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.CERTIFICATE_SUBJECT (-1879047185)#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.CERTIFICATE_NOT_BEFORE 1610613744#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.CERTIFICATE_NOT_AFTER 1610613745#i32 ∧
  ExternalsMore.AidlConstAssumption Tag.Tag.MAX_BOOT_LEVEL 805307378#i32

/-! ## The conversions to and from the KeyMint `KeyParameter`

The macro `implement_try_from_to_km_parameter!` (key_parameter.rs:537-660) generates the two
`From` conversions between `KeyParameterValue` and KeyMint's `KeyParameter`. The translation keeps
both opaque; the contracts below state them from the macro and the attributes of the enum. -/

/-- The union arm of KeyMint's `KeyParameterValue` that the conversion `From<KeyParameterValue>
for KeyParameter` builds for a variant: the payload in the arm that the `field = ...` attribute
names, and for a variant without payload the arm with `KpDefault::default()`, `true` for a
`BoolValue` and 0 for `Invalid` (key_parameter.rs:521-535, 611-645, 822-1050). -/
def kmArm : KeyParameterValue → KeyParameterValue.KeyParameterValue
  | .Invalid => .Invalid 0#i32
  | .KeyPurpose x => .KeyPurpose x
  | .Algorithm x => .Algorithm x
  | .KeySize x => .Integer x
  | .BlockMode x => .BlockMode x
  | .Digest x => .Digest x
  | .RsaOaepMgfDigest x => .Digest x
  | .PaddingMode x => .PaddingMode x
  | .CallerNonce => .BoolValue true
  | .MinMacLength x => .Integer x
  | .EcCurve x => .EcCurve x
  | .MlDsaVariant x => .MlDsaVariant x
  | .RSAPublicExponent x => .LongInteger x
  | .IncludeUniqueID => .BoolValue true
  | .BootLoaderOnly => .BoolValue true
  | .RollbackResistance => .BoolValue true
  | .EarlyBootOnly => .BoolValue true
  | .ActiveDateTime x => .DateTime x
  | .OriginationExpireDateTime x => .DateTime x
  | .UsageExpireDateTime x => .DateTime x
  | .MinSecondsBetweenOps x => .Integer x
  | .MaxUsesPerBoot x => .Integer x
  | .UsageCountLimit x => .Integer x
  | .UserID x => .Integer x
  | .UserSecureID x => .LongInteger x
  | .NoAuthRequired => .BoolValue true
  | .HardwareAuthenticatorType x => .HardwareAuthenticatorType x
  | .AuthTimeout x => .Integer x
  | .AllowWhileOnBody => .BoolValue true
  | .TrustedUserPresenceRequired => .BoolValue true
  | .TrustedConfirmationRequired => .BoolValue true
  | .UnlockedDeviceRequired => .BoolValue true
  | .ApplicationID x => .Blob x
  | .ApplicationData x => .Blob x
  | .CreationDateTime x => .DateTime x
  | .KeyOrigin x => .Origin x
  | .RootOfTrust x => .Blob x
  | .OSVersion x => .Integer x
  | .OSPatchLevel x => .Integer x
  | .UniqueID x => .Blob x
  | .AttestationChallenge x => .Blob x
  | .AttestationApplicationID x => .Blob x
  | .AttestationIdBrand x => .Blob x
  | .AttestationIdDevice x => .Blob x
  | .AttestationIdProduct x => .Blob x
  | .AttestationIdSerial x => .Blob x
  | .AttestationIdIMEI x => .Blob x
  | .AttestationIdSecondIMEI x => .Blob x
  | .AttestationIdMEID x => .Blob x
  | .AttestationIdManufacturer x => .Blob x
  | .AttestationIdModel x => .Blob x
  | .VendorPatchLevel x => .Integer x
  | .BootPatchLevel x => .Integer x
  | .AssociatedData x => .Blob x
  | .Nonce x => .Blob x
  | .MacLength x => .Integer x
  | .ResetSinceIdRotation => .BoolValue true
  | .ConfirmationToken x => .Blob x
  | .CertificateSerial x => .Blob x
  | .CertificateSubject x => .Blob x
  | .CertificateNotBefore x => .DateTime x
  | .CertificateNotAfter x => .DateTime x
  | .MaxBootLevel x => .Integer x

/-- The KeyMint parameter `kp` fits the variant `w`: its tag is the tag of `w` and its union arm is
the arm of `w` with the payload of `w`; for a variant without payload any value in the arm fits
(the pattern `$field_name(_)` of key_parameter.rs:596). -/
def Fits (kp : KeyParameter.KeyParameter) (w : KeyParameterValue) : Prop :=
  kp.tag = tagNum w ∧
    (kp.value = kmArm w ∨
      (∃ b b', kmArm w = .BoolValue b ∧ kp.value = .BoolValue b') ∨
      (∃ i i', kmArm w = .Invalid i ∧ kp.value = .Invalid i'))

/-- `From<KeyParameter> for KeyParameterValue` makes `v` of `kp`: `kp` fits `v`, or no variant fits
`kp` and `v` is `Invalid` (the fallback arm `_ => Invalid`, key_parameter.rs:600-608). The tags of
the variants are pairwise different, so at most one variant fits. -/
def DecodesTo (kp : KeyParameter.KeyParameter) (v : KeyParameterValue) : Prop :=
  Fits kp v ∨ (v = .Invalid ∧ ∀ w, ¬ Fits kp w)

/-- Unproved assumption about keystore2 code: `From<KeyParameterValue> for KeyParameter` (the
shape of the contract, over the function `from_`): it never panics and returns the parameter with
the tag of the variant (`tagNum`) and its arm (`kmArm`).
Intent: the expansion documented at key_parameter.rs:557-570; the tests
`test_convert_to_wire_invalid`, `test_convert_to_wire_bool`, `test_convert_to_wire_integer`,
`test_convert_to_wire_long_integer`, `test_convert_to_wire_blob` (key_parameter/wire_tests.rs:26,
34, 42, 56, 67).
Domain: every value; call sites: key_parameter.rs:1107, 1114 (`into_key_parameter`,
`into_authorization`); utils.rs:508 (`key_parameters_to_authorizations`). -/
def KmParamFromValueAssumption
    (from_ : KeyParameterValue → Result KeyParameter.KeyParameter) : Prop :=
  ∀ v, from_ v = ok { tag := tagNum v, value := kmArm v }

/-- Unproved assumption about keystore2 code: `From<KeyParameterValue> for KeyParameter`
(key_parameter.rs:639-645, generated by the macro; record below, no line break possible):
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-keyparameter-keyparameter-insts-coreconvertfromkeyparametervalue-from`.
It is `KmParamFromValueAssumption` at the opaque function.
Intent: key_parameter.rs:557-570; key_parameter/wire_tests.rs:26-78.
The calls are the `into` of `into_key_parameter` and `into_authorization` (key_parameter.rs:1107,
1114); `key_parameters_to_authorizations` reaches the second through `into_authorization`
(utils.rs:508).
Domain: every value; call sites: all translated uses (not restricted). -/
def KmParamFromValueContract : Prop :=
  KmParamFromValueAssumption KeyParameter.KeyParameter.Insts.CoreConvertFromKeyParameterValue.from

/-- Unproved assumption about keystore2 code: `From<KeyParameter> for KeyParameterValue` (the
shape of the contract, over the function `from_`): it never panics, and the value it returns is
the variant that the parameter fits, or `Invalid` when no variant fits (a tag that keystore2 does
not know, or a tag with the wrong union arm) (`DecodesTo`).
Intent: the expansion documented at key_parameter.rs:545-555 (the fallback to `Invalid`); the tests
`test_convert_from_wire_invalid`, `test_convert_from_wire_bool`, `test_convert_from_wire_integer`,
`test_convert_from_wire_long_integer`, `test_convert_from_wire_blob`
(key_parameter/wire_tests.rs:83, 88, 94, 102, 110).
Domain: every KeyMint parameter; call sites: utils.rs:255 (`key_characteristics_to_internal`). -/
def ValueFromKmParamAssumption
    (from_ : KeyParameter.KeyParameter → Result KeyParameterValue) : Prop :=
  ∀ kp, ∃ v, from_ kp = ok v ∧ DecodesTo kp v

/-- Unproved assumption about keystore2 code: `From<KeyParameter> for KeyParameterValue`
(key_parameter.rs:601-608, generated by the macro; record
`ks2-ext-key-parameter-keyparametervalue-insts-coreconvertfromkeyparameter-from`). It is
`ValueFromKmParamAssumption` at the opaque function.
Intent: key_parameter.rs:545-555; key_parameter/wire_tests.rs:83-115.
The call is the `into` of `key_characteristics_to_internal` (utils.rs:255).
Domain: every KeyMint parameter; call sites: all translated uses (not restricted). -/
def ValueFromKmParamContract : Prop :=
  ValueFromKmParamAssumption key_parameter.KeyParameterValue.Insts.CoreConvertFromKeyParameter.from

/-- The variants of `KeyParameterValue` that carry no payload. -/
def IsUnitValue (v : KeyParameterValue) : Prop :=
  v = KeyParameterValue.Invalid ∨ v = KeyParameterValue.CallerNonce ∨
  v = KeyParameterValue.IncludeUniqueID ∨ v = KeyParameterValue.BootLoaderOnly ∨
  v = KeyParameterValue.RollbackResistance ∨
  v = KeyParameterValue.EarlyBootOnly ∨ v = KeyParameterValue.NoAuthRequired ∨
  v = KeyParameterValue.AllowWhileOnBody ∨
  v = KeyParameterValue.TrustedUserPresenceRequired ∨
  v = KeyParameterValue.TrustedConfirmationRequired ∨
  v = KeyParameterValue.UnlockedDeviceRequired ∨
  v = KeyParameterValue.ResetSinceIdRotation

/-- The variants of `KeyParameterValue` whose payload is an `i32`. -/
def IsI32Ctor (c : Std.I32 → KeyParameterValue) : Prop :=
  c = KeyParameterValue.KeySize ∨ c = KeyParameterValue.MinMacLength ∨
  c = KeyParameterValue.MinSecondsBetweenOps ∨
  c = KeyParameterValue.MaxUsesPerBoot ∨ c = KeyParameterValue.UsageCountLimit ∨
  c = KeyParameterValue.UserID ∨ c = KeyParameterValue.AuthTimeout ∨
  c = KeyParameterValue.OSVersion ∨ c = KeyParameterValue.OSPatchLevel ∨
  c = KeyParameterValue.VendorPatchLevel ∨
  c = KeyParameterValue.BootPatchLevel ∨ c = KeyParameterValue.MacLength ∨
  c = KeyParameterValue.MaxBootLevel

/-- The variants of `KeyParameterValue` whose payload is an `i64`. -/
def IsI64Ctor (c : Std.I64 → KeyParameterValue) : Prop :=
  c = KeyParameterValue.RSAPublicExponent ∨
  c = KeyParameterValue.ActiveDateTime ∨
  c = KeyParameterValue.OriginationExpireDateTime ∨
  c = KeyParameterValue.UsageExpireDateTime ∨
  c = KeyParameterValue.UserSecureID ∨ c = KeyParameterValue.CreationDateTime ∨
  c = KeyParameterValue.CertificateNotBefore ∨
  c = KeyParameterValue.CertificateNotAfter

/-- The variants of `KeyParameterValue` whose payload is a `Vec<u8>`. -/
def IsVecCtor (c : alloc.vec.Vec Std.U8 → KeyParameterValue) : Prop :=
  c = KeyParameterValue.ApplicationID ∨ c = KeyParameterValue.ApplicationData ∨
  c = KeyParameterValue.RootOfTrust ∨ c = KeyParameterValue.UniqueID ∨
  c = KeyParameterValue.AttestationChallenge ∨
  c = KeyParameterValue.AttestationApplicationID ∨
  c = KeyParameterValue.AttestationIdBrand ∨
  c = KeyParameterValue.AttestationIdDevice ∨
  c = KeyParameterValue.AttestationIdProduct ∨
  c = KeyParameterValue.AttestationIdSerial ∨
  c = KeyParameterValue.AttestationIdIMEI ∨
  c = KeyParameterValue.AttestationIdSecondIMEI ∨
  c = KeyParameterValue.AttestationIdMEID ∨
  c = KeyParameterValue.AttestationIdManufacturer ∨
  c = KeyParameterValue.AttestationIdModel ∨
  c = KeyParameterValue.AssociatedData ∨ c = KeyParameterValue.Nonce ∨
  c = KeyParameterValue.ConfirmationToken ∨
  c = KeyParameterValue.CertificateSerial ∨
  c = KeyParameterValue.CertificateSubject

open HardwareAuthenticatorType.HardwareAuthenticatorType.Insts in
/-- The equality of `HardwareAuthenticatorType` under a short name, because the name that the
translation gives it does not fit on one line. -/
noncomputable abbrev hardwareAuthenticatorTypeEq :=
  CoreCmpPartialEqHardwareAuthenticatorType.eq

/-! ## The traits of the AIDL enums in a key parameter

One assumption per enum, about its three derived traits; the shared form is in
`ExternalsMore.lean`. -/

/-- Assumption about external functions: the derived `PartialEq`, `Clone` and `Ord` of the AIDL
enum `KeyPurpose` (records
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-keypurpose-keypurpose-insts-corecmppartialeqkeypurpose-eq`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-keypurpose-keypurpose-insts-corecloneclone-clone`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-keypurpose-keypurpose-insts-corecmpord-cmp`).
It is `AidlEqAssumption`, `AidlCloneAssumption` and `AidlCmpAssumption` at the extracted symbols.
Source: `declare_binder_enum!` (fvs-harness/binder/src/lib.rs:471), the traits of the backing
`i32`.
The calls are the derived traits of `KeyParameterValue` (key_parameter.rs:825).
Domain: every `KeyPurpose`; call sites: all translated uses (not restricted). -/
def KeyPurposeTraitsSpec : Prop :=
  ExternalsMore.AidlEqAssumption KeyPurpose.KeyPurpose.Insts.CoreCmpPartialEqKeyPurpose.eq ∧
    ExternalsMore.AidlCloneAssumption KeyPurpose.KeyPurpose.Insts.CoreCloneClone.clone ∧
    ExternalsMore.AidlCmpAssumption KeyPurpose.KeyPurpose.Insts.CoreCmpOrd.cmp

/-- Assumption about external functions: the derived `PartialEq`, `Clone` and `Ord` of the AIDL
enum `Algorithm` (records
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-algorithm-algorithm-insts-corecmppartialeqalgorithm-eq`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-algorithm-algorithm-insts-corecloneclone-clone`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-algorithm-algorithm-insts-corecmpord-cmp`).
It is `AidlEqAssumption`, `AidlCloneAssumption` and `AidlCmpAssumption` at the extracted symbols.
Source: `declare_binder_enum!` (fvs-harness/binder/src/lib.rs:471), the traits of the backing
`i32`.
The calls are the derived traits of `KeyParameterValue` (key_parameter.rs:825).
Domain: every `Algorithm`; call sites: all translated uses (not restricted). -/
def AlgorithmTraitsSpec : Prop :=
  ExternalsMore.AidlEqAssumption Algorithm.Algorithm.Insts.CoreCmpPartialEqAlgorithm.eq ∧
    ExternalsMore.AidlCloneAssumption Algorithm.Algorithm.Insts.CoreCloneClone.clone ∧
    ExternalsMore.AidlCmpAssumption Algorithm.Algorithm.Insts.CoreCmpOrd.cmp

/-- Assumption about external functions: the derived `PartialEq`, `Clone` and `Ord` of the AIDL
enum `BlockMode` (records
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-blockmode-blockmode-insts-corecmppartialeqblockmode-eq`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-blockmode-blockmode-insts-corecloneclone-clone`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-blockmode-blockmode-insts-corecmpord-cmp`).
It is `AidlEqAssumption`, `AidlCloneAssumption` and `AidlCmpAssumption` at the extracted symbols.
Source: `declare_binder_enum!` (fvs-harness/binder/src/lib.rs:471), the traits of the backing
`i32`.
The calls are the derived traits of `KeyParameterValue` (key_parameter.rs:825).
Domain: every `BlockMode`; call sites: all translated uses (not restricted). -/
def BlockModeTraitsSpec : Prop :=
  ExternalsMore.AidlEqAssumption BlockMode.BlockMode.Insts.CoreCmpPartialEqBlockMode.eq ∧
    ExternalsMore.AidlCloneAssumption BlockMode.BlockMode.Insts.CoreCloneClone.clone ∧
    ExternalsMore.AidlCmpAssumption BlockMode.BlockMode.Insts.CoreCmpOrd.cmp

/-- Assumption about external functions: the derived `PartialEq`, `Clone` and `Ord` of the AIDL
enum `Digest` (records
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-digest-digest-insts-corecmppartialeqdigest-eq`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-digest-digest-insts-corecloneclone-clone`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-digest-digest-insts-corecmpord-cmp`).
It is `AidlEqAssumption`, `AidlCloneAssumption` and `AidlCmpAssumption` at the extracted symbols.
Source: `declare_binder_enum!` (fvs-harness/binder/src/lib.rs:471), the traits of the backing
`i32`.
The calls are the derived traits of `KeyParameterValue` (key_parameter.rs:825).
Domain: every `Digest`; call sites: all translated uses (not restricted). -/
def DigestTraitsSpec : Prop :=
  ExternalsMore.AidlEqAssumption Digest.Digest.Insts.CoreCmpPartialEqDigest.eq ∧
    ExternalsMore.AidlCloneAssumption Digest.Digest.Insts.CoreCloneClone.clone ∧
    ExternalsMore.AidlCmpAssumption Digest.Digest.Insts.CoreCmpOrd.cmp

/-- Assumption about external functions: the derived `PartialEq`, `Clone` and `Ord` of the AIDL
enum `PaddingMode` (records
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-paddingmode-paddingmode-insts-corecmppartialeqpaddingmode-eq`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-paddingmode-paddingmode-insts-corecloneclone-clone`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-paddingmode-paddingmode-insts-corecmpord-cmp`).
It is `AidlEqAssumption`, `AidlCloneAssumption` and `AidlCmpAssumption` at the extracted symbols.
Source: `declare_binder_enum!` (fvs-harness/binder/src/lib.rs:471), the traits of the backing
`i32`.
The calls are the derived traits of `KeyParameterValue` (key_parameter.rs:825).
Domain: every `PaddingMode`; call sites: all translated uses (not restricted). -/
def PaddingModeTraitsSpec : Prop :=
  ExternalsMore.AidlEqAssumption PaddingMode.PaddingMode.Insts.CoreCmpPartialEqPaddingMode.eq ∧
    ExternalsMore.AidlCloneAssumption PaddingMode.PaddingMode.Insts.CoreCloneClone.clone ∧
    ExternalsMore.AidlCmpAssumption PaddingMode.PaddingMode.Insts.CoreCmpOrd.cmp

/-- Assumption about external functions: the derived `PartialEq`, `Clone` and `Ord` of the AIDL
enum `EcCurve` (records
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-eccurve-eccurve-insts-corecmppartialeqeccurve-eq`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-eccurve-eccurve-insts-corecloneclone-clone`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-eccurve-eccurve-insts-corecmpord-cmp`).
It is `AidlEqAssumption`, `AidlCloneAssumption` and `AidlCmpAssumption` at the extracted symbols.
Source: `declare_binder_enum!` (fvs-harness/binder/src/lib.rs:471), the traits of the backing
`i32`.
The calls are the derived traits of `KeyParameterValue` (key_parameter.rs:825).
Domain: every `EcCurve`; call sites: all translated uses (not restricted). -/
def EcCurveTraitsSpec : Prop :=
  ExternalsMore.AidlEqAssumption EcCurve.EcCurve.Insts.CoreCmpPartialEqEcCurve.eq ∧
    ExternalsMore.AidlCloneAssumption EcCurve.EcCurve.Insts.CoreCloneClone.clone ∧
    ExternalsMore.AidlCmpAssumption EcCurve.EcCurve.Insts.CoreCmpOrd.cmp

/-- Assumption about external functions: the derived `PartialEq`, `Clone` and `Ord` of the AIDL
enum `MlDsaVariant` (records
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-mldsavariant-mldsavariant-insts-corecmppartialeqmldsavariant-eq`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-mldsavariant-mldsavariant-insts-corecloneclone-clone`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-mldsavariant-mldsavariant-insts-corecmpord-cmp`).
It is `AidlEqAssumption`, `AidlCloneAssumption` and `AidlCmpAssumption` at the extracted symbols.
Source: `declare_binder_enum!` (fvs-harness/binder/src/lib.rs:471), the traits of the backing
`i32`.
The calls are the derived traits of `KeyParameterValue` (key_parameter.rs:825).
Domain: every `MlDsaVariant`; call sites: all translated uses (not restricted). -/
def MlDsaVariantTraitsSpec : Prop :=
  ExternalsMore.AidlEqAssumption MlDsaVariant.MlDsaVariant.Insts.CoreCmpPartialEqMlDsaVariant.eq ∧
    ExternalsMore.AidlCloneAssumption MlDsaVariant.MlDsaVariant.Insts.CoreCloneClone.clone ∧
    ExternalsMore.AidlCmpAssumption MlDsaVariant.MlDsaVariant.Insts.CoreCmpOrd.cmp

/-- Assumption about external functions: the derived `PartialEq`, `Clone` and `Ord` of the AIDL
enum `KeyOrigin` (records
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-keyorigin-keyorigin-insts-corecmppartialeqkeyorigin-eq`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-keyorigin-keyorigin-insts-corecloneclone-clone`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-keyorigin-keyorigin-insts-corecmpord-cmp`).
It is `AidlEqAssumption`, `AidlCloneAssumption` and `AidlCmpAssumption` at the extracted symbols.
Source: `declare_binder_enum!` (fvs-harness/binder/src/lib.rs:471), the traits of the backing
`i32`.
The calls are the derived traits of `KeyParameterValue` (key_parameter.rs:825).
Domain: every `KeyOrigin`; call sites: all translated uses (not restricted). -/
def KeyOriginTraitsSpec : Prop :=
  ExternalsMore.AidlEqAssumption KeyOrigin.KeyOrigin.Insts.CoreCmpPartialEqKeyOrigin.eq ∧
    ExternalsMore.AidlCloneAssumption KeyOrigin.KeyOrigin.Insts.CoreCloneClone.clone ∧
    ExternalsMore.AidlCmpAssumption KeyOrigin.KeyOrigin.Insts.CoreCmpOrd.cmp

/-- Assumption about external functions: the derived `PartialEq`, `Clone` and `Ord` of the AIDL
enum `SecurityLevel` (records
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-securitylevel-securitylevel-insts-corecmppartialeqsecuritylevel-eq`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-securitylevel-securitylevel-insts-corecloneclone-clone`,
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-securitylevel-securitylevel-insts-corecmpord-cmp`).
It is `AidlEqAssumption`, `AidlCloneAssumption` and `AidlCmpAssumption` at the extracted symbols.
Source: `declare_binder_enum!` (fvs-harness/binder/src/lib.rs:471), the traits of the backing
`i32`.
The calls are the derived traits of `KeyParameter` (key_parameter.rs:1059).
Domain: every `SecurityLevel`; call sites: all translated uses (not restricted). -/
def SecurityLevelTraitsSpec : Prop :=
  ExternalsMore.AidlEqAssumption
      SecurityLevel.SecurityLevel.Insts.CoreCmpPartialEqSecurityLevel.eq ∧
    ExternalsMore.AidlCloneAssumption SecurityLevel.SecurityLevel.Insts.CoreCloneClone.clone ∧
    ExternalsMore.AidlCmpAssumption SecurityLevel.SecurityLevel.Insts.CoreCmpOrd.cmp

/-- The trait calls of `cmp` on two values of the same enum variant return. -/
def KeyParameterEnumCmpContract (self other : KeyParameterValue) : Prop :=
  (∀ a b, self = .KeyPurpose a → other = .KeyPurpose b → KeyPurposeTraitsSpec) ∧
  (∀ a b, self = .Algorithm a → other = .Algorithm b → AlgorithmTraitsSpec) ∧
  (∀ a b, self = .BlockMode a → other = .BlockMode b → BlockModeTraitsSpec) ∧
  (∀ a b, self = .Digest a → other = .Digest b → DigestTraitsSpec) ∧
  (∀ a b, self = .RsaOaepMgfDigest a → other = .RsaOaepMgfDigest b → DigestTraitsSpec) ∧
  (∀ a b, self = .PaddingMode a → other = .PaddingMode b → PaddingModeTraitsSpec) ∧
  (∀ a b, self = .EcCurve a → other = .EcCurve b → EcCurveTraitsSpec) ∧
  (∀ a b, self = .MlDsaVariant a → other = .MlDsaVariant b → MlDsaVariantTraitsSpec) ∧
  (∀ a b, self = .HardwareAuthenticatorType a → other = .HardwareAuthenticatorType b →
    ExternalsMore.HardwareAuthenticatorTypeTraitsSpec) ∧
  (∀ a b, self = .KeyOrigin a → other = .KeyOrigin b → KeyOriginTraitsSpec)

/-- On two values of the same enum variant, `cmp` compares their `i32` codes. -/
def KeyParameterEnumCmp (self other : KeyParameterValue) (result : Ordering) : Prop :=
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
    result = compare (a : Std.I32).val (b : Std.I32).val)

end Keystore2Verify.KeyParameter
