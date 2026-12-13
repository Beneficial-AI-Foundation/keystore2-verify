import Keystore2Verify.Specs.Defs.Database

/-!
# Spec theorems for `Uuid`

`Uuid` is a 16-byte identifier of a KeyMint instance. The statements cover the derived
`clone`, `default`, `eq`, `cmp` and `partial_cmp`, the conversion `deref` to the byte array,
and `From<SecurityLevel>`.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.Uuid.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::clone::Clone for keystore2::database::Uuid}::clone`**

exact: `clone` never fails and returns its argument. -/
@[step]
theorem clone_spec (self : database.Uuid) :
    clone self ⦃ (result : database.Uuid) =>
      result = self ⦄ := by
  sorry

end keystore2.database.Uuid.Insts.CoreCloneClone

namespace keystore2.database.Uuid.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::default::Default for keystore2::database::Uuid}::default`**

exact: `default` never fails and returns the 16 zero bytes. -/
@[step]
theorem default_spec :
    default ⦃ (result : database.Uuid) =>
      result.val = List.replicate 16 (0#u8) ⦄ := by
  sorry

end keystore2.database.Uuid.Insts.CoreDefaultDefault

namespace keystore2.database.Uuid.Insts.CoreCmpPartialEqUuid
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialEq<keystore2::database::Uuid> for keystore2::database::Uuid}::eq`**

exact: `eq` never fails. It returns `true` exactly when the 16 bytes are equal. -/
@[step]
theorem eq_spec (self other : database.Uuid) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  sorry

end keystore2.database.Uuid.Insts.CoreCmpPartialEqUuid

namespace keystore2.database.Uuid.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for `keystore2::database::{impl core::cmp::Ord for keystore2::database::Uuid}::cmp`**

conditional: `cmp` returns the lexicographic order of the 16 bytes. Hypothesis:
`ArrayU8Cmp16Spec` (assumption about the `cmp` of byte arrays). -/
@[step]
theorem cmp_spec (self other : database.Uuid) (h : ArrayU8Cmp16Spec) :
    cmp self other ⦃ (result : Ordering) =>
      result = lexCmp self.val other.val ⦄ := by
  sorry

end keystore2.database.Uuid.Insts.CoreCmpOrd

namespace keystore2.database.Uuid.Insts.CoreCmpPartialOrdUuid
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for `keystore2::database::{impl core::cmp::PartialOrd<keystore2::database::Uuid> for keystore2::database::Uuid}::partial_cmp`**

conditional: `partial_cmp` returns `Some` of the lexicographic order of the 16 bytes.
Hypothesis: `ArrayU8Cmp16Spec`. -/
@[step]
theorem partial_cmp_spec (self other : database.Uuid) (h : ArrayU8Cmp16Spec) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (lexCmp self.val other.val) ⦄ := by
  sorry

end keystore2.database.Uuid.Insts.CoreCmpPartialOrdUuid

namespace keystore2.database.Uuid.Insts.CoreOpsDerefDerefArrayU816
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{impl core::ops::deref::Deref<[u8; 16usize]> for keystore2::database::Uuid}::deref`**

exact: `deref` never fails and returns the 16 bytes. -/
@[step]
theorem deref_spec (self : database.Uuid) :
    deref self ⦃ (result : Std.Array Std.U8 16#usize) =>
      result = self ⦄ := by
  sorry

end keystore2.database.Uuid.Insts.CoreOpsDerefDerefArrayU816

namespace keystore2.database.Uuid.Insts.CoreConvertFromSecurityLevel
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for `keystore2::database::{impl core::convert::From<android_hardware_security_keymint::aidl::android::hardware::security::keymint::SecurityLevel::SecurityLevel> for keystore2::database::Uuid}::from`**

exact: `Uuid::from(SecurityLevel)` never fails. It returns 16 bytes that hold the level, taken
as a 128-bit number modulo 2^128 (a negative level is sign-extended), most significant byte
first. For a level from 0 to 255 these are 15 zero bytes and then the level. -/
@[step]
theorem from_spec (sec_level : SecurityLevel.SecurityLevel) :
    «from» sec_level ⦃ (result : database.Uuid) =>
      result.val.length = 16 ∧
      (beNat result.val : Int) = sec_level.val % 2 ^ 128 ⦄ := by
  sorry

end keystore2.database.Uuid.Insts.CoreConvertFromSecurityLevel
