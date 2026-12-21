/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `Uuid`

`Uuid` is a 16-byte identifier of a KeyMint instance. The statements cover the derived
`clone`, `default`, `eq`, `cmp` and `partial_cmp`, the conversion `deref` to the byte array,
and `From<SecurityLevel>`.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.Uuid.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::clone::Clone for keystore2::database::Uuid}::clone`**

exact: `clone` never fails and returns its argument. -/
@[step]
theorem clone_spec (self : database.Uuid) :
    clone self ⦃ (result : database.Uuid) =>
      result = self ⦄ := by
  unfold clone
  step*

end keystore2.database.Uuid.Insts.CoreCloneClone

namespace keystore2.database.Uuid.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::default::Default for keystore2::database::Uuid}::default`**

exact: `default` never fails and returns the 16 zero bytes. -/
@[step]
theorem default_spec :
    default ⦃ (result : database.Uuid) =>
      result.val = List.replicate 16 (0#u8) ⦄ := by
  unfold default core.default.DefaultArray.default Array.repeat
  step*
  rfl

end keystore2.database.Uuid.Insts.CoreDefaultDefault

namespace keystore2.database.Uuid.Insts.CoreCmpPartialEqUuid
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialEq<keystore2::database::Uuid> for
keystore2::database::Uuid}::eq`**

exact: `eq` never fails. It returns `true` exactly when the 16 bytes are equal. -/
@[step]
theorem eq_spec (self other : database.Uuid) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄ := by
  have h := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
    self.to_slice other.to_slice (by intro x y; step*)
  unfold eq
  have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self other =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 self.to_slice other.to_slice := by
    simp only [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
      Array.to_slice, Slice.length, Slice.from_val, Array.length]
  rw [heq]
  step with h as ⟨b, hb⟩
  simp only [Slice.eq_iff, Array.eq_iff, Array.to_slice, Slice.from_val] at hb ⊢
  exact hb

end keystore2.database.Uuid.Insts.CoreCmpPartialEqUuid

namespace keystore2.database.Uuid.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::Ord for keystore2::database::Uuid}::cmp`**

conditional: `cmp` returns the lexicographic order of the 16 bytes. Because `[u8; 16]` `Ord::cmp`
is left opaque by extraction, the lexicographic ordering comes directly from its contract
(`ArrayU8Cmp16Spec`). Hypothesis: `ArrayU8Cmp16Spec` (contract for opaque `[u8; 16]` `Ord::cmp`). -/
@[step]
theorem cmp_spec (self other : database.Uuid) (h : ArrayU8Cmp16Spec) :
    cmp self other ⦃ (result : Ordering) =>
      result = lexCmp self.val other.val ⦄ := by
  have hcmp := Keystore2Verify.SpecStyle.spec_iff_ok.mpr (h self other)
  unfold cmp
  step*

end keystore2.database.Uuid.Insts.CoreCmpOrd

namespace keystore2.database.Uuid.Insts.CoreCmpPartialOrdUuid
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

/-- **Spec theorem for
`keystore2::database::{impl core::cmp::PartialOrd<keystore2::database::Uuid> for
keystore2::database::Uuid}::partial_cmp`**

conditional: `partial_cmp` returns `Some` of the lexicographic order of the 16 bytes.
Hypothesis: `ArrayU8Cmp16Spec`. -/
@[step]
theorem partial_cmp_spec (self other : database.Uuid) (h : ArrayU8Cmp16Spec) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (lexCmp self.val other.val) ⦄ := by
  unfold partial_cmp
  step*

end keystore2.database.Uuid.Insts.CoreCmpPartialOrdUuid

namespace keystore2.database.Uuid.Insts.CoreOpsDerefDerefArrayU816
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::ops::deref::Deref<[u8; 16usize]> for
keystore2::database::Uuid}::deref`**

exact: `deref` never fails and returns the 16 bytes. -/
@[step]
theorem deref_spec (self : database.Uuid) :
    deref self ⦃ (result : Std.Array Std.U8 16#usize) =>
      result = self ⦄ := by
  unfold deref
  step*

end keystore2.database.Uuid.Insts.CoreOpsDerefDerefArrayU816

namespace keystore2.database.Uuid.Insts.CoreConvertFromSecurityLevel
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

private lemma ofDigits_toLEBytes : ∀ (k : Nat) (b : BitVec (8 * k)),
    Nat.ofDigits 256 (b.toLEBytes.map BitVec.toNat) = b.toNat
  | 0, b => by
    have hb : b.toNat = 0 := by have := b.isLt; omega
    simp [BitVec.toLEBytes, hb]
  | k + 1, b => by
    have hpos : 8 * (k + 1) > 0 := by omega
    have hsub : 8 * (k + 1) - 8 = 8 * k := by omega
    unfold BitVec.toLEBytes
    simp only [hpos, ↓reduceIte, List.map_cons, Nat.ofDigits]
    have hcast :
        Nat.ofDigits 256
            (((b >>> 8).setWidth (8 * (k + 1) - 8)).toLEBytes.map BitVec.toNat) =
          ((b >>> 8).setWidth (8 * k)).toNat := by
      generalize 8 * (k + 1) - 8 = m at hsub ⊢
      subst hsub
      exact ofDigits_toLEBytes k ((b >>> 8).setWidth (8 * k))
    rw [hcast]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hlt : b.toNat < 2 ^ (8 * (k + 1)) := b.isLt
    have hdiv : b.toNat / 2 ^ 8 < 2 ^ (8 * k) := by
      have : 2 ^ (8 * (k + 1)) = 2 ^ 8 * 2 ^ (8 * k) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      omega
    rw [Nat.mod_eq_of_lt hdiv]
    simp only [Nat.cast_id]
    omega

/-- **Spec theorem for
`keystore2::database::{impl core::convert::From<android_hardware_security_keymint::aidl::android::
hardware::security::keymint::SecurityLevel::SecurityLevel> for
keystore2::database::Uuid}::from`**

exact: `Uuid::from(SecurityLevel)` never fails. It returns 16 bytes that hold the level, taken
as a 128-bit number modulo 2^128 (a negative level is sign-extended), most significant byte
first. For a level from 0 to 255 these are 15 zero bytes and then the level. -/
@[step]
theorem from_spec (sec_level : SecurityLevel.SecurityLevel) :
    «from» sec_level ⦃ (result : database.Uuid) =>
      result.val.length = 16 ∧
      (beNat result.val : Int) = sec_level.val % 2 ^ 128 ⦄ := by
  unfold «from»
  step*
  refine ⟨by rw [a_post, List.length_map, BitVec.toBEBytes_length], ?_⟩
  rw [a_post, i_post]
  simp only [beNat, Keystore2Verify.Externals.leNat, BitVec.toBEBytes,
    List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def, UScalar.val]
  have hdig := ofDigits_toLEBytes 16 (U128.bv (IScalar.hcast .U128 sec_level))
  erw [hdig]
  simp only [U128.bv, IScalar.hcast, IScalar.val, BitVec.signExtend,
    UScalarTy.U128_numBits_eq, BitVec.ofInt, BitVec.toNat]
  change ((sec_level.bv.toInt % (2 ^ 128 : Int)).toNat : Int) = _
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

end keystore2.database.Uuid.Insts.CoreConvertFromSecurityLevel
