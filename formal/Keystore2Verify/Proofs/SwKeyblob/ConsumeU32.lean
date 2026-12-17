/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Lemmas.SwKeyblobReaders
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::sw_keyblob::consume_u32`

Specifications for parsing a little-endian `u32` from a keyblob.

Source: "keystore2/src/sw_keyblob.rs"
-/

namespace Keystore2Verify.SwKeyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- conditional: on a slice of fewer than 4 bytes, `consume_u32` returns an error whose root cause
is `INVALID_KEY_BLOB`, and the slice is returned unchanged. Hypotheses: `BlobErrFmtSpecs` and the
assumption `SizeOfSpec Std.U32 4` for `size_of`. -/
theorem consume_u32_err (root : anyhow.Error → ErrRoot) (hspecs : BlobErrFmtSpecs root)
    (hsize : SizeOfSpec Std.U32 4) (data : Slice Std.U8) (h : data.val.length < 4) :
    ∃ e, sw_keyblob.consume_u32 data = ok (.Err e, data) ∧ IsBlobErr root e := by
  exact consume_u32_err_aux root hspecs hsize data h

/-- conditional: on a slice of at least 4 bytes, `consume_u32` returns the number that the first
4 bytes spell in host byte order (little-endian: `u32At`), and the slice moves forward by 4
bytes. Hypotheses: the assumptions `SizeOfSpec Std.U32 4` and `CoreNumU32FromNeBytesSpec`. -/
theorem consume_u32_ok (hsize : SizeOfSpec Std.U32 4) (hfrom : CoreNumU32FromNeBytesSpec)
    (data : Slice Std.U8) (h : 4 ≤ data.val.length) :
    ∃ x data', sw_keyblob.consume_u32 data = ok (.Ok x, data') ∧
      x.val = u32At data.val 0 ∧ data'.val = data.val.drop 4 := by
  exact consume_u32_ok_aux hsize hfrom data h
end Keystore2Verify.SwKeyblob

namespace keystore2.sw_keyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.SwKeyblob Keystore2Verify.StepAdapters
open Keystore2Verify.SpecStyle
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for `keystore2::sw_keyblob::consume_u32`**

Under `BlobErrFmtSpecs`, `SizeOfSpec Std.U32 4`, and `CoreNumU32FromNeBytesSpec`, `consume_u32`
returns an `INVALID_KEY_BLOB` error leaving `data` unchanged when fewer than 4 bytes remain, and
otherwise returns the little-endian `u32` from the first 4 bytes and advances `data` by 4 bytes.
Intent: sw_keyblob.rs:320-328. -/
@[step]
theorem consume_u32_spec (data : Slice Std.U8)
    (root : anyhow.Error → ErrRoot)
    (h_specs : BlobErrFmtSpecs root)
    (h_size : SizeOfSpec Std.U32 4)
    (h_from : CoreNumU32FromNeBytesSpec) :
    consume_u32 data ⦃ (result : core.result.Result Std.U32 anyhow.Error × Slice Std.U8) =>
      (data.val.length < 4 →
        ∃ e, result.1 = .Err e ∧ result.2 = data ∧ IsBlobErr root e) ∧
      (4 ≤ data.val.length →
        ∃ x, result.1 = .Ok x ∧ x.val = u32At data.val 0 ∧
          result.2.val = data.val.drop 4) ⦄ := by
  unfold consume_u32
  unfold consume_u32.LEN
  step as ⟨i1, hi1⟩
  split
  · have hlt : data.val.length < 4 := by scalar_tac
    obtain ⟨h_new, h_ctx, h_fmt⟩ := h_specs
    obtain ⟨e_new, he_new, hr0⟩ := h_new (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
    step with of_eq_ok he_new as ⟨e, he_eq⟩
    step*
    obtain ⟨e_ctx, he_ctx, hr1⟩ := h_ctx e s1
    step with of_eq_ok he_ctx as ⟨e1, he1_eq⟩
    refine ⟨fun _ => ⟨e1, rfl, ?_⟩, fun h => by omega⟩
    unfold IsBlobErr
    rw [he1_eq, hr1, he_eq, hr0]
  · have hge : 4 ≤ data.val.length := by scalar_tac
    step as ⟨s, hs_post, _⟩
    have hlen4 : s.val.length = 4 := by
      simp only [hs_post, hi1, List.slice, Nat.sub_zero, List.drop_zero, List.length_take]
      omega
    have htry : core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s =
        ok (.Ok (Array.from s.val (by simpa only [UScalar.ofNatCore_val_eq] using hlen4))) := by
      unfold core.array.TryFromArrayCopySlice.try_from
      simp only [Slice.length, hlen4, UScalar.ofNatCore_val_eq, ↓reduceDIte]
    step with of_eq_ok htry as ⟨r, hr_eq⟩
    step as ⟨chunk, hchunk_eq⟩
    step as ⟨data1, hdata1_eq, _⟩
    step as ⟨i2, hi2_bv⟩
    refine ⟨fun h => by omega, fun _ => ⟨i2, rfl, ?_, ?_⟩⟩
    · have hchunk : chunk.val = data.val.take 4 := by
        rw [hr_eq] at hchunk_eq
        injection hchunk_eq with hc
        rw [← hc]
        simp only [Array.from_val, hs_post, hi1, List.slice, Nat.sub_zero, List.drop_zero]
      have hlt : leNat (data.val.take 4) < 2 ^ 32 := by
        have hpow : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
        have := Nat.ofDigits_lt_base_pow_length (b := 256)
          (l := (data.val.take 4).map (·.val)) (by omega)
          (by simp only [List.mem_map]; rintro _ ⟨a, -, rfl⟩; exact a.hmax)
        rw [List.length_map, List.length_take, Nat.min_eq_left hge, hpow] at this
        exact this
      have h1 := congrArg BitVec.toNat hi2_bv
      simp only [UScalar.bv_toNat, BitVec.toNat_ofNat, hchunk, Nat.mod_eq_of_lt hlt] at h1
      simpa only [u32At, List.drop_zero] using h1
    · rw [hdata1_eq, hi1]

end keystore2.sw_keyblob
