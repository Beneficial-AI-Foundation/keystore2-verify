/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Lemmas.SwKeyblobReaders
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::sw_keyblob::consume_i64`

Specifications for parsing a little-endian `i64` from a keyblob.

Source: "keystore2/src/sw_keyblob.rs"
-/

namespace Keystore2Verify.SwKeyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- conditional: on a slice of fewer than 8 bytes, `consume_i64` returns an error whose root cause
is `INVALID_KEY_BLOB`, and the slice is returned unchanged. Hypotheses: `BlobErrFmtSpecs` and the
assumption `SizeOfSpec Std.I64 8`. -/
theorem consume_i64_err (root : anyhow.Error → ErrRoot) (hspecs : BlobErrFmtSpecs root)
    (hsize : SizeOfSpec Std.I64 8) (data : Slice Std.U8) (h : data.val.length < 8) :
    ∃ e, sw_keyblob.consume_i64 data = ok (.Err e, data) ∧ IsBlobErr root e := by
  obtain ⟨hnew, hctx, hfmt⟩ := hspecs
  obtain ⟨n, hn, hn4⟩ := hsize
  obtain ⟨e0, he0, hr0⟩ := hnew (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
  obtain ⟨s, hs⟩ := hfmt noArgs
  obtain ⟨e1, he1, hr1⟩ := hctx e0 s
  refine ⟨e1, ?_, by unfold IsBlobErr; rw [hr1, hr0]⟩
  unfold sw_keyblob.consume_i64
  rw [show sw_keyblob.consume_i64.LEN = ok n from by
    unfold sw_keyblob.consume_i64.LEN; exact hn]
  have hlt : data.val.length < n.val := by omega
  simp [hlt, he0, hs, core.hint.must_use, he1]

/-- conditional: on a slice of at least 8 bytes, `consume_i64` returns the `i64` whose bit
pattern is the little-endian number of the first 8 bytes, and the slice moves forward by 8
bytes. Hypotheses: the assumptions `SizeOfSpec Std.I64 8` and `CoreNumI64FromNeBytesSpec`. -/
theorem consume_i64_ok (hsize : SizeOfSpec Std.I64 8) (hfrom : CoreNumI64FromNeBytesSpec)
    (data : Slice Std.U8) (h : 8 ≤ data.val.length) :
    ∃ x data', sw_keyblob.consume_i64 data = ok (.Ok x, data') ∧
      x.bv = BitVec.ofNat 64 (leNat (data.val.take 8)) ∧ data'.val = data.val.drop 8 := by
  obtain ⟨n, hn, hn4⟩ := hsize
  unfold sw_keyblob.consume_i64
  rw [show sw_keyblob.consume_i64.LEN = ok n from by
    unfold sw_keyblob.consume_i64.LEN; exact hn]
  have hlt : ¬ data.val.length < 8 := by omega
  simp only [UScalar.lt_equiv, Usize.ofNatCore_val_eq, arg_new_display_eq, args_new_eq, bind_ok,
    Slice.index_SliceIndexRangeToUsizeSliceInst, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    Slice.length, List.slice_zero_j, core.array.TryFromArrayCopySlice.try_from,
    UScalar.ofNatCore_val_eq, Slice.index_SliceIndexRangeFromUsizeSliceInst,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, hn4, hlt, ↓reduceIte, h, Slice.from_val,
    List.length_take, inf_of_le_left, ↓reduceDIte]
  have hl : (data.val.take 8).length = 8 := by simp; omega
  simp only [core.result.Result.unwrap, bind_ok]
  obtain ⟨x, hx, hbv⟩ := hfrom (Array.from (List.take 8 data.val) (by simpa using hl))
  refine ⟨x, data.drop n, by simp [hx], ?_, by simp [hn4]⟩
  have h1 := congrArg BitVec.toNat hbv
  have h2 := h1.trans (BitVec.toNat_ofNat _ _)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  simpa [u32At] using h2
end Keystore2Verify.SwKeyblob

namespace keystore2.sw_keyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.SwKeyblob Keystore2Verify.StepAdapters
open Keystore2Verify.SpecStyle
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for `keystore2::sw_keyblob::consume_i64`**

Under `BlobErrFmtSpecs`, `SizeOfSpec Std.I64 8`, and `CoreNumI64FromNeBytesSpec`, `consume_i64`
returns an `INVALID_KEY_BLOB` error leaving `data` unchanged when fewer than 8 bytes remain, and
otherwise returns the `i64` whose 64-bit pattern is the little-endian integer of the first 8 bytes
and advances `data` by 8 bytes.
Intent: sw_keyblob.rs:342-350. -/
@[step]
theorem consume_i64_spec (data : Slice Std.U8)
    (root : anyhow.Error → ErrRoot)
    (h_specs : BlobErrFmtSpecs root)
    (h_size : SizeOfSpec Std.I64 8)
    (h_from : CoreNumI64FromNeBytesSpec) :
    consume_i64 data ⦃ (result : core.result.Result Std.I64 anyhow.Error × Slice Std.U8) =>
      (data.val.length < 8 →
        ∃ e, result.1 = .Err e ∧ result.2 = data ∧ IsBlobErr root e) ∧
      (8 ≤ data.val.length →
        ∃ x, result.1 = .Ok x ∧ x.bv = BitVec.ofNat 64 (leNat (data.val.take 8)) ∧
          result.2.val = data.val.drop 8) ⦄ := by
  unfold consume_i64
  unfold consume_i64.LEN
  step as ⟨i1, hi1⟩
  split
  · have hlt : data.val.length < 8 := by scalar_tac
    obtain ⟨h_new, h_ctx, h_fmt⟩ := h_specs
    obtain ⟨e_new, he_new, hr0⟩ := h_new (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
    step with of_eq_ok he_new as ⟨e, he_eq⟩
    step*
    obtain ⟨e_ctx, he_ctx, hr1⟩ := h_ctx e s1
    step with of_eq_ok he_ctx as ⟨e1, he1_eq⟩
    refine ⟨fun _ => ⟨e1, rfl, ?_⟩, fun h => by omega⟩
    unfold IsBlobErr
    rw [he1_eq, hr1, he_eq, hr0]
  · have hge : 8 ≤ data.val.length := by scalar_tac
    step as ⟨s, hs_post, _⟩
    have hlen8 : s.val.length = 8 := by
      simp only [hs_post, hi1, List.slice, Nat.sub_zero, List.drop_zero, List.length_take]
      omega
    have htry : core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 s =
        ok (.Ok (Array.from s.val (by simpa only [UScalar.ofNatCore_val_eq] using hlen8))) := by
      unfold core.array.TryFromArrayCopySlice.try_from
      simp only [Slice.length, hlen8, UScalar.ofNatCore_val_eq, ↓reduceDIte]
    step with of_eq_ok htry as ⟨r, hr_eq⟩
    step as ⟨chunk, hchunk_eq⟩
    step as ⟨data1, hdata1_eq, _⟩
    step as ⟨i2, hi2_bv⟩
    refine ⟨fun h => by omega, fun _ => ⟨i2, rfl, ?_, ?_⟩⟩
    · have hchunk : chunk.val = data.val.take 8 := by
        rw [hr_eq] at hchunk_eq
        injection hchunk_eq with hc
        rw [← hc]
        simp only [Array.from_val, hs_post, hi1, List.slice, Nat.sub_zero, List.drop_zero]
      rw [hi2_bv, hchunk]
    · rw [hdata1_eq, hi1]

end keystore2.sw_keyblob
