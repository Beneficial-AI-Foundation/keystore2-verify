/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Lemmas.SwKeyblobReaders
import Keystore2Verify.Proofs.SwKeyblob.ConsumeU32
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::sw_keyblob::consume_blob`

Specifications for parsing a length-prefixed byte slice from a keyblob.

Source: "keystore2/src/sw_keyblob.rs"
-/

namespace Keystore2Verify.SwKeyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- conditional: if the slice has fewer than 4 bytes, `consume_blob` returns an error whose root
cause is `INVALID_KEY_BLOB`, and the slice and the offset are returned unchanged. Hypotheses:
`BlobErrFmtSpecs` and the assumption `SizeOfSpec Std.U32 4`. -/
theorem consume_blob_err_len (root : anyhow.Error → ErrRoot) (hspecs : BlobErrFmtSpecs root)
    (hsize : SizeOfSpec Std.U32 4) (data : Slice Std.U8) (next : Std.Usize)
    (blob : Slice Std.U8) (h : data.val.length < 4) :
    ∃ e, sw_keyblob.consume_blob data next blob = ok (.Err e, data, next) ∧
      IsBlobErr root e := by
  obtain ⟨e, he, hr⟩ := consume_u32_err_aux root hspecs hsize data h
  refine ⟨e, ?_, hr⟩
  unfold sw_keyblob.consume_blob
  simp [he, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- conditional: if the slice has at least 4 but fewer than 8 bytes (a length and no offset),
`consume_blob` returns an error whose root cause is `INVALID_KEY_BLOB`, the slice has moved
forward by 4 bytes, and the offset is unchanged. Hypotheses: `BlobErrFmtSpecs` and the assumptions
`SizeOfSpec Std.U32 4` and `CoreNumU32FromNeBytesSpec`. -/
theorem consume_blob_err_offset (root : anyhow.Error → ErrRoot) (hspecs : BlobErrFmtSpecs root)
    (hsize : SizeOfSpec Std.U32 4) (hfrom : CoreNumU32FromNeBytesSpec) (data : Slice Std.U8)
    (next : Std.Usize) (blob : Slice Std.U8) (h4 : 4 ≤ data.val.length)
    (h8 : data.val.length < 8) :
    ∃ e data', sw_keyblob.consume_blob data next blob = ok (.Err e, data', next) ∧
      IsBlobErr root e ∧ data'.val = data.val.drop 4 := by
  obtain ⟨x, data1, hx, hxv, hd1⟩ := consume_u32_ok_aux hsize hfrom data (by omega)
  obtain ⟨e, he, hr⟩ := consume_u32_err_aux root hspecs hsize data1 (by rw [hd1]; simp; omega)
  refine ⟨e, data1, ?_, hr, hd1⟩
  unfold sw_keyblob.consume_blob
  simp [hx, he, core.result.Result.Insts.CoreOpsTry.branch, lift,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- conditional: if the offset read from the slice (`u32At data 4`) is not the expected offset
`next`, `consume_blob` returns an error whose root cause is `INVALID_KEY_BLOB`, the slice has
moved forward by 8 bytes, and the offset is unchanged. Hypotheses: the slice has at least 8 bytes,
the offsets differ, `BlobErrFmtSpecs`, and the assumptions `SizeOfSpec Std.U32 4` and
`CoreNumU32FromNeBytesSpec`. -/
theorem consume_blob_err_mismatch (root : anyhow.Error → ErrRoot) (hspecs : BlobErrFmtSpecs root)
    (hsize : SizeOfSpec Std.U32 4) (hfrom : CoreNumU32FromNeBytesSpec) (data : Slice Std.U8)
    (next : Std.Usize) (blob : Slice Std.U8) (h : 8 ≤ data.val.length)
    (hoff : u32At data.val 4 ≠ next.val) :
    ∃ e data', sw_keyblob.consume_blob data next blob = ok (.Err e, data', next) ∧
      IsBlobErr root e ∧ data'.val = data.val.drop 8 := by
  obtain ⟨hnew, hctx, hfmt⟩ := hspecs
  obtain ⟨x, data1, hx, hxv, hd1⟩ := consume_u32_ok_aux hsize hfrom data (by omega)
  obtain ⟨y, data2, hy, hyv, hd2⟩ := consume_u32_ok_aux hsize hfrom data1
    (by rw [hd1]; simp; omega)
  have hyv' : y.val = u32At data.val 4 := by rw [hyv, hd1, u32At_drop_four]
  have hd2' : data2.val = data.val.drop 8 := by rw [hd2, hd1]; simp [List.drop_drop]
  obtain ⟨e0, he0, hr0⟩ := hnew (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
  obtain ⟨s, hs⟩ := hfmt noArgs
  obtain ⟨e1, he1, hr1⟩ := hctx e0 s
  refine ⟨e1, data2, ?_, by unfold IsBlobErr; rw [hr1, hr0], hd2'⟩
  have hne : y.val ≠ next.val := by rw [hyv']; exact hoff
  unfold sw_keyblob.consume_blob
  simp [hx, hy, core.result.Result.Insts.CoreOpsTry.branch, lift, he0, hs,
    core.hint.must_use, he1, hne]

/-- conditional: if the offset is the expected one and the range `offset .. offset + length` goes
past the end of the blob data, `consume_blob` returns an error whose root cause is
`INVALID_KEY_BLOB`, the slice has moved forward by 8 bytes, and the offset is unchanged.
Hypotheses: the slice has at least 8 bytes, the offset read is `next`, the sum of offset and
length (`u32At data 0`) fits in a `usize` and is larger than the blob data, `BlobErrFmtSpecs`, and
the assumptions `SizeOfSpec Std.U32 4` and `CoreNumU32FromNeBytesSpec`. -/
theorem consume_blob_err_past_end (root : anyhow.Error → ErrRoot) (hspecs : BlobErrFmtSpecs root)
    (hsize : SizeOfSpec Std.U32 4) (hfrom : CoreNumU32FromNeBytesSpec) (data : Slice Std.U8)
    (next : Std.Usize) (blob : Slice Std.U8) (h : 8 ≤ data.val.length)
    (hoff : u32At data.val 4 = next.val)
    (hfit : next.val + u32At data.val 0 ≤ Std.Usize.max)
    (hend : blob.val.length < next.val + u32At data.val 0) :
    ∃ e data', sw_keyblob.consume_blob data next blob = ok (.Err e, data', next) ∧
      IsBlobErr root e ∧ data'.val = data.val.drop 8 := by
  obtain ⟨x, data1, hx, hxv, hd1⟩ := consume_u32_ok_aux hsize hfrom data (by omega)
  obtain ⟨y, data2, hy, hyv, hd2⟩ := consume_u32_ok_aux hsize hfrom data1
    (by rw [hd1]; simp; omega)
  have hyv' : y.val = u32At data.val 4 := by rw [hyv, hd1, u32At_drop_four]
  have hd2' : data2.val = data.val.drop 8 := by rw [hd2, hd1]; simp [List.drop_drop]
  have hyn : UScalar.cast .Usize y = next :=
    UScalar.eq_of_val_eq (by simp [hyv', hoff])
  have hyeq : y.val = next.val := by rw [hyv', hoff]
  obtain ⟨hnew, hctx, hfmt⟩ := hspecs
  obtain ⟨z, hz, hzv⟩ := usize_add_ok next (UScalar.cast .Usize x) (by simp [hxv]; omega)
  obtain ⟨e0, he0, hr0⟩ := hnew (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
  obtain ⟨s, hs⟩ := hfmt noArgs
  obtain ⟨e1, he1, hr1⟩ := hctx e0 s
  refine ⟨e1, data2, ?_, by unfold IsBlobErr; rw [hr1, hr0], hd2'⟩
  have hgt : blob.val.length < z.val := by rw [hzv]; simp [hxv]; omega
  unfold sw_keyblob.consume_blob
  simp [hx, hy, core.result.Result.Insts.CoreOpsTry.branch, lift, hyeq, hyn, hz, hgt, he0, hs,
    core.hint.must_use, he1]

/-- conditional: if the offset is the expected one and the range fits in the blob data,
`consume_blob` returns `Ok` of the `n` bytes of the blob data from the offset (`n = u32At data
0`), the slice moves forward by 8 bytes, and the offset grows by `n`. Length 0 gives an empty
vector. Hypotheses: the slice has at least 8 bytes, the offset read is `next`, the range ends
inside the blob data, and the assumptions `SizeOfSpec Std.U32 4` and `CoreNumU32FromNeBytesSpec`. -/
theorem consume_blob_ok (hsize : SizeOfSpec Std.U32 4) (hfrom : CoreNumU32FromNeBytesSpec)
    (data : Slice Std.U8) (next : Std.Usize) (blob : Slice Std.U8) (h : 8 ≤ data.val.length)
    (hoff : u32At data.val 4 = next.val)
    (hend : next.val + u32At data.val 0 ≤ blob.val.length) :
    ∃ v data' next', sw_keyblob.consume_blob data next blob = ok (.Ok v, data', next') ∧
      v.val = (blob.val.drop next.val).take (u32At data.val 0) ∧
      data'.val = data.val.drop 8 ∧ next'.val = next.val + u32At data.val 0 := by
  obtain ⟨x, data1, hx, hxv, hd1⟩ := consume_u32_ok_aux hsize hfrom data (by omega)
  obtain ⟨y, data2, hy, hyv, hd2⟩ := consume_u32_ok_aux hsize hfrom data1
    (by rw [hd1]; simp; omega)
  have hyv' : y.val = u32At data.val 4 := by rw [hyv, hd1, u32At_drop_four]
  have hd2' : data2.val = data.val.drop 8 := by rw [hd2, hd1]; simp [List.drop_drop]
  have hyn : UScalar.cast .Usize y = next :=
    UScalar.eq_of_val_eq (by simp [hyv', hoff])
  have hyeq : y.val = next.val := by rw [hyv', hoff]
  obtain ⟨z, hz, hzv⟩ := usize_add_ok next (UScalar.cast .Usize x)
    (by simp [hxv]; have := Slice.length_ineq blob; omega)
  have hle : ¬ blob.val.length < z.val := by rw [hzv]; simp [hxv]; omega
  have hle1 : next.val ≤ z.val := by rw [hzv]; simp
  have hle2 : z.val ≤ blob.val.length := by omega
  obtain ⟨v, hv, hvv⟩ := to_vec_u8 (Slice.from (List.slice next.val z.val blob.val)
    (by have := Slice.length_ineq blob; simp [List.slice]; omega))
  unfold sw_keyblob.consume_blob
  simp only [hx, core.result.Result.Insts.CoreOpsTry.branch, lift, bne_iff_ne, ne_eq,
    UScalar.neq_to_neq_val, arg_new_display_eq, args_new_eq, bind_ok, gt_iff_lt, UScalar.lt_equiv,
    Usize.ofNatCore_val_eq, Slice.index_SliceIndexRangeUsizeSliceInst,
    core.slice.index.SliceIndexRangeUsizeSlice.index, UScalar.le_equiv, Slice.length, ite_not,
    UScalarTy.U32_numBits_eq, UScalarTy.Usize_numBits_eq, System.Platform.le_numBits,
    UScalar.cast_val_mod_pow_greater_numBits_eq, uncurry_apply_pair, hy, hyeq, ↓reduceIte, hyn, hz,
    hle, hle1, hle2, and_self, hv, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq, and_assoc,
    exists_and_left, ↓existsAndEq, true_and, exists_eq_left']
  refine ⟨?_, ?_⟩
  · simp [hvv, List.slice, hzv, hxv]
  · simp [hzv, hxv, hd2']
end Keystore2Verify.SwKeyblob

namespace keystore2.sw_keyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.SwKeyblob Keystore2Verify.StepAdapters
open Keystore2Verify.SpecStyle
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for `keystore2::sw_keyblob::consume_blob`**

Under `BlobErrFmtSpecs`, `SizeOfSpec Std.U32 4`, `CoreNumU32FromNeBytesSpec`, and non-overflow of
`next_blob_offset + data_len`, `consume_blob` reads a 4-byte length `n = u32At data.val 0` and
4-byte offset `off = u32At data.val 4` via `consume_u32`:
- if `data.val.length < 4`, returns an `INVALID_KEY_BLOB` error leaving `data` and
  `next_blob_offset` unchanged;
- if `4 ≤ data.val.length < 8`, returns an `INVALID_KEY_BLOB` error advancing `data` by 4 bytes
  and leaving `next_blob_offset` unchanged;
- if `8 ≤ data.val.length` and `off ≠ next_blob_offset.val` or
  `blob_data.val.length < next_blob_offset.val + n`, returns an `INVALID_KEY_BLOB` error advancing
  `data` by 8 bytes and leaving `next_blob_offset` unchanged;
- otherwise returns `Ok` of `blob_data[next_blob_offset .. next_blob_offset + n]`, advances `data`
  by 8 bytes, and increments `next_blob_offset` by `n`.
Intent: sw_keyblob.rs:369-393. -/
@[step]
theorem consume_blob_spec (data : Slice Std.U8) (next_blob_offset : Std.Usize)
    (blob_data : Slice Std.U8)
    (root : anyhow.Error → ErrRoot)
    (h_specs : BlobErrFmtSpecs root)
    (h_size : SizeOfSpec Std.U32 4)
    (h_from : CoreNumU32FromNeBytesSpec)
    (h_fit : 8 ≤ data.val.length → u32At data.val 4 = next_blob_offset.val →
      next_blob_offset.val + u32At data.val 0 ≤ Std.Usize.max) :
    consume_blob data next_blob_offset blob_data
      ⦃ (result : core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error ×
          Slice Std.U8 × Std.Usize) =>
        (data.val.length < 4 →
          ∃ e, result.1 = .Err e ∧ result.2.1 = data ∧ result.2.2 = next_blob_offset ∧
            IsBlobErr root e) ∧
        (4 ≤ data.val.length → data.val.length < 8 →
          ∃ e, result.1 = .Err e ∧ result.2.1.val = data.val.drop 4 ∧
            result.2.2 = next_blob_offset ∧ IsBlobErr root e) ∧
        (8 ≤ data.val.length → u32At data.val 4 ≠ next_blob_offset.val →
          ∃ e, result.1 = .Err e ∧ result.2.1.val = data.val.drop 8 ∧
            result.2.2 = next_blob_offset ∧ IsBlobErr root e) ∧
        (8 ≤ data.val.length → u32At data.val 4 = next_blob_offset.val →
          blob_data.val.length < next_blob_offset.val + u32At data.val 0 →
          ∃ e, result.1 = .Err e ∧ result.2.1.val = data.val.drop 8 ∧
            result.2.2 = next_blob_offset ∧ IsBlobErr root e) ∧
        (8 ≤ data.val.length → u32At data.val 4 = next_blob_offset.val →
          next_blob_offset.val + u32At data.val 0 ≤ blob_data.val.length →
          ∃ v, result.1 = .Ok v ∧
            v.val = (blob_data.val.drop next_blob_offset.val).take (u32At data.val 0) ∧
            result.2.1.val = data.val.drop 8 ∧
            result.2.2.val = next_blob_offset.val + u32At data.val 0) ⦄ := by
  unfold consume_blob
  step with consume_u32_spec data root h_specs h_size h_from as ⟨r, data1, hr_lt, hr_ge⟩
  cases hr : r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    have hlt4 : data.val.length < 4 := by
      by_contra hge
      obtain ⟨x, hx, _, _⟩ := hr_ge (by omega)
      rw [hr] at hx
      cases hx
    obtain ⟨e', he', hd', hblob⟩ := hr_lt hlt4
    rw [hr] at he'
    injection he' with hee
    exact ⟨fun _ => ⟨e, rfl, hd', trivial, hee ▸ hblob⟩, fun h4 _ => by omega,
      fun h8 _ => by omega, fun h8 _ _ => by omega, fun h8 _ _ => by omega⟩
  | Ok val =>
    have hge4 : 4 ≤ data.val.length := by
      by_contra hlt
      obtain ⟨e', he', _, _⟩ := hr_lt (by omega)
      rw [hr] at he'
      cases he'
    obtain ⟨x, hx, hxv, hd1⟩ := hr_ge hge4
    rw [hr] at hx
    injection hx with hvalx
    subst hvalx
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step as ⟨data_len, hdl_eq⟩
    have hdl_val : data_len.val = val.val := by
      rw [hdl_eq]
      exact UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by
        have := System.Platform.numBits_eq
        simp only [UScalarTy.numBits]
        omega)
    step with consume_u32_spec data1 root h_specs h_size h_from as ⟨r1, data2, hr1_lt, hr1_ge⟩
    cases hr1 : r1 with
    | Err e =>
      simp only [Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
      have hlt4' : data1.val.length < 4 := by
        by_contra hge
        obtain ⟨y, hy, _, _⟩ := hr1_ge (by omega)
        rw [hr1] at hy
        cases hy
      have hlt8 : data.val.length < 8 := by rw [hd1, List.length_drop] at hlt4'; omega
      obtain ⟨e', he', hd2', hblob⟩ := hr1_lt hlt4'
      rw [hr1] at he'
      injection he' with hee
      exact ⟨fun h4 => by omega, fun _ _ => ⟨e, rfl, by rw [hd2', hd1], trivial, hee ▸ hblob⟩,
        fun h8 _ => by omega, fun h8 _ _ => by omega, fun h8 _ _ => by omega⟩
    | Ok val1 =>
      have hge4' : 4 ≤ data1.val.length := by
        by_contra hlt
        obtain ⟨e', he', _, _⟩ := hr1_lt (by omega)
        rw [hr1] at he'
        cases he'
      have hge8 : 8 ≤ data.val.length := by rw [hd1, List.length_drop] at hge4'; omega
      obtain ⟨y, hy, hyv, hd2⟩ := hr1_ge hge4'
      rw [hr1] at hy
      injection hy with hvaly
      subst hvaly
      have hyv' : val1.val = u32At data.val 4 := by rw [hyv, hd1, u32At_drop_four]
      have hd2' : data2.val = data.val.drop 8 := by rw [hd2, hd1, List.drop_drop]
      simp only [Std.bind_ok]
      step as ⟨data_offset, hdo_eq⟩
      have hdo_val : data_offset.val = val1.val := by
        rw [hdo_eq]
        exact UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by
          have := System.Platform.numBits_eq
          simp only [UScalarTy.numBits]
          omega)
      split
      · have hne : u32At data.val 4 ≠ next_blob_offset.val := by
          rw [← hyv', ← hdo_val]
          scalar_tac
        obtain ⟨h_new, h_ctx, h_fmt⟩ := h_specs
        obtain ⟨e_new, he_new, hr0⟩ := h_new (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
        step with of_eq_ok he_new as ⟨e, he_eq⟩
        step*
        obtain ⟨e_ctx, he_ctx, hr1c⟩ := h_ctx e s1
        step with of_eq_ok he_ctx as ⟨e1, he1_eq⟩
        refine ⟨fun h4 => by omega, fun _ h8 => by omega, fun _ _ => ⟨e1, rfl, hd2', ?_⟩,
          fun _ heq _ => absurd heq hne, fun _ heq _ => absurd heq hne⟩
        unfold IsBlobErr
        rw [he1_eq, hr1c, he_eq, hr0]
      · have heq : u32At data.val 4 = next_blob_offset.val := by
          rw [← hyv', ← hdo_val]
          scalar_tac
        have hdo_eq_next : data_offset = next_blob_offset :=
          UScalar.eq_of_val_eq (by rw [hdo_val, hyv', heq])
        have hsum_fit : data_offset.val + data_len.val ≤ Std.Usize.max := by
          rw [hdo_val, hyv', heq, hdl_val, hxv]
          exact h_fit hge8 heq
        step as ⟨i, hi_val⟩
        split
        · have hgt : blob_data.val.length < next_blob_offset.val + u32At data.val 0 := by
            rw [← heq, ← hyv', ← hdo_val, ← hxv, ← hdl_val]
            scalar_tac
          obtain ⟨h_new, h_ctx, h_fmt⟩ := h_specs
          obtain ⟨e_new, he_new, hr0⟩ :=
            h_new (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
          step with of_eq_ok he_new as ⟨e, he_eq⟩
          step*
          obtain ⟨e_ctx, he_ctx, hr1c⟩ := h_ctx e s1
          step with of_eq_ok he_ctx as ⟨e1, he1_eq⟩
          refine ⟨fun h4 => by omega, fun _ h8 => by omega, fun _ hne => absurd heq hne,
            fun _ _ _ => ⟨e1, rfl, hd2', ?_⟩, fun _ _ hle => by omega⟩
          unfold IsBlobErr
          rw [he1_eq, hr1c, he_eq, hr0]
        · have hle : next_blob_offset.val + u32At data.val 0 ≤ blob_data.val.length := by
            rw [← heq, ← hyv', ← hdo_val, ← hxv, ← hdl_val]
            scalar_tac
          step as ⟨slice, hslice_post, _⟩
          step as ⟨next1, hnext1_val⟩
          obtain ⟨v, hv, hvv⟩ := to_vec_u8 slice
          step with of_eq_ok hv as ⟨res, hres_eq⟩
          refine ⟨fun h4 => by omega, fun _ h8 => by omega, fun _ hne => absurd heq hne,
            fun _ _ hgt => by omega, fun _ _ _ => ⟨res, rfl, ?_, hd2', ?_⟩⟩
          · rw [hres_eq, hvv, hslice_post, List.slice, hdo_val, hyv', heq, hi_val, hdo_val, hyv',
              heq, hdl_val, hxv]
            simp only [Nat.add_sub_cancel_left]
          · rw [hnext1_val, hdl_val, hxv]

end keystore2.sw_keyblob
