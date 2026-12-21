/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Lemmas.SwKeyblobReaders
import Keystore2Verify.Proofs.SwKeyblob.ConsumeU32
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::sw_keyblob::consume_vec`

Specifications for parsing a length-prefixed `Vec<u8>` from a keyblob.

Source: "keystore2/src/sw_keyblob.rs"
-/

namespace Keystore2Verify.SwKeyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- conditional: on a slice of fewer than 4 bytes (no length prefix), `consume_vec` returns an
error whose root cause is `INVALID_KEY_BLOB`, and the slice is returned unchanged. Hypotheses:
`BlobErrFmtSpecs` and the assumption `SizeOfSpec Std.U32 4`. -/
theorem consume_vec_err_prefix (root : anyhow.Error → ErrRoot) (hspecs : BlobErrFmtSpecs root)
    (hsize : SizeOfSpec Std.U32 4) (data : Slice Std.U8) (h : data.val.length < 4) :
    ∃ e, sw_keyblob.consume_vec data = ok (.Err e, data) ∧ IsBlobErr root e := by
  obtain ⟨e, he, hr⟩ := consume_u32_err_aux root hspecs hsize data h
  refine ⟨e, ?_, hr⟩
  unfold sw_keyblob.consume_vec
  simp [he, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- conditional: if the length prefix is larger than the bytes after it, `consume_vec` returns an
error whose root cause is `INVALID_KEY_BLOB`, and the slice has moved forward by the 4 bytes of
the prefix. Hypotheses: the slice has at least 4 bytes, the prefix (`u32At data 0`) is larger than
the rest, `BlobErrFmtSpecs`, and the assumptions `SizeOfSpec Std.U32 4` and
`CoreNumU32FromNeBytesSpec`. -/
theorem consume_vec_err_len (root : anyhow.Error → ErrRoot) (hspecs : BlobErrFmtSpecs root)
    (hsize : SizeOfSpec Std.U32 4) (hfrom : CoreNumU32FromNeBytesSpec) (data : Slice Std.U8)
    (h : 4 ≤ data.val.length) (hlen : data.val.length - 4 < u32At data.val 0) :
    ∃ e data', sw_keyblob.consume_vec data = ok (.Err e, data') ∧ IsBlobErr root e ∧
      data'.val = data.val.drop 4 := by
  obtain ⟨hnew, hctx, hfmt⟩ := hspecs
  obtain ⟨x, data1, hx, hxv, hd1⟩ := consume_u32_ok_aux hsize hfrom data h
  obtain ⟨e0, he0, hr0⟩ := hnew (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
  obtain ⟨s, hs⟩ := hfmt noArgs
  obtain ⟨e1, he1, hr1⟩ := hctx e0 s
  refine ⟨e1, data1, ?_, by unfold IsBlobErr; rw [hr1, hr0], hd1⟩
  have hlt : data1.val.length < x.val := by
    rw [hxv, hd1]; simp; omega
  unfold sw_keyblob.consume_vec
  simp [hx, core.result.Result.Insts.CoreOpsTry.branch, lift, hlt, he0, hs,
    core.hint.must_use, he1]

/-- conditional: if the length prefix `n` fits in the bytes after it, `consume_vec` returns `Ok`
of the `n` bytes after the prefix, and the slice moves forward by `4 + n` bytes. Length 0 gives
an empty vector. Hypotheses: the slice has at least 4 bytes, the prefix `n = u32At data 0` is at
most the rest, and the assumptions `SizeOfSpec Std.U32 4` and `CoreNumU32FromNeBytesSpec`. -/
theorem consume_vec_ok (hsize : SizeOfSpec Std.U32 4) (hfrom : CoreNumU32FromNeBytesSpec)
    (data : Slice Std.U8) (h : 4 ≤ data.val.length)
    (hlen : u32At data.val 0 ≤ data.val.length - 4) :
    ∃ v data', sw_keyblob.consume_vec data = ok (.Ok v, data') ∧
      v.val = (data.val.drop 4).take (u32At data.val 0) ∧
      data'.val = data.val.drop (4 + u32At data.val 0) := by
  obtain ⟨x, data1, hx, hxv, hd1⟩ := consume_u32_ok_aux hsize hfrom data h
  have hle : ¬ data1.val.length < x.val := by rw [hxv, hd1]; simp; omega
  have hle2 : x.val ≤ data1.val.length := by omega
  have hc : (UScalar.cast .Usize x).val = x.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by
      have := System.Platform.numBits_eq
      simp only [UScalarTy.numBits]; omega)
  obtain ⟨v, hv, hvv⟩ := to_vec_u8
    (Slice.from (List.take x.val data1.val) (by have := data1.property; simp))
  unfold sw_keyblob.consume_vec
  simp only [hx, core.result.Result.Insts.CoreOpsTry.branch, lift, gt_iff_lt, UScalar.lt_equiv,
    Usize.ofNatCore_val_eq, arg_new_display_eq, args_new_eq, bind_ok,
    Slice.index_SliceIndexRangeToUsizeSliceInst, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    Slice.length, List.slice_zero_j, Slice.index_SliceIndexRangeFromUsizeSliceInst,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, UScalarTy.U32_numBits_eq,
    UScalarTy.Usize_numBits_eq, System.Platform.le_numBits,
    UScalar.cast_val_mod_pow_greater_numBits_eq, uncurry_apply_pair, hle, ↓reduceIte, hle2, hv,
    ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq, and_assoc, exists_and_left, ↓existsAndEq,
    Slice.getElem!_val_drop, true_and, exists_eq_left']
  refine ⟨by simp [hvv, hxv, hd1], ?_⟩
  simp [hxv, hd1, List.drop_drop]
end Keystore2Verify.SwKeyblob

namespace keystore2.sw_keyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.SwKeyblob Keystore2Verify.StepAdapters
open Keystore2Verify.SpecStyle
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for `keystore2::sw_keyblob::consume_vec`**

Under `BlobErrFmtSpecs`, `SizeOfSpec Std.U32 4`, and `CoreNumU32FromNeBytesSpec`, `consume_vec`
reads a 4-byte little-endian length prefix `n = u32At data.val 0` via `consume_u32`:
- if `data.val.length < 4`, returns an `INVALID_KEY_BLOB` error leaving `data` unchanged;
- if `4 ≤ data.val.length` and `data.val.length - 4 < n`, returns an `INVALID_KEY_BLOB` error
  advancing `data` by 4 bytes;
- otherwise returns `Ok` of the `n` bytes after the prefix and advances `data` by `4 + n` bytes.
Intent: sw_keyblob.rs:354-362. -/
@[step]
theorem consume_vec_spec (data : Slice Std.U8)
    (root : anyhow.Error → ErrRoot)
    (h_specs : BlobErrFmtSpecs root)
    (h_size : SizeOfSpec Std.U32 4)
    (h_from : CoreNumU32FromNeBytesSpec) :
    consume_vec data
      ⦃ (result : core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error × Slice Std.U8) =>
        (data.val.length < 4 →
          ∃ e, result.1 = .Err e ∧ result.2 = data ∧ IsBlobErr root e) ∧
        (4 ≤ data.val.length → data.val.length - 4 < u32At data.val 0 →
          ∃ e, result.1 = .Err e ∧ result.2.val = data.val.drop 4 ∧ IsBlobErr root e) ∧
        (4 ≤ data.val.length → u32At data.val 0 ≤ data.val.length - 4 →
          ∃ v, result.1 = .Ok v ∧
            v.val = (data.val.drop 4).take (u32At data.val 0) ∧
            result.2.val = data.val.drop (4 + u32At data.val 0)) ⦄ := by
  unfold consume_vec
  step with consume_u32_spec data root h_specs h_size h_from as ⟨r, data1, hr_lt, hr_ge⟩
  cases hr : r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    refine ⟨fun hlt => ?_, fun hge _ => ?_, fun hge _ => ?_⟩
    · obtain ⟨e', he', hd', hblob⟩ := hr_lt hlt
      rw [hr] at he'
      injection he' with hee
      exact ⟨e, rfl, hd', hee ▸ hblob⟩
    · obtain ⟨x, hx, _, _⟩ := hr_ge hge
      rw [hr] at hx
      cases hx
    · obtain ⟨x, hx, _, _⟩ := hr_ge hge
      rw [hr] at hx
      cases hx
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
    step as ⟨len, hlen_eq⟩
    have hlen_val : len.val = val.val := by
      rw [hlen_eq]
      exact UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by
        have := System.Platform.numBits_eq
        simp only [UScalarTy.numBits]
        omega)
    have hd1_len : data1.val.length = data.val.length - 4 := by
      rw [hd1, List.length_drop]
    split
    · have hgt : data.val.length - 4 < u32At data.val 0 := by scalar_tac
      obtain ⟨h_new, h_ctx, h_fmt⟩ := h_specs
      obtain ⟨e_new, he_new, hr0⟩ := h_new (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
      step with of_eq_ok he_new as ⟨e, he_eq⟩
      step*
      obtain ⟨e_ctx, he_ctx, hr1⟩ := h_ctx e s1
      step with of_eq_ok he_ctx as ⟨e1, he1_eq⟩
      refine ⟨fun hlt => by omega, fun _ _ => ⟨e1, rfl, hd1, ?_⟩, fun _ hle => by omega⟩
      unfold IsBlobErr
      rw [he1_eq, hr1, he_eq, hr0]
    · have hle : len.val ≤ data1.val.length := by scalar_tac
      step as ⟨s, hs_post, _⟩
      obtain ⟨v, hv, hvv⟩ := to_vec_u8 s
      step with of_eq_ok hv as ⟨res, hres_eq⟩
      step as ⟨data2, hd2_post, _⟩
      refine ⟨fun hlt => by omega, fun _ hgt => by omega, fun _ _ => ⟨res, rfl, ?_, ?_⟩⟩
      · rw [hres_eq, hvv, hs_post, hd1, hlen_val, hxv]
        simp only [List.slice, Nat.sub_zero, List.drop_zero]
      · rw [hd2_post, hd1, hlen_val, hxv, List.drop_drop, Nat.add_comm]

end keystore2.sw_keyblob
