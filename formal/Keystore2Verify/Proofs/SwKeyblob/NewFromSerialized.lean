/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Lemmas.SwKeyblobParseNew
import Keystore2Verify.Proofs.SwKeyblob.ComputeHmac
import Keystore2Verify.Proofs.SwKeyblob.ConsumeU8
import Keystore2Verify.Proofs.SwKeyblob.ConsumeVec
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `KeyBlob::new_from_serialized`

Specifications for deserializing and authenticating a software keyblob.

Source: "keystore2/src/sw_keyblob.rs"
-/

namespace Keystore2Verify.SwKeyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- conditional: a blob of fewer than 21 bytes (empty included) gives an error whose root cause is
`INVALID_KEY_BLOB`. The length is checked first, so this holds for every `hidden`. Hypotheses:
`BlobErrFmtSpecs` and the assumption `SizeOfSpec Std.U32 4`. -/
theorem new_from_serialized_err_short (root : anyhow.Error → ErrRoot)
    (hspecs : BlobErrFmtSpecs root) (hsize : SizeOfSpec Std.U32 4) (data : Slice Std.U8)
    (hidden : Slice KeyParam) (h : data.val.length < minBlobLen) :
    ∃ e, sw_keyblob.KeyBlob.new_from_serialized data hidden = ok (.Err e) ∧
      IsBlobErr root e := by
  obtain ⟨hnew, hctx, hfmt⟩ := hspecs
  obtain ⟨n, hn, hn4⟩ := hsize
  obtain ⟨e0, he0, hr0⟩ := hnew (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
  obtain ⟨s, hs⟩ := hfmt noArgs
  obtain ⟨e1, he1, hr1⟩ := hctx e0 s
  refine ⟨e1, ?_, by unfold IsBlobErr; rw [hr1, hr0]⟩
  have hn' : n = 4#usize := by apply UScalar.eq_of_val_eq; simpa using hn4
  obtain ⟨h12, h13, h21⟩ := nfs_consts
  have hlt : data.val.length < 21 := by unfold minBlobLen at h; omega
  unfold sw_keyblob.KeyBlob.new_from_serialized
  simp [hn, hn', mac_len_eq, h12, h13, h21, hlt, he0, hs, core.hint.must_use, he1]

/-- conditional: if the blob has at least 21 bytes and `compute_hmac` on all bytes but the last 8
returns `Err e`, then `new_from_serialized` returns the same error `e`: the error value is
passed through unchanged. Hypotheses: the outcome of `compute_hmac` (`s` is the bytes of the
blob but the last 8), and the assumption `SizeOfSpec Std.U32 4`. -/
theorem new_from_serialized_err_hmac
    (hsize : SizeOfSpec Std.U32 4) (data : Slice Std.U8) (hidden : Slice KeyParam)
    (h : minBlobLen ≤ data.val.length) (s : Slice Std.U8)
    (hs : s.val = data.val.take (data.val.length - 8)) (e : anyhow.Error)
    (hmac : sw_keyblob.KeyBlob.compute_hmac s hidden = ok (.Err e)) :
    sw_keyblob.KeyBlob.new_from_serialized data hidden = ok (.Err e) := by
  obtain ⟨n, hn, hn4⟩ := hsize
  have hn' : n = 4#usize := by apply UScalar.eq_of_val_eq; simpa using hn4
  obtain ⟨h12, h13, h21⟩ := nfs_consts
  have h8 : 8 ≤ data.val.length := by unfold minBlobLen at h; omega
  obtain ⟨z, hz, hzv⟩ := len_sub8 data h8
  have hzle : z.val ≤ data.val.length := by omega
  have key : ∀ pf, Slice.from (List.take z.val data.val) pf = s :=
    fun pf => Slice.ext _ _ (by simp [hs, hzv])
  have hlt : ¬ (data.val.length < 21) := by unfold minBlobLen at h; omega
  unfold sw_keyblob.KeyBlob.new_from_serialized
  simp [hn, hn', mac_len_eq, hlt, h12, h13, h21, hz, hzle, key, hmac,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]

/-- conditional: if the blob has at least 21 bytes and `compute_hmac` on all bytes but the last 8
fails, then `new_from_serialized` returns the same `fail x`. Hypotheses: the outcome of
`compute_hmac`, and the assumption `SizeOfSpec Std.U32 4`. -/
theorem new_from_serialized_fail_hmac (hsize : SizeOfSpec Std.U32 4) (data : Slice Std.U8)
    (hidden : Slice KeyParam) (h : minBlobLen ≤ data.val.length) (s : Slice Std.U8)
    (hs : s.val = data.val.take (data.val.length - 8)) (x : Error)
    (hmac : sw_keyblob.KeyBlob.compute_hmac s hidden = fail x) :
    sw_keyblob.KeyBlob.new_from_serialized data hidden = fail x := by
  obtain ⟨n, hn, hn4⟩ := hsize
  have hn' : n = 4#usize := by apply UScalar.eq_of_val_eq; simpa using hn4
  obtain ⟨h12, h13, h21⟩ := nfs_consts
  have h8 : 8 ≤ data.val.length := by unfold minBlobLen at h; omega
  obtain ⟨z, hz, hzv⟩ := len_sub8 data h8
  have hzle : z.val ≤ data.val.length := by omega
  have key : ∀ pf, Slice.from (List.take z.val data.val) pf = s :=
    fun pf => Slice.ext _ _ (by simp [hs, hzv])
  have hlt : ¬ (data.val.length < 21) := by unfold minBlobLen at h; omega
  unfold sw_keyblob.KeyBlob.new_from_serialized
  simp [hn, hn', mac_len_eq, hlt, h12, h13, h21, hz, hzle, key, hmac,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]

/-- conditional: if the last 8 bytes differ from the MAC that `compute_hmac` returns for the rest,
`new_from_serialized` returns an error whose root cause is `INVALID_KEY_BLOB`. This check comes
before the version check and before any parsing. Hypotheses: the blob has at least 21 bytes, the
outcome of `compute_hmac`, the last 8 bytes differ from it, `BlobErrSpecs`, and the assumptions
`SizeOfSpec Std.U32 4` and `Shared0SliceNeSpec`. -/
theorem new_from_serialized_err_mac (root : anyhow.Error → ErrRoot) (hspecs : BlobErrSpecs root)
    (hsize : SizeOfSpec Std.U32 4) (hne : Shared0SliceNeSpec) (data : Slice Std.U8)
    (hidden : Slice KeyParam) (h : minBlobLen ≤ data.val.length) (s : Slice Std.U8)
    (hs : s.val = data.val.take (data.val.length - 8)) (m : alloc.vec.Vec Std.U8)
    (hmac : sw_keyblob.KeyBlob.compute_hmac s hidden = ok (.Ok m))
    (hbad : data.val.drop (data.val.length - 8) ≠ m.val) :
    ∃ e, sw_keyblob.KeyBlob.new_from_serialized data hidden = ok (.Err e) ∧
      IsBlobErr root e := by
  obtain ⟨⟨hnew, hctx, hfmt⟩, hstr⟩ := hspecs
  obtain ⟨z, b, hn, hz, hzv, key, hb, hbiff⟩ := nfs_mac_facts hsize hne data h s hs m
  have hbt : b = true := hbiff.2 hbad
  obtain ⟨e0, he0, hr0⟩ := hnew (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
  obtain ⟨a, ha⟩ := hstr (toStr "keystore2/src/sw_keyblob.rs:243: invalid key blob")
  obtain ⟨s2, hs2⟩ := hfmt a
  obtain ⟨e1, he1, hr1⟩ := hctx e0 s2
  refine ⟨e1, ?_, by unfold IsBlobErr; rw [hr1, hr0]⟩
  obtain ⟨h12, h13, h21⟩ := nfs_consts
  have hlt : ¬ (data.val.length < 21) := by unfold minBlobLen at h; omega
  have hzle : z.val ≤ data.val.length := by omega
  unfold sw_keyblob.KeyBlob.new_from_serialized
  simp [hn, mac_len_eq, h12, h13, h21, hlt, hz, hzle, key, hmac, hb, hbt, he0, ha, hs2,
    core.hint.must_use, he1, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]

/-- conditional: if the MAC is good and the first byte is not 0, `new_from_serialized` returns an
error whose root cause is `INVALID_KEY_BLOB`. Hypotheses: `MacOk`, the first byte `v` is not 0,
`BlobErrFmtSpecs`, and the assumptions `SizeOfSpec Std.U32 4`, `Shared0SliceNeSpec` and
`CoreSliceFirstSpec`. -/
theorem new_from_serialized_err_version (root : anyhow.Error → ErrRoot)
    (hspecs : BlobErrFmtSpecs root) (hsize : SizeOfSpec Std.U32 4) (hne : Shared0SliceNeSpec)
    (hfirst : CoreSliceFirstSpec) (data : Slice Std.U8) (hidden : Slice KeyParam)
    (hmac : MacOk data hidden) (v : Std.U8) (hv : data.val.head? = some v) (hv0 : v.val ≠ 0) :
    ∃ e, sw_keyblob.KeyBlob.new_from_serialized data hidden = ok (.Err e) ∧
      IsBlobErr root e := by
  obtain ⟨hlen, s, m, hs, hmc, hdrop⟩ := hmac
  obtain ⟨z, b, hn, hz, hzv, key, hb, hbiff⟩ := nfs_mac_facts hsize hne data hlen s hs m
  have hbf : b = false := by
    cases b
    · rfl
    · exact absurd hdrop (hbiff.1 rfl)
  subst hbf
  obtain ⟨h12, h13, h21⟩ := nfs_consts
  have hlt : ¬ (data.val.length < 21) := by unfold minBlobLen at hlen; omega
  have hzle : z.val ≤ data.val.length := by omega
  obtain ⟨rest, hr⟩ : ∃ rest, data.val = v :: rest := by
    cases hd : data.val <;> simp_all
  obtain ⟨data1, hc8, -⟩ := consume_u8_ok hfirst data v rest hr
  obtain ⟨hnew, hctx, hfmt⟩ := hspecs
  obtain ⟨e0, he0, hr0⟩ := hnew (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
  obtain ⟨s2, hs2⟩ := hfmt noArgs
  obtain ⟨e1, he1, hr1⟩ := hctx e0 s2
  refine ⟨e1, ?_, by unfold IsBlobErr; rw [hr1, hr0]⟩
  unfold sw_keyblob.KeyBlob.new_from_serialized
  simp [hn, mac_len_eq, h12, h13, h21, hz, hzle, key, hmc, hb, hc8, key_blob_version_eq,
    hv0, he0, hs2, core.hint.must_use, he1, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]

/-- conditional: if the MAC is good, the version is 0 and the key material length `u32At data 1`
is larger than the bytes after it, `new_from_serialized` returns an error whose root cause is
`INVALID_KEY_BLOB`. The 8 MAC bytes count as bytes after it. Hypotheses: `MacOk`, the version is
0, the length is too large, `BlobErrFmtSpecs`, and the assumptions `SizeOfSpec Std.U32 4`,
`Shared0SliceNeSpec`, `CoreSliceFirstSpec` and `CoreNumU32FromNeBytesSpec`. -/
theorem new_from_serialized_err_key_len (root : anyhow.Error → ErrRoot)
    (hspecs : BlobErrFmtSpecs root) (hsize : SizeOfSpec Std.U32 4) (hne : Shared0SliceNeSpec)
    (hfirst : CoreSliceFirstSpec) (hfrom : CoreNumU32FromNeBytesSpec) (data : Slice Std.U8)
    (hidden : Slice KeyParam) (hmac : MacOk data hidden) (hv : data.val.head? = some 0#u8)
    (hlen : data.val.length - 5 < u32At data.val 1) :
    ∃ e, sw_keyblob.KeyBlob.new_from_serialized data hidden = ok (.Err e) ∧
      IsBlobErr root e := by
  obtain ⟨hlen, s, m, hs, hmc, hdrop⟩ := hmac
  obtain ⟨z, b, hn, hz, hzv, key, hb, hbiff⟩ := nfs_mac_facts hsize hne data hlen s hs m
  have hbf : b = false := by
    cases b
    · rfl
    · exact absurd hdrop (hbiff.1 rfl)
  subst hbf
  obtain ⟨h12, h13, h21⟩ := nfs_consts
  have hlt : ¬ (data.val.length < 21) := by unfold minBlobLen at hlen; omega
  have hzle : z.val ≤ data.val.length := by omega
  obtain ⟨rest, hr⟩ : ∃ rest, data.val = 0#u8 :: rest := by
    cases hd : data.val <;> simp_all
  obtain ⟨data1, hc8, hd1⟩ := consume_u8_ok hfirst data 0#u8 rest hr
  have hd1' : data1.val = data.val.drop 1 := by rw [hd1, hr]; rfl
  have hu : u32At data1.val 0 = u32At data.val 1 := by simp [hd1', u32At]
  obtain ⟨e, data2, hcv, hbe, -⟩ := consume_vec_err_len root hspecs hsize hfrom data1
    (by rw [hd1']; simp; omega) (by rw [hu, hd1']; simp; omega)
  refine ⟨e, ?_, hbe⟩
  unfold sw_keyblob.KeyBlob.new_from_serialized
  simp [hn, mac_len_eq, h12, h13, h21, hlt, hz, hzle, key, hmc, hb, hc8, key_blob_version_eq,
    hcv, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]

/-- conditional: if all checks before the parameter lists pass and the first `deserialize_params`
returns `Err e`, then `new_from_serialized` returns the same error `e`: the error value is
passed through unchanged. Hypotheses: `PastKey`, `d2` is the blob after the key material
(`5 + u32At data 1` bytes dropped), the outcome of `deserialize_params d2`, and the assumptions
`SizeOfSpec Std.U32 4`, `Shared0SliceNeSpec`, `CoreSliceFirstSpec` and
`CoreNumU32FromNeBytesSpec`. -/
theorem new_from_serialized_err_hw
    (hsize : SizeOfSpec Std.U32 4) (hne : Shared0SliceNeSpec) (hfirst : CoreSliceFirstSpec)
    (hfrom : CoreNumU32FromNeBytesSpec) (data : Slice Std.U8) (hidden : Slice KeyParam)
    (hpast : PastKey data hidden) (d2 : Slice Std.U8)
    (hd2 : d2.val = data.val.drop (5 + u32At data.val 1)) (e : anyhow.Error)
    (d3 : Slice Std.U8) (hdes : sw_keyblob.deserialize_params d2 = ok (.Err e, d3)) :
    sw_keyblob.KeyBlob.new_from_serialized data hidden = ok (.Err e) := by
  obtain ⟨z, s, m, data1, data2, vec, hn, hz, hzle, key, hmc, hb, hc8, hd1, hcv, hvv, hd2'⟩ :=
    nfs_key_facts hsize hne hfirst hfrom data hidden hpast
  have hdd : data2 = d2 := Slice.ext _ _ (by rw [hd2', hd2])
  subst hdd
  obtain ⟨h12, h13, h21⟩ := nfs_consts
  have hlt : ¬ (data.val.length < 21) := by
    have := hpast.1.1; unfold minBlobLen at this; omega
  unfold sw_keyblob.KeyBlob.new_from_serialized
  simp [hn, mac_len_eq, h12, h13, h21, hlt, hz, hzle, key, hmc, hb, hc8, key_blob_version_eq,
    hcv, hdes, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]

/-- conditional: if all checks before the parameter lists pass, the first `deserialize_params`
returns `Ok` and the second returns `Err e`, then `new_from_serialized` returns the same error
`e`: the error value is passed through unchanged. Hypotheses: as for
`new_from_serialized_err_hw`, with `d3` the slice that the first call leaves, and the outcomes
of both calls. -/
theorem new_from_serialized_err_sw
    (hsize : SizeOfSpec Std.U32 4) (hne : Shared0SliceNeSpec) (hfirst : CoreSliceFirstSpec)
    (hfrom : CoreNumU32FromNeBytesSpec) (data : Slice Std.U8) (hidden : Slice KeyParam)
    (hpast : PastKey data hidden) (d2 : Slice Std.U8)
    (hd2 : d2.val = data.val.drop (5 + u32At data.val 1))
    (hw : alloc.vec.Vec KeyParam) (d3 : Slice Std.U8)
    (hdes1 : sw_keyblob.deserialize_params d2 = ok (.Ok hw, d3)) (e : anyhow.Error)
    (d4 : Slice Std.U8) (hdes2 : sw_keyblob.deserialize_params d3 = ok (.Err e, d4)) :
    sw_keyblob.KeyBlob.new_from_serialized data hidden = ok (.Err e) := by
  obtain ⟨z, s, m, data1, data2, vec, hn, hz, hzle, key, hmc, hb, hc8, hd1, hcv, hvv, hd2'⟩ :=
    nfs_key_facts hsize hne hfirst hfrom data hidden hpast
  have hdd : data2 = d2 := Slice.ext _ _ (by rw [hd2', hd2])
  subst hdd
  obtain ⟨h12, h13, h21⟩ := nfs_consts
  have hlt : ¬ (data.val.length < 21) := by
    have := hpast.1.1; unfold minBlobLen at this; omega
  unfold sw_keyblob.KeyBlob.new_from_serialized
  simp [hn, mac_len_eq, h12, h13, h21, hlt, hz, hzle, key, hmc, hb, hc8, key_blob_version_eq,
    hcv, hdes1, hdes2, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]

/-- conditional: if both parameter lists parse and the remaining slice is shorter than the MAC,
`new_from_serialized` ends in an outer failure. A reading of the Rust source shows that the slice
panic (`data[8..]`) is reachable. The Lean statement assumes the parser outcomes and the length
of the remainder. Hypotheses: all checks before the lists pass (`PastKey`), both calls of
`deserialize_params` return `Ok`, the slice `d4` that is left is shorter than 8 bytes, and the
assumptions `SizeOfSpec Std.U32 4`, `Shared0SliceNeSpec`, `CoreSliceFirstSpec` and
`CoreNumU32FromNeBytesSpec`. -/
theorem new_from_serialized_fail_rest (hsize : SizeOfSpec Std.U32 4) (hne : Shared0SliceNeSpec)
    (hfirst : CoreSliceFirstSpec) (hfrom : CoreNumU32FromNeBytesSpec) (data : Slice Std.U8)
    (hidden : Slice KeyParam) (hpast : PastKey data hidden) (d2 : Slice Std.U8)
    (hd2 : d2.val = data.val.drop (5 + u32At data.val 1))
    (hw : alloc.vec.Vec KeyParam) (d3 : Slice Std.U8)
    (hdes1 : sw_keyblob.deserialize_params d2 = ok (.Ok hw, d3))
    (sw : alloc.vec.Vec KeyParam) (d4 : Slice Std.U8)
    (hdes2 : sw_keyblob.deserialize_params d3 = ok (.Ok sw, d4))
    (hrest : d4.val.length < 8) :
    ∃ x, sw_keyblob.KeyBlob.new_from_serialized data hidden = fail x := by
  obtain ⟨z, s, m, data1, data2, vec, hn, hz, hzle, key, hmc, hb, hc8, hd1, hcv, hvv, hd2'⟩ :=
    nfs_key_facts hsize hne hfirst hfrom data hidden hpast
  have hdd : data2 = d2 := Slice.ext _ _ (by rw [hd2', hd2])
  subst hdd
  obtain ⟨h12, h13, h21⟩ := nfs_consts
  have hlt : ¬ (data.val.length < 21) := by
    have := hpast.1.1; unfold minBlobLen at this; omega
  have hr8 : ¬ 8 ≤ d4.val.length := by omega
  refine ⟨Error.undef, ?_⟩
  unfold sw_keyblob.KeyBlob.new_from_serialized
  simp [hn, mac_len_eq, h12, h13, h21, hlt, hz, hzle, key, hmc, hb, hc8, key_blob_version_eq,
    hcv, hdes1, hdes2, hr8, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]

/-- conditional: both parameter lists parse and more than 8 bytes are left, so
`new_from_serialized` returns an error whose root cause is `INVALID_KEY_BLOB`. Hypotheses: as for
`new_from_serialized_fail_rest`, but `d4` is longer than 8 bytes, and `BlobErrFmtSpecs`. -/
theorem new_from_serialized_err_extra (root : anyhow.Error → ErrRoot)
    (hspecs : BlobErrFmtSpecs root) (hsize : SizeOfSpec Std.U32 4) (hne : Shared0SliceNeSpec)
    (hfirst : CoreSliceFirstSpec) (hfrom : CoreNumU32FromNeBytesSpec) (data : Slice Std.U8)
    (hidden : Slice KeyParam) (hpast : PastKey data hidden) (d2 : Slice Std.U8)
    (hd2 : d2.val = data.val.drop (5 + u32At data.val 1))
    (hw : alloc.vec.Vec KeyParam) (d3 : Slice Std.U8)
    (hdes1 : sw_keyblob.deserialize_params d2 = ok (.Ok hw, d3))
    (sw : alloc.vec.Vec KeyParam) (d4 : Slice Std.U8)
    (hdes2 : sw_keyblob.deserialize_params d3 = ok (.Ok sw, d4))
    (hrest : 8 < d4.val.length) :
    ∃ e, sw_keyblob.KeyBlob.new_from_serialized data hidden = ok (.Err e) ∧
      IsBlobErr root e := by
  obtain ⟨z, s, m, data1, data2, vec, hn, hz, hzle, key, hmc, hb, hc8, hd1, hcv, hvv, hd2'⟩ :=
    nfs_key_facts hsize hne hfirst hfrom data hidden hpast
  have hdd : data2 = d2 := Slice.ext _ _ (by rw [hd2', hd2])
  subst hdd
  obtain ⟨h12, h13, h21⟩ := nfs_consts
  have hlt : ¬ (data.val.length < 21) := by
    have := hpast.1.1; unfold minBlobLen at this; omega
  obtain ⟨hnew, hctx, hfmt⟩ := hspecs
  obtain ⟨e0, he0, hr0⟩ := hnew (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
  obtain ⟨s2, hs2⟩ := hfmt noArgs
  obtain ⟨e1, he1, hr1⟩ := hctx e0 s2
  refine ⟨e1, ?_, by unfold IsBlobErr; rw [hr1, hr0]⟩
  have hr8 : 8 ≤ d4.val.length := by omega
  have hgt : ¬ (d4.val.length ≤ 8) := by omega
  unfold sw_keyblob.KeyBlob.new_from_serialized
  simp [hn, mac_len_eq, h12, h13, h21, hz, hzle, key, hmc, hb, hc8, key_blob_version_eq,
    hcv, hdes1, hdes2, hr8, hgt, he0, hs2, core.hint.must_use, he1,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]

/-- conditional: both parameter lists parse and exactly 8 bytes are left, so
`new_from_serialized` returns `Ok` of a blob. Its key material is the `u32At data 1` bytes after
the length prefix, and its two parameter lists are the results of the two calls of
`deserialize_params`. Hypotheses: as for `new_from_serialized_fail_rest`, but `d4` has exactly 8
bytes. -/
theorem new_from_serialized_ok (hsize : SizeOfSpec Std.U32 4) (hne : Shared0SliceNeSpec)
    (hfirst : CoreSliceFirstSpec) (hfrom : CoreNumU32FromNeBytesSpec) (data : Slice Std.U8)
    (hidden : Slice KeyParam) (hpast : PastKey data hidden) (d2 : Slice Std.U8)
    (hd2 : d2.val = data.val.drop (5 + u32At data.val 1))
    (hw : alloc.vec.Vec KeyParam) (d3 : Slice Std.U8)
    (hdes1 : sw_keyblob.deserialize_params d2 = ok (.Ok hw, d3))
    (sw : alloc.vec.Vec KeyParam) (d4 : Slice Std.U8)
    (hdes2 : sw_keyblob.deserialize_params d3 = ok (.Ok sw, d4))
    (hrest : d4.val.length = 8) :
    ∃ kb, sw_keyblob.KeyBlob.new_from_serialized data hidden = ok (.Ok kb) ∧
      kb.key_material.val = (data.val.drop 5).take (u32At data.val 1) ∧
      kb.hw_enforced = hw ∧ kb.sw_enforced = sw := by
  obtain ⟨z, s, m, data1, data2, vec, hn, hz, hzle, key, hmc, hb, hc8, hd1, hcv, hvv, hd2'⟩ :=
    nfs_key_facts hsize hne hfirst hfrom data hidden hpast
  have hdd : data2 = d2 := Slice.ext _ _ (by rw [hd2', hd2])
  subst hdd
  obtain ⟨h12, h13, h21⟩ := nfs_consts
  have hlt : ¬ (data.val.length < 21) := by
    have := hpast.1.1; unfold minBlobLen at this; omega
  have hr8 : 8 ≤ d4.val.length := by omega
  have hle8 : d4.val.length ≤ 8 := by omega
  refine ⟨⟨vec, hw, sw⟩, ?_, hvv, rfl, rfl⟩
  unfold sw_keyblob.KeyBlob.new_from_serialized
  simp [hn, mac_len_eq, h12, h13, h21, hlt, hz, hzle, key, hmc, hb, hc8, key_blob_version_eq,
    hcv, hdes1, hdes2, hr8, hle8, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]

/-- conditional: if `new_from_serialized` returns `Ok kb`, then the MAC check passed: the blob has
at least 21 bytes, and its last 8 bytes equal the MAC that `compute_hmac` returns for all bytes
but the last 8 and the hidden input that the function was given (`MacOk`). The outcome of
`compute_hmac` is derived from the observed success, not assumed. This is a fact about the control
flow of the function; it says nothing about the strength of the MAC. Hypotheses: the assumptions
`SizeOfSpec Std.U32 4` and `Shared0SliceNeSpec`. -/
theorem new_from_serialized_ok_mac (hsize : SizeOfSpec Std.U32 4) (hne : Shared0SliceNeSpec)
    (data : Slice Std.U8) (hidden : Slice KeyParam) (kb : sw_keyblob.KeyBlob)
    (h : sw_keyblob.KeyBlob.new_from_serialized data hidden = ok (.Ok kb)) :
    MacOk data hidden := by
  obtain ⟨n, hn, hn4⟩ := hsize
  have hn' : n = 4#usize := by apply UScalar.eq_of_val_eq; simpa using hn4
  obtain ⟨h12, h13, h21⟩ := nfs_consts
  by_cases hlt : data.val.length < 21
  · exfalso
    unfold sw_keyblob.KeyBlob.new_from_serialized at h
    simp [hn, hn', mac_len_eq, h12, h13, h21, hlt, bind_eq_ok_iff] at h
  · have h21' : minBlobLen ≤ data.val.length := by unfold minBlobLen; omega
    obtain ⟨z, hz, hzv⟩ := len_sub8 data (by omega)
    have hzle : z.val ≤ data.val.length := by omega
    obtain ⟨s, hs⟩ : ∃ s : Slice Std.U8, s.val = data.val.take (data.val.length - 8) :=
      ⟨Slice.from (data.val.take (data.val.length - 8))
        (by have := Slice.length_ineq data; simp; omega), by simp⟩
    have key : ∀ pf, Slice.from (List.take z.val data.val) pf = s :=
      fun pf => Slice.ext _ _ (by simp [hs, hzv])
    unfold sw_keyblob.KeyBlob.new_from_serialized at h
    simp only [hn, hn', mac_len_eq, UScalar.lt_equiv, Usize.ofNatCore_val_eq, arg_new_display_eq,
      args_new_eq, bind_ok, hz, Slice.index_SliceIndexRangeFromUsizeSliceInst,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index, Slice.length,
      Slice.index_SliceIndexRangeToUsizeSliceInst,
      core.slice.index.SliceIndexRangeToUsizeSlice.index, List.slice_zero_j, bne_iff_ne, ne_eq,
      UScalar.neq_to_neq_val, UScalar.ofNatCore_val_eq, core.slice.Slice.is_empty,
      List.length_eq_zero_iff, decide_eq_true_eq, ite_not, hzle, ↓reduceIte, key, h12, h13, h21,
      hlt] at h
    rcases result_trichotomy (sw_keyblob.KeyBlob.compute_hmac s hidden) with
      ⟨r, hr⟩ | ⟨x, hr⟩ | hr
    · cases r with
      | Ok m =>
        rw [hr] at h
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        obtain ⟨b, hb, hbiff⟩ := hne (data.drop z) m
        rw [hb] at h
        by_cases hbt : b = true
        · exfalso
          simp [hbt, bind_eq_ok_iff] at h
        · refine ⟨h21', s, m, hs, hr, ?_⟩
          by_contra hcon
          exact hbt (hbiff.2 (by simpa [Slice.drop, hzv] using hcon))
      | Err e =>
        rw [hr] at h
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at h
    · rw [hr] at h
      simp at h
    · rw [hr] at h
      simp at h

/-- A successful parse passes all the checks before the parameter lists. -/
private theorem nfs_pastkey_of_ok (hsize : SizeOfSpec Std.U32 4) (hne : Shared0SliceNeSpec)
    (hfirst : CoreSliceFirstSpec) (hfrom : CoreNumU32FromNeBytesSpec) (data : Slice Std.U8)
    (hidden : Slice KeyParam) (kb : sw_keyblob.KeyBlob)
    (h : sw_keyblob.KeyBlob.new_from_serialized data hidden = ok (.Ok kb)) :
    PastKey data hidden := by
  have hmac := new_from_serialized_ok_mac hsize hne data hidden kb h
  obtain ⟨hlen, s, m, hs, hmc, hdrop⟩ := hmac
  obtain ⟨z, b, hn, hz, hzv, key, hb, hbiff⟩ := nfs_mac_facts hsize hne data hlen s hs m
  have hbf : b = false := by
    cases b
    · rfl
    · exact absurd hdrop (hbiff.1 rfl)
  subst hbf
  obtain ⟨h12, h13, h21⟩ := nfs_consts
  have hlt : ¬ (data.val.length < 21) := by unfold minBlobLen at hlen; omega
  have hzle : z.val ≤ data.val.length := by omega
  obtain ⟨v, rest, hr⟩ : ∃ v rest, data.val = v :: rest := by
    cases hd : data.val with
    | nil => rw [hd] at hlen; simp [minBlobLen] at hlen
    | cons v rest => exact ⟨v, rest, rfl⟩
  obtain ⟨data1, hc8, hd1⟩ := consume_u8_ok hfirst data v rest hr
  have hd1' : data1.val = data.val.drop 1 := by rw [hd1, hr]; rfl
  unfold sw_keyblob.KeyBlob.new_from_serialized at h
  simp only [hn, mac_len_eq, UScalar.lt_equiv, Usize.ofNatCore_val_eq, arg_new_display_eq,
    args_new_eq, bind_ok, hz, Slice.index_SliceIndexRangeFromUsizeSliceInst,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, Slice.length,
    Slice.index_SliceIndexRangeToUsizeSliceInst, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    List.slice_zero_j, core.result.Result.Insts.CoreOpsTry.branch, hc8, bne_iff_ne, ne_eq,
    UScalar.neq_to_neq_val, UScalar.ofNatCore_val_eq, core.slice.Slice.is_empty,
    List.length_eq_zero_iff, decide_eq_true_eq,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok, ite_not, uncurry_apply_pair, hzle, ↓reduceIte, key, hmc,
    hb, Bool.false_eq_true, h12, h13, h21, hlt] at h
  by_cases hv : v.val = 0
  · have hv0 : v = 0#u8 := UScalar.eq_of_val_eq (by simpa using hv)
    subst hv0
    simp only [UScalar.ofNatCore_val_eq, key_blob_version_eq, ↓reduceIte] at h
    rcases result_trichotomy (sw_keyblob.consume_vec data1) with
      ⟨⟨r2, d2⟩, hcv⟩ | ⟨x, hcv⟩ | hcv
    · cases r2 with
      | Ok vec =>
        refine ⟨⟨hlen, s, m, hs, hmc, hdrop⟩, by rw [hr]; rfl, ?_⟩
        by_contra hle
        have hu : u32At data1.val 0 = u32At data.val 1 := by simp [hd1', u32At]
        have hbig : data1.val.length - 4 < u32At data1.val 0 := by
          rw [hu, hd1']; simp; omega
        obtain ⟨e, he⟩ := consume_vec_big hsize hfrom data1 (by rw [hd1']; simp; omega) hbig
          _ _ hcv
        cases he
      | Err e =>
        rw [hcv] at h
        simp at h
    · rw [hcv] at h
      simp at h
    · rw [hcv] at h
      simp at h
  · exfalso
    simp [hv, key_blob_version_eq, bind_eq_ok_iff] at h

/-- Successful parsing recovers the key field and the two decoder results in order. The
opaque decoders determine both the parameter values and the slices they leave. -/
theorem new_from_serialized_ok_layout_of_result (hsize : SizeOfSpec Std.U32 4)
    (hne : Shared0SliceNeSpec) (hfirst : CoreSliceFirstSpec) (hfrom : CoreNumU32FromNeBytesSpec)
    (data : Slice Std.U8) (hidden : Slice KeyParam) (kb : sw_keyblob.KeyBlob)
    (h : sw_keyblob.KeyBlob.new_from_serialized data hidden = ok (.Ok kb)) :
    PastKey data hidden ∧ kb.key_material.val = (data.val.drop 5).take (u32At data.val 1) ∧
      ∃ d2 d3 d4, d2.val = data.val.drop (5 + u32At data.val 1) ∧
        sw_keyblob.deserialize_params d2 = ok (.Ok kb.hw_enforced, d3) ∧
        sw_keyblob.deserialize_params d3 = ok (.Ok kb.sw_enforced, d4) ∧ d4.val.length = 8 := by
  have hpast := nfs_pastkey_of_ok hsize hne hfirst hfrom data hidden kb h
  obtain ⟨z, s, m, data1, data2, vec, hn, hz, hzle, key, hmc, hb, hc8, hd1, hcv, hvv, hd2⟩ :=
    nfs_key_facts hsize hne hfirst hfrom data hidden hpast
  obtain ⟨h12, h13, h21⟩ := nfs_consts
  have hlt : ¬ (data.val.length < 21) := by
    have := hpast.1.1; unfold minBlobLen at this; omega
  unfold sw_keyblob.KeyBlob.new_from_serialized at h
  simp only [hn, mac_len_eq, UScalar.lt_equiv, Usize.ofNatCore_val_eq, arg_new_display_eq,
    args_new_eq, bind_ok, hz, Slice.index_SliceIndexRangeFromUsizeSliceInst,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, Slice.length,
    Slice.index_SliceIndexRangeToUsizeSliceInst, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    List.slice_zero_j, core.result.Result.Insts.CoreOpsTry.branch, hc8, key_blob_version_eq,
    bne_iff_ne, ne_eq, UScalar.neq_to_neq_val, UScalar.ofNatCore_val_eq, core.slice.Slice.is_empty,
    List.length_eq_zero_iff, decide_eq_true_eq,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok, ite_not, uncurry_apply_pair, hcv, ↓reduceIte, hzle, key,
    hmc, hb, Bool.false_eq_true, h12, h13, h21, hlt] at h
  refine ⟨hpast, ?_⟩
  rcases result_trichotomy (sw_keyblob.deserialize_params data2) with
    ⟨⟨r3, d3⟩, h3⟩ | ⟨x, h3⟩ | h3
  · cases r3 with
    | Ok hw =>
      rw [h3] at h
      simp only [bind_ok, uncurry_apply_pair] at h
      rcases result_trichotomy (sw_keyblob.deserialize_params d3) with
        ⟨⟨r4, d4⟩, h4⟩ | ⟨x, h4⟩ | h4
      · cases r4 with
        | Ok sw =>
          rw [h4] at h
          simp only [bind_ok, uncurry_apply_pair] at h
          by_cases h8 : 8 ≤ d4.val.length
          · by_cases hle : d4.val.length ≤ 8
            · simp only [h8, ↓reduceIte, bind_ok, Slice.getElem!_val_drop, UScalar.ofNatCore_val_eq,
                hle, List.drop_of_length_le, ok.injEq, core.result.Result.Ok.injEq] at h
              subst h
              exact ⟨hvv, data2, d3, d4, hd2, h3, h4, by omega⟩
            · exfalso
              simp [h8, hle, bind_eq_ok_iff] at h
          · simp [h8] at h
        | Err e =>
          rw [h4] at h
          simp at h
      · rw [h4] at h
        simp at h
      · rw [h4] at h
        simp at h
    | Err e =>
      rw [h3] at h
      simp only [bind_ok, uncurry_apply_pair, ok.injEq, reduceCtorEq] at h
  · rw [h3] at h
    simp at h
  · rw [h3] at h
    simp at h

end Keystore2Verify.SwKeyblob

namespace keystore2.sw_keyblob.KeyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.SwKeyblob Keystore2Verify.StepAdapters
open Keystore2Verify.SpecStyle
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for `keystore2::sw_keyblob::KeyBlob::new_from_serialized`**

Parses and authenticates a serialized software `KeyBlob`. Under `BlobErrSpecs`,
`SizeOfSpec Std.U32 4`, `Shared0SliceNeSpec`, `CoreSliceFirstSpec`, `CoreNumU32FromNeBytesSpec`,
returning `compute_hmac` (`h_hmac`), and returning opaque `sw_keyblob::deserialize_params`
(`h_des1`, `h_des2`, leaving at least 8 trailing bytes when both succeed so the final MAC slice
does not panic):
- rejects blobs shorter than `minBlobLen` (21 bytes) with `INVALID_KEY_BLOB`;
- propagates `compute_hmac` errors unchanged and rejects mismatched MACs with `INVALID_KEY_BLOB`;
- rejects non-zero versions and out-of-bounds key-material lengths with `INVALID_KEY_BLOB`;
- propagates `deserialize_params` errors unchanged;
- rejects trailing data beyond the 8-byte MAC with `INVALID_KEY_BLOB`, and otherwise returns
  `Ok kb` whose fields match the parsed key material and both deserialized parameter lists.
Intent: sw_keyblob.rs:228-260. -/
@[step]
theorem new_from_serialized_spec (data : Slice Std.U8) (hidden : Slice KeyParam)
    (root : anyhow.Error → ErrRoot)
    (h_specs : BlobErrSpecs root)
    (h_size : SizeOfSpec Std.U32 4)
    (h_ne : Shared0SliceNeSpec)
    (h_first : CoreSliceFirstSpec)
    (h_from : CoreNumU32FromNeBytesSpec)
    (h_hmac : minBlobLen ≤ data.val.length → ∀ s : Slice Std.U8,
      s.val = data.val.take (data.val.length - 8) →
      ∃ r_mac, compute_hmac s hidden = ok r_mac)
    (h_des1 : PastKey data hidden → ∀ d2 : Slice Std.U8,
      d2.val = data.val.drop (5 + u32At data.val 1) →
      ∃ r_hw d3, sw_keyblob.deserialize_params d2 = ok (r_hw, d3))
    (h_des2 : PastKey data hidden → ∀ (d2 : Slice Std.U8) (hw : alloc.vec.Vec KeyParam)
      (d3 : Slice Std.U8), d2.val = data.val.drop (5 + u32At data.val 1) →
      sw_keyblob.deserialize_params d2 = ok (.Ok hw, d3) →
      ∃ r_sw d4, sw_keyblob.deserialize_params d3 = ok (r_sw, d4) ∧
        (∀ sw, r_sw = .Ok sw → 8 ≤ d4.val.length)) :
    new_from_serialized data hidden
      ⦃ (result : core.result.Result KeyBlob anyhow.Error) =>
        (data.val.length < minBlobLen →
          ∃ e, result = .Err e ∧ IsBlobErr root e) ∧
        (minBlobLen ≤ data.val.length → ∀ s : Slice Std.U8,
          s.val = data.val.take (data.val.length - 8) →
          (∀ e, compute_hmac s hidden = ok (.Err e) → result = .Err e) ∧
          (∀ m, compute_hmac s hidden = ok (.Ok m) →
            data.val.drop (data.val.length - 8) ≠ m.val →
            ∃ e, result = .Err e ∧ IsBlobErr root e)) ∧
        (MacOk data hidden →
          (∀ v, data.val.head? = some v → v.val ≠ 0 →
            ∃ e, result = .Err e ∧ IsBlobErr root e) ∧
          (data.val.head? = some 0#u8 → data.val.length - 5 < u32At data.val 1 →
            ∃ e, result = .Err e ∧ IsBlobErr root e)) ∧
        (PastKey data hidden → ∀ d2 : Slice Std.U8,
          d2.val = data.val.drop (5 + u32At data.val 1) →
          (∀ e d3, sw_keyblob.deserialize_params d2 = ok (.Err e, d3) → result = .Err e) ∧
          (∀ hw d3 e d4, sw_keyblob.deserialize_params d2 = ok (.Ok hw, d3) →
            sw_keyblob.deserialize_params d3 = ok (.Err e, d4) → result = .Err e) ∧
          (∀ hw d3 sw d4, sw_keyblob.deserialize_params d2 = ok (.Ok hw, d3) →
            sw_keyblob.deserialize_params d3 = ok (.Ok sw, d4) →
            (8 < d4.val.length → ∃ e, result = .Err e ∧ IsBlobErr root e) ∧
            (d4.val.length = 8 →
              ∃ kb, result = .Ok kb ∧
                kb.key_material.val = (data.val.drop 5).take (u32At data.val 1) ∧
                kb.hw_enforced = hw ∧ kb.sw_enforced = sw))) ∧
        (∀ kb, result = .Ok kb →
          PastKey data hidden ∧
          kb.key_material.val = (data.val.drop 5).take (u32At data.val 1) ∧
          ∃ d2 d3 d4, d2.val = data.val.drop (5 + u32At data.val 1) ∧
            sw_keyblob.deserialize_params d2 = ok (.Ok kb.hw_enforced, d3) ∧
            sw_keyblob.deserialize_params d3 = ok (.Ok kb.sw_enforced, d4) ∧
            d4.val.length = 8) ⦄ := by
  unfold new_from_serialized
  step as ⟨i1, hi1⟩
  have hmax : 21 ≤ Std.Usize.max := by scalar_tac
  have hmac_len : MAC_LEN.val = 8 := by rw [mac_len_eq]; rfl
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have hi4_val : i4.val = minBlobLen := by
    rw [hi4, hi3, hi2, hi1, mac_len_eq]
    unfold minBlobLen
    decide
  split
  · have hlt : data.val.length < minBlobLen := by
      rw [← hi4_val]; scalar_tac
    obtain ⟨⟨h_new, h_ctx, h_fmt⟩, _⟩ := h_specs
    obtain ⟨e_new, he_new, hr0⟩ := h_new (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
    step with of_eq_ok he_new as ⟨e, he_eq⟩
    step*
    obtain ⟨e_ctx, he_ctx, hr1⟩ := h_ctx e s1
    step with of_eq_ok he_ctx as ⟨e1, he1_eq⟩
    refine ⟨fun _ => ⟨e1, rfl, ?_⟩, fun hge => by omega, fun hmac => by have := hmac.1; omega,
      fun hp => by have := hp.1.1; omega, fun _ hok => by cases hok⟩
    unfold IsBlobErr
    rw [he1_eq, hr1, he_eq, hr0]
  · have hge : minBlobLen ≤ data.val.length := by
      rw [← hi4_val]; scalar_tac
    have h8 : 8 ≤ data.val.length := by unfold minBlobLen at hge; omega
    step as ⟨i6, hi6⟩
    step as ⟨mac, hmac_val, _⟩
    step as ⟨i8, hi8⟩
    step as ⟨s, hs_val, _⟩
    have hi6_eq : i6.val = data.val.length - 8 := by
      rw [hi6, mac_len_eq]; simp only [Slice.len_val, Slice.length, UScalar.ofNatCore_val_eq]
    have hi8_eq : i8.val = data.val.length - 8 := by
      rw [hi8, mac_len_eq]; simp only [Slice.len_val, Slice.length, UScalar.ofNatCore_val_eq]
    have hs_take : s.val = data.val.take (data.val.length - 8) := by
      rw [hs_val, hi8_eq]
      simp only [List.slice, Nat.sub_zero, List.drop_zero]
    have hmac_drop : mac.val = data.val.drop (data.val.length - 8) := by
      rw [hmac_val, hi6_eq]
    obtain ⟨r_mac, hrm⟩ := h_hmac hge s hs_take
    step with of_eq_ok hrm as ⟨r, hr_eq⟩
    subst hr_eq
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
      refine ⟨fun hlt => by omega, fun _ s' hs' => ⟨fun e' he' => ?_, fun m hm _ => ?_⟩,
        fun hmac => ?_, fun hp => ?_, fun _ hok => by cases hok⟩
      · have hseq : s' = s := Slice.ext _ _ (hs'.trans hs_take.symm)
        subst hseq
        rw [hrm] at he'
        have h1 := Result.ok_injective he'
        injection h1 with h2
        rw [h2]
      · have hseq : s' = s := Slice.ext _ _ (hs'.trans hs_take.symm)
        subst hseq
        rw [hrm] at hm
        cases Result.ok_injective hm
      · obtain ⟨_, s', m, hs', hm, _⟩ := hmac
        have hseq : s' = s := Slice.ext _ _ (hs'.trans hs_take.symm)
        subst hseq
        rw [hrm] at hm
        cases Result.ok_injective hm
      · obtain ⟨_, s', m, hs', hm, _⟩ := hp.1
        have hseq : s' = s := Slice.ext _ _ (hs'.trans hs_take.symm)
        subst hseq
        rw [hrm] at hm
        cases Result.ok_injective hm
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      step as ⟨b, hb_iff⟩
      split
      · rename_i hbt
        have hne_val : data.val.drop (data.val.length - 8) ≠ val.val := by
          rw [← hmac_drop]
          exact hb_iff.mp hbt
        obtain ⟨⟨h_new, h_ctx, h_fmt⟩, h_str⟩ := h_specs
        obtain ⟨e_new, he_new, hr0⟩ :=
          h_new (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
        step with of_eq_ok he_new as ⟨e, he_eq⟩
        step*
        obtain ⟨e_ctx, he_ctx, hr1⟩ := h_ctx e s2
        step with of_eq_ok he_ctx as ⟨e1, he1_eq⟩
        refine ⟨fun hlt => by omega, fun _ s' hs' => ⟨fun e' he' => ?_, fun m hm _ => ?_⟩,
          fun hmac => ?_, fun hp => ?_, fun _ hok => by cases hok⟩
        · have hseq : s' = s := Slice.ext _ _ (hs'.trans hs_take.symm)
          subst hseq
          rw [hrm] at he'
          cases Result.ok_injective he'
        · refine ⟨e1, rfl, ?_⟩
          unfold IsBlobErr
          rw [he1_eq, hr1, he_eq, hr0]
        · obtain ⟨_, s', m, hs', hm, hdrop⟩ := hmac
          have hseq : s' = s := Slice.ext _ _ (hs'.trans hs_take.symm)
          subst hseq
          rw [hrm] at hm
          have h1 := Result.ok_injective hm
          injection h1 with h2
          subst h2
          exact absurd hdrop hne_val
        · obtain ⟨_, s', m, hs', hm, hdrop⟩ := hp.1
          have hseq : s' = s := Slice.ext _ _ (hs'.trans hs_take.symm)
          subst hseq
          rw [hrm] at hm
          have h1 := Result.ok_injective hm
          injection h1 with h2
          subst h2
          exact absurd hdrop hne_val
      · rename_i hbf
        have heq_mac : data.val.drop (data.val.length - 8) = val.val := by
          by_contra hne_val
          exact hbf (hb_iff.mpr (by rw [hmac_drop]; exact hne_val))
        have h_macok : MacOk data hidden := ⟨hge, s, val, hs_take, hrm, heq_mac⟩
        obtain ⟨ver, rest, hcons⟩ : ∃ ver rest, data.val = ver :: rest := by
          cases hd : data.val with
          | nil => rw [hd] at h8; simp only [List.length_nil] at h8; omega
          | cons ver rest => exact ⟨ver, rest, rfl⟩
        step with sw_keyblob.consume_u8_spec data root h_specs h_first
          as ⟨r1, data1, hr1_nil, hr1_cons⟩
        obtain ⟨hr1_ok, hd1_val⟩ := hr1_cons ver rest hcons
        rw [hr1_ok]
        have hd1_drop : data1.val = data.val.drop 1 := by rw [hd1_val, hcons]; rfl
        simp only [Std.bind_ok]
        split
        · have hver_ne : ver.val ≠ 0 := by
            rw [key_blob_version_eq] at *
            scalar_tac
          obtain ⟨⟨h_new, h_ctx, h_fmt⟩, _⟩ := h_specs
          obtain ⟨e_new, he_new, hr0⟩ :=
            h_new (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
          step with of_eq_ok he_new as ⟨e, he_eq⟩
          step*
          obtain ⟨e_ctx, he_ctx, hr1c⟩ := h_ctx e s2
          step with of_eq_ok he_ctx as ⟨e1, he1_eq⟩
          refine ⟨fun hlt => by omega, fun _ s' hs' => ⟨fun e' he' => ?_, fun m hm hbad => ?_⟩,
            fun _ => ⟨fun _ _ _ => ⟨e1, rfl, ?_⟩, fun h0 _ => ?_⟩,
            fun hp => ?_, fun _ hok => by cases hok⟩
          · have hseq : s' = s := Slice.ext _ _ (hs'.trans hs_take.symm)
            subst hseq
            rw [hrm] at he'
            cases Result.ok_injective he'
          · have hseq : s' = s := Slice.ext _ _ (hs'.trans hs_take.symm)
            subst hseq
            rw [hrm] at hm
            have h1 := Result.ok_injective hm
            injection h1 with h2
            subst h2
            exact absurd heq_mac hbad
          · unfold IsBlobErr
            rw [he1_eq, hr1c, he_eq, hr0]
          · rw [hcons] at h0
            simp only [List.head?_cons, Option.some.injEq] at h0
            exact absurd (by rw [h0]; rfl) hver_ne
          · have h0 := hp.2.1
            rw [hcons] at h0
            simp only [List.head?_cons, Option.some.injEq] at h0
            exact absurd (by rw [h0]; rfl) hver_ne
        · have hver_eq : ver = 0#u8 := by
            rw [key_blob_version_eq] at *
            apply UScalar.eq_of_val_eq
            scalar_tac
          subst hver_eq
          have hhead0 : data.val.head? = some 0#u8 := by rw [hcons]; rfl
          have hd1_len : 4 ≤ data1.val.length := by
            rw [hd1_drop, List.length_drop]; unfold minBlobLen at hge; omega
          have hu1 : u32At data1.val 0 = u32At data.val 1 := by
            simp only [hd1_drop, u32At, List.drop_zero]
          step with sw_keyblob.consume_vec_spec data1 root h_specs.1 h_size h_from
            as ⟨r2, data2, hr2_lt, hr2_gt, hr2_ok⟩
          cases hr2 : r2 with
          | Err e =>
            have hbig : data.val.length - 5 < u32At data.val 1 := by
              by_contra hle
              have hle' : u32At data1.val 0 ≤ data1.val.length - 4 := by
                rw [hu1, hd1_drop, List.length_drop]; omega
              obtain ⟨v, hv, _, _⟩ := hr2_ok hd1_len hle'
              rw [hr2] at hv
              cases hv
            have hbig' : data1.val.length - 4 < u32At data1.val 0 := by
              rw [hu1, hd1_drop, List.length_drop]; omega
            obtain ⟨e', he', _, hblob⟩ := hr2_gt hd1_len hbig'
            rw [hr2] at he'
            injection he' with hee
            simp only [Std.bind_ok,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
            refine ⟨fun hlt => by omega, fun _ s' hs' => ⟨fun e2 he2 => ?_, fun m hm hbad => ?_⟩,
              fun _ => ⟨fun v hv hvne => ?_, fun _ _ => ⟨e, rfl, hee ▸ hblob⟩⟩,
              fun hp => by have := hp.2.2; omega, fun _ hok => by cases hok⟩
            · have hseq : s' = s := Slice.ext _ _ (hs'.trans hs_take.symm)
              subst hseq
              rw [hrm] at he2
              cases Result.ok_injective he2
            · have hseq : s' = s := Slice.ext _ _ (hs'.trans hs_take.symm)
              subst hseq
              rw [hrm] at hm
              have h1 := Result.ok_injective hm
              injection h1 with h2
              subst h2
              exact absurd heq_mac hbad
            · rw [hhead0] at hv
              injection hv with hv0
              exact absurd (by rw [← hv0]; rfl) hvne
          | Ok val2 =>
            have hklen : u32At data.val 1 ≤ data.val.length - 5 := by
              by_contra hgt
              have hgt' : data1.val.length - 4 < u32At data1.val 0 := by
                rw [hu1, hd1_drop, List.length_drop]; omega
              obtain ⟨e', he', _, _⟩ := hr2_gt hd1_len hgt'
              rw [hr2] at he'
              cases he'
            have hklen' : u32At data1.val 0 ≤ data1.val.length - 4 := by
              rw [hu1, hd1_drop, List.length_drop]; omega
            obtain ⟨v2, hv2, hv2_val, hd2_val⟩ := hr2_ok hd1_len hklen'
            rw [hr2] at hv2
            injection hv2 with hv2_eq
            subst hv2_eq
            have hkm_val : val2.val = (data.val.drop 5).take (u32At data.val 1) := by
              rw [hv2_val, hu1, hd1_drop, List.drop_drop]
            have hd2_drop : data2.val = data.val.drop (5 + u32At data.val 1) := by
              rw [hd2_val, hu1, hd1_drop, List.drop_drop]
              congr 1
              omega
            have h_past : PastKey data hidden := ⟨h_macok, hhead0, hklen⟩
            simp only [Std.bind_ok]
            obtain ⟨r_hw, d3, hdes1⟩ := h_des1 h_past data2 hd2_drop
            step with of_eq_ok hdes1 as ⟨r3, data3, hr3_eq, hd3_eq⟩
            subst hr3_eq hd3_eq
            cases r3 with
            | Err e =>
              simp only [Std.bind_ok,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
              refine ⟨fun hlt => by omega,
                fun _ s' hs' => ⟨fun e2 he2 => ?_, fun m hm hbad => ?_⟩,
                fun _ => ⟨fun v hv hvne => ?_, fun _ hbig => by omega⟩,
                fun _ d2' hd2' => ⟨fun e' d3' hd' => ?_, fun hw d3' e' d4' hd' _ => ?_,
                  fun hw d3' sw d4' hd' _ => ?_⟩,
                fun _ hok => by cases hok⟩
              · have hseq : s' = s := Slice.ext _ _ (hs'.trans hs_take.symm)
                subst hseq; rw [hrm] at he2; cases Result.ok_injective he2
              · have hseq : s' = s := Slice.ext _ _ (hs'.trans hs_take.symm)
                subst hseq; rw [hrm] at hm
                have h1 := Result.ok_injective hm; injection h1 with h2; subst h2
                exact absurd heq_mac hbad
              · rw [hhead0] at hv; injection hv with hv0; exact absurd (by rw [← hv0]; rfl) hvne
              · have hd2eq : d2' = data2 := Slice.ext _ _ (hd2'.trans hd2_drop.symm)
                subst hd2eq; rw [hdes1] at hd'
                have h1 := Result.ok_injective hd'
                injection h1 with h2 _
                injection h2 with h3; rw [h3]
              · have hd2eq : d2' = data2 := Slice.ext _ _ (hd2'.trans hd2_drop.symm)
                subst hd2eq; rw [hdes1] at hd'
                have h1 := Result.ok_injective hd'
                injection h1 with h2 _; cases h2
              · have hd2eq : d2' = data2 := Slice.ext _ _ (hd2'.trans hd2_drop.symm)
                subst hd2eq; rw [hdes1] at hd'
                have h1 := Result.ok_injective hd'
                injection h1 with h2 _; cases h2
            | Ok val3 =>
              simp only [Std.bind_ok]
              obtain ⟨r_sw, d4, hdes2, hd4_len⟩ := h_des2 h_past data2 val3 data3 hd2_drop hdes1
              step with of_eq_ok hdes2 as ⟨r4, data4, hr4_eq, hd4_eq⟩
              subst hr4_eq hd4_eq
              cases r4 with
              | Err e =>
                simp only [Std.bind_ok,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
                refine ⟨fun hlt => by omega,
                  fun _ s' hs' => ⟨fun e2 he2 => ?_, fun m hm hbad => ?_⟩,
                  fun _ => ⟨fun v hv hvne => ?_, fun _ hbig => by omega⟩,
                  fun _ d2' hd2' => ⟨fun e' d3' hd' => ?_, fun hw d3' e' d4' hd1' hd2'' => ?_,
                    fun hw d3' sw d4' hd1' hd2'' => ?_⟩,
                  fun _ hok => by cases hok⟩
                · have hseq : s' = s := Slice.ext _ _ (hs'.trans hs_take.symm)
                  subst hseq; rw [hrm] at he2; cases Result.ok_injective he2
                · have hseq : s' = s := Slice.ext _ _ (hs'.trans hs_take.symm)
                  subst hseq; rw [hrm] at hm
                  have h1 := Result.ok_injective hm; injection h1 with h2; subst h2
                  exact absurd heq_mac hbad
                · rw [hhead0] at hv; injection hv with hv0; exact absurd (by rw [← hv0]; rfl) hvne
                · have hd2eq : d2' = data2 := Slice.ext _ _ (hd2'.trans hd2_drop.symm)
                  subst hd2eq; rw [hdes1] at hd'
                  have h1 := Result.ok_injective hd'; injection h1 with h2 _; cases h2
                · have hd2eq : d2' = data2 := Slice.ext _ _ (hd2'.trans hd2_drop.symm)
                  subst hd2eq; rw [hdes1] at hd1'
                  have h1 := Result.ok_injective hd1'; injection h1 with _ hd3eq
                  subst hd3eq; rw [hdes2] at hd2''
                  have h2 := Result.ok_injective hd2''; injection h2 with h3 _
                  injection h3 with h4; rw [h4]
                · have hd2eq : d2' = data2 := Slice.ext _ _ (hd2'.trans hd2_drop.symm)
                  subst hd2eq; rw [hdes1] at hd1'
                  have h1 := Result.ok_injective hd1'; injection h1 with _ hd3eq
                  subst hd3eq; rw [hdes2] at hd2''
                  have h2 := Result.ok_injective hd2''; injection h2 with h3 _; cases h3
              | Ok val4 =>
                have hd4_ge8 : 8 ≤ data4.val.length := hd4_len val4 rfl
                simp only [Std.bind_ok]
                step as ⟨rest_s, hrest_val, _⟩
                step as ⟨b1, hb1_eq⟩
                split
                · have hd4_eq8 : data4.val.length = 8 := by
                    have hlen0 : rest_s.val.length = 0 := by
                      have hb1t : b1 = true := by assumption
                      rw [hb1t] at hb1_eq
                      exact hb1_eq.mp rfl
                    rw [hrest_val, mac_len_eq, List.length_drop] at hlen0
                    simp only [UScalar.ofNatCore_val_eq] at hlen0
                    omega
                  rw [WP.spec_ok]
                  refine ⟨fun hlt => by omega,
                    fun _ s' hs' => ⟨fun e2 he2 => ?_, fun m hm hbad => ?_⟩,
                    fun _ => ⟨fun v hv hvne => ?_, fun _ hbig => by omega⟩,
                    fun _ d2' hd2' => ⟨fun e' d3' hd' => ?_, fun hw d3' e' d4' hd1' hd2'' => ?_,
                      fun hw d3' sw d4' hd1' hd2'' => ?_⟩,
                    fun kb hkb => ?_⟩
                  · have hseq : s' = s := Slice.ext _ _ (hs'.trans hs_take.symm)
                    subst hseq; rw [hrm] at he2; cases Result.ok_injective he2
                  · have hseq : s' = s := Slice.ext _ _ (hs'.trans hs_take.symm)
                    subst hseq; rw [hrm] at hm
                    have h1 := Result.ok_injective hm; injection h1 with h2; subst h2
                    exact absurd heq_mac hbad
                  · rw [hhead0] at hv; injection hv with hv0
                    exact absurd (by rw [← hv0]; rfl) hvne
                  · have hd2eq : d2' = data2 := Slice.ext _ _ (hd2'.trans hd2_drop.symm)
                    subst hd2eq; rw [hdes1] at hd'
                    have h1 := Result.ok_injective hd'; injection h1 with h2 _; cases h2
                  · have hd2eq : d2' = data2 := Slice.ext _ _ (hd2'.trans hd2_drop.symm)
                    subst hd2eq; rw [hdes1] at hd1'
                    have h1 := Result.ok_injective hd1'; injection h1 with _ hd3eq
                    subst hd3eq; rw [hdes2] at hd2''
                    have h2 := Result.ok_injective hd2''; injection h2 with h3 _; cases h3
                  · have hd2eq : d2' = data2 := Slice.ext _ _ (hd2'.trans hd2_drop.symm)
                    subst hd2eq; rw [hdes1] at hd1'
                    have h1 := Result.ok_injective hd1'; injection h1 with hhw hd3eq
                    injection hhw with hhweq; subst hhweq hd3eq; rw [hdes2] at hd2''
                    have h2 := Result.ok_injective hd2''; injection h2 with hsw hd4eq
                    injection hsw with hsweq; subst hsweq hd4eq
                    exact ⟨fun hgt => by omega, fun _ => ⟨_, rfl, hkm_val, rfl, rfl⟩⟩
                  · injection hkb with hkbeq
                    subst hkbeq
                    exact ⟨h_past, hkm_val, data2, data3, data4, hd2_drop, hdes1, hdes2, hd4_eq8⟩
                · have hd4_gt8 : 8 < data4.val.length := by
                    have hne0 : rest_s.val.length ≠ 0 := by
                      intro h0
                      have hb1f : ¬ b1 = true := by assumption
                      have ht : b1 = true := by
                        rw [hb1_eq]
                        simp only [Slice.length, h0]
                      exact hb1f ht
                    rw [hrest_val, mac_len_eq, List.length_drop] at hne0
                    simp only [UScalar.ofNatCore_val_eq] at hne0
                    omega
                  obtain ⟨⟨h_new, h_ctx, h_fmt⟩, _⟩ := h_specs
                  obtain ⟨e_new, he_new, hr0⟩ :=
                    h_new (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
                  step with of_eq_ok he_new as ⟨e, he_eq⟩
                  step*
                  obtain ⟨e_ctx, he_ctx, hr1c⟩ := h_ctx e s2
                  step with of_eq_ok he_ctx as ⟨e1, he1_eq⟩
                  refine ⟨fun hlt => by omega,
                    fun _ s' hs' => ⟨fun e2 he2 => ?_, fun m hm hbad => ?_⟩,
                    fun _ => ⟨fun v hv hvne => ?_, fun _ hbig => by omega⟩,
                    fun _ d2' hd2' => ⟨fun e' d3' hd' => ?_, fun hw d3' e' d4' hd1' hd2'' => ?_,
                      fun hw d3' sw d4' hd1' hd2'' => ?_⟩,
                    fun _ hok => by cases hok⟩
                  · have hseq : s' = s := Slice.ext _ _ (hs'.trans hs_take.symm)
                    subst hseq; rw [hrm] at he2; cases Result.ok_injective he2
                  · have hseq : s' = s := Slice.ext _ _ (hs'.trans hs_take.symm)
                    subst hseq; rw [hrm] at hm
                    have h1 := Result.ok_injective hm; injection h1 with h2; subst h2
                    exact absurd heq_mac hbad
                  · rw [hhead0] at hv; injection hv with hv0
                    exact absurd (by rw [← hv0]; rfl) hvne
                  · have hd2eq : d2' = data2 := Slice.ext _ _ (hd2'.trans hd2_drop.symm)
                    subst hd2eq; rw [hdes1] at hd'
                    have h1 := Result.ok_injective hd'; injection h1 with h2 _; cases h2
                  · have hd2eq : d2' = data2 := Slice.ext _ _ (hd2'.trans hd2_drop.symm)
                    subst hd2eq; rw [hdes1] at hd1'
                    have h1 := Result.ok_injective hd1'; injection h1 with _ hd3eq
                    subst hd3eq; rw [hdes2] at hd2''
                    have h2 := Result.ok_injective hd2''; injection h2 with h3 _; cases h3
                  · have hd2eq : d2' = data2 := Slice.ext _ _ (hd2'.trans hd2_drop.symm)
                    subst hd2eq; rw [hdes1] at hd1'
                    have h1 := Result.ok_injective hd1'; injection h1 with hhw hd3eq
                    injection hhw with hhweq; subst hhweq hd3eq; rw [hdes2] at hd2''
                    have h2 := Result.ok_injective hd2''; injection h2 with hsw hd4eq
                    injection hsw with hsweq; subst hsweq hd4eq
                    refine ⟨fun _ => ⟨e1, rfl, ?_⟩, fun heq => by omega⟩
                    unfold IsBlobErr
                    rw [he1_eq, hr1c, he_eq, hr0]

end keystore2.sw_keyblob.KeyBlob
