/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.SwKeyblob
import Keystore2Verify.Proofs.Lemmas.SwKeyblobExportBody
import Keystore2Verify.Proofs.SwKeyblob.Pkcs8WrapNistKey
import Keystore2Verify.Proofs.Lemmas.SwKeyblobExportWrap
import Keystore2Verify.Proofs.SwKeyblob.NewFromSerialized
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-! The forward statements fix outcomes of the calls that `export_key` makes and say what it
returns. The success inverses instead start from the returned value. `ParsesTo` is the call of
`new_from_serialized`, `comb` is the hardware enforced parameters followed by the software enforced
ones, and the tag lookups are `get_tag_value` on `comb`. Its existence witnesses model capacity, not
Rust byte capacity or allocation success. Outcomes of opaque calls are explicit hypotheses in the
forward statements and recovered witnesses in the inverses. -/

namespace Keystore2Verify.SwKeyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open alloc.vec

/-- conditional: if `export_key` returns `Ok`, the blob passed the MAC check. There is a hidden
input `hidden`, the outcome of `hidden_params` on `params` (`HiddenOf`), such that the blob has at
least 21 bytes and its last 8 bytes equal the MAC computed over the other bytes and `hidden`
(`MacOk`). The outcome of `hidden_params` is derived from the observed success, not assumed. This
is a fact about the control flow of the function; it says nothing about the strength of the MAC.
Hypotheses: the assumptions `SizeOfSpec Std.U32 4` and `Shared0SliceNeSpec`. -/
theorem export_key_ok_mac (hsize : SizeOfSpec Std.U32 4) (hne : Shared0SliceNeSpec)
    (data : Slice Std.U8) (params : Slice KeyParam)
    (out : KeyFormat.KeyFormat × alloc.vec.Vec Std.U8 × alloc.vec.Vec KeyParam)
    (h : sw_keyblob.export_key data params = ok (.Ok out)) :
    ∃ hidden, HiddenOf params hidden ∧ MacOk data hidden := by
  obtain ⟨kb, hidden, hid, hn⟩ := ek_ok_parse data params out h
  exact ⟨hidden, hid, nfs_ok_mac hsize hne data hidden kb hn⟩

/-- conditional: a blob of fewer than 21 bytes gives an error whose root cause is
`INVALID_KEY_BLOB`. Hypotheses: `HiddenOf` (the outcome of `hidden_params`), `BlobErrFmtSpecs`, and
the assumption `SizeOfSpec Std.U32 4`. -/
theorem export_key_err_short (root : anyhow.Error → ErrRoot) (hspecs : BlobErrFmtSpecs root)
    (hsize : SizeOfSpec Std.U32 4) (data : Slice Std.U8) (params hidden : Slice KeyParam)
    (hid : HiddenOf params hidden) (h : data.val.length < minBlobLen) :
    ∃ e, sw_keyblob.export_key data params = ok (.Err e) ∧ IsBlobErr root e := by
  obtain ⟨e, he, hr⟩ := nfs_err_short root hspecs hsize data hidden h
  exact ⟨e, ek_err_parse data params e ⟨hidden, hid, he⟩, hr⟩

/-- conditional: if the MAC of the blob does not match, `export_key` returns an error whose root
cause is `INVALID_KEY_BLOB`. Hypotheses: `HiddenOf`, the blob has at least 21 bytes, the outcome
of `compute_hmac` on all bytes but the last 8 (`s`) and the hidden input, the last 8 bytes
differ from it, `BlobErrSpecs`, and the assumptions `SizeOfSpec Std.U32 4` and
`Shared0SliceNeSpec`. -/
theorem export_key_err_mac (root : anyhow.Error → ErrRoot) (hspecs : BlobErrSpecs root)
    (hsize : SizeOfSpec Std.U32 4) (hne : Shared0SliceNeSpec) (data : Slice Std.U8)
    (params hidden : Slice KeyParam) (hid : HiddenOf params hidden)
    (h : minBlobLen ≤ data.val.length) (s : Slice Std.U8)
    (hs : s.val = data.val.take (data.val.length - 8)) (m : alloc.vec.Vec Std.U8)
    (hmac : sw_keyblob.KeyBlob.compute_hmac s hidden = ok (.Ok m))
    (hbad : data.val.drop (data.val.length - 8) ≠ m.val) :
    ∃ e, sw_keyblob.export_key data params = ok (.Err e) ∧ IsBlobErr root e := by
  obtain ⟨e, he, hr⟩ := nfs_err_mac root hspecs hsize hne data hidden h s hs m hmac hbad
  exact ⟨e, ek_err_parse data params e ⟨hidden, hid, he⟩, hr⟩

/-- conditional: if the parser returns `Err e`, then `export_key` returns the same
error `e`: the error value is passed through unchanged. This covers every error of
`new_from_serialized`. Hypothesis: `ParsesTo` with the result `Err e`. -/
theorem export_key_err_parse (data : Slice Std.U8)
    (params : Slice KeyParam) (e : anyhow.Error)
    (hp : ParsesTo data params (ok (.Err e))) :
    sw_keyblob.export_key data params = ok (.Err e) := by
  exact ek_err_parse data params e hp

/-- conditional: if the parser fails, then `export_key` returns the same `fail x`. Hypothesis:
`ParsesTo` with the failure `x`. -/
theorem export_key_fail_parse (data : Slice Std.U8) (params : Slice KeyParam) (x : Error)
    (hp : ParsesTo data params (fail x)) :
    sw_keyblob.export_key data params = fail x := by
  exact ek_fail_parse data params x hp

/-- conditional: if both parameter lists parse and the remaining slice is shorter than the MAC,
the parser's outer failure propagates to `export_key`. A reading of the Rust source shows that
this panic is reachable (`data[8..]` in `sw_keyblob.rs:255`, where the parser reads from the
whole blob, the MAC bytes included). The Lean statement assumes the hidden parameters, the
parser outcomes and the length of the remainder. Hypotheses: `HiddenOf`, `PastKey` (the MAC is
good, the version is 0, and the key material fits), both calls of `deserialize_params` return
`Ok`, the slice `d4` that is left is shorter than 8 bytes, and the assumptions
`SizeOfSpec Std.U32 4`, `Shared0SliceNeSpec`, `CoreSliceFirstSpec` and
`CoreNumU32FromNeBytesSpec`. -/
theorem export_key_fail_rest (hsize : SizeOfSpec Std.U32 4) (hne : Shared0SliceNeSpec)
    (hfirst : CoreSliceFirstSpec) (hfrom : CoreNumU32FromNeBytesSpec) (data : Slice Std.U8)
    (params hidden : Slice KeyParam) (hid : HiddenOf params hidden)
    (hpast : PastKey data hidden) (d2 : Slice Std.U8)
    (hd2 : d2.val = data.val.drop (5 + u32At data.val 1))
    (hw : alloc.vec.Vec KeyParam) (d3 : Slice Std.U8)
    (hdes1 : sw_keyblob.deserialize_params d2 = ok (.Ok hw, d3))
    (sw : alloc.vec.Vec KeyParam) (d4 : Slice Std.U8)
    (hdes2 : sw_keyblob.deserialize_params d3 = ok (.Ok sw, d4))
    (hrest : d4.val.length < 8) :
    ∃ x, sw_keyblob.export_key data params = fail x := by
  obtain ⟨x, hx⟩ := nfs_fail_rest hsize hne hfirst hfrom data hidden hpast d2 hd2 hw d3 hdes1 sw
    d4 hdes2 hrest
  exact ⟨x, ek_fail_parse data params x ⟨hidden, hid, hx⟩⟩

/-- conditional: if the `ALGORITHM` lookup returns `none`, `export_key` returns an error whose root
cause is `INVALID_KEY_BLOB`. Hypotheses: `ParsesTo` with `Ok kb`, `comb` is the two lists joined,
`get_tag_value comb ALGORITHM` returns `none`, `BlobErrSpecs`, and the assumption
`KeyParameterCloneSpec`. -/
theorem export_key_err_no_algorithm (root : anyhow.Error → ErrRoot) (hspecs : BlobErrSpecs root)
    (hclone : KeyParameterCloneSpec) (data : Slice Std.U8) (params : Slice KeyParam)
    (kb : sw_keyblob.KeyBlob) (hp : ParsesTo data params (ok (.Ok kb)))
    (comb : Slice KeyParam) (hcomb : CombinedOf kb comb)
    (hget : sw_keyblob.get_tag_value comb Tag.Tag.ALGORITHM = ok none) :
    ∃ e, sw_keyblob.export_key data params = ok (.Err e) ∧ IsBlobErr root e := by
  obtain ⟨⟨hnew, hctx, hfmt⟩, hstr⟩ := hspecs
  obtain ⟨hidden, ⟨rots, hv, hr, hh, hd⟩, hn⟩ := hp
  subst hr hd
  obtain ⟨cs, hex, hcs⟩ := ek_comb hclone kb comb hcomb
  obtain ⟨e0, he0, hr0⟩ := hnew (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
  obtain ⟨a, ha⟩ := hstr (toStr "keystore2/src/sw_keyblob.rs:67: No algorithm found!")
  obtain ⟨s0, hs0⟩ := hfmt a
  obtain ⟨e1, he1, hr1⟩ := hctx e0 s0
  refine ⟨e1, ?_, by unfold IsBlobErr; rw [hr1, hr0]⟩
  unfold sw_keyblob.export_key
  simp [lift, hh, hn, hex, hcs, hget, core.result.Result.Insts.CoreOpsTry.branch,
    core.option.Option.ok_or_else,
    sw_keyblob.export_key.closure.Insts.CoreOpsFunctionFnOnceTupleError.call_once, he0, ha, hs0,
    core.hint.must_use, he1,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- conditional: if the returned `ALGORITHM` value is not `Algorithm` of AES, triple DES, HMAC, RSA
or EC (ML-DSA, any other integer, or a value of another kind), `export_key` returns an error whose
root cause is `INVALID_KEY_BLOB`. Hypotheses: as for `export_key_err_no_algorithm`, with
`BlobErrFmtSpecs` in place of `BlobErrSpecs`, `get_tag_value` returning `some v` and `v` not a
`KnownAlgorithm`, and the assumption `KeyParameterCloneSpec`. -/
theorem export_key_err_algorithm (root : anyhow.Error → ErrRoot) (hspecs : BlobErrFmtSpecs root)
    (hclone : KeyParameterCloneSpec) (data : Slice Std.U8) (params : Slice KeyParam)
    (kb : sw_keyblob.KeyBlob) (hp : ParsesTo data params (ok (.Ok kb)))
    (comb : Slice KeyParam) (hcomb : CombinedOf kb comb)
    (v : ParamValue) (hget : sw_keyblob.get_tag_value comb Tag.Tag.ALGORITHM = ok (some v))
    (hv : ¬ KnownAlgorithm v) :
    ∃ e, sw_keyblob.export_key data params = ok (.Err e) ∧ IsBlobErr root e := by
  obtain ⟨hnew, hctx, hfmt⟩ := hspecs
  obtain ⟨hidden, ⟨rots, hvv, hr, hh, hd⟩, hn⟩ := hp
  subst hr hd
  obtain ⟨cs, hex, hcs⟩ := ek_comb hclone kb comb hcomb
  obtain ⟨e0, he0, hr0⟩ := hnew (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
  obtain ⟨s0, hs0⟩ := hfmt noArgs
  obtain ⟨e1, he1, hr1⟩ := hctx e0 s0
  refine ⟨e1, ?_, by unfold IsBlobErr; rw [hr1, hr0]⟩
  unfold sw_keyblob.export_key
  simp only [lift, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or_else,
    ite_self, arg_new_debug_eq, args_new_eq, bind_ok, Std.bind_assoc, hh, hn, hex, hcs, hget,
    uncurry_apply_pair]
  cases v with
  | Algorithm a =>
    have n32 : a ≠ 32#i32 := fun h => hv ⟨a, rfl, Or.inl (Or.inl h)⟩
    have n33 : a ≠ 33#i32 := fun h => hv ⟨a, rfl, Or.inl (Or.inr (Or.inl h))⟩
    have n128 : a ≠ 128#i32 := fun h => hv ⟨a, rfl, Or.inl (Or.inr (Or.inr h))⟩
    have n1 : a ≠ 1#i32 := fun h => hv ⟨a, rfl, Or.inr (Or.inl h)⟩
    have n3 : a ≠ 3#i32 := fun h => hv ⟨a, rfl, Or.inr (Or.inr h)⟩
    dsimp only
    split <;> first
      | (simp [he0, hs0, core.hint.must_use, he1]; done)
      | exact absurd rfl n32 | exact absurd rfl n33 | exact absurd rfl n128
      | exact absurd rfl n1 | exact absurd rfl n3
  | _ =>
    simp [he0, hs0, core.hint.must_use, he1]

/-- conditional: for an AES, triple DES or HMAC key, `export_key` returns `Ok` of the format
`RAW`, the key material of the blob without change, and the two parameter lists joined (hardware
enforced first). In the Rust source this branch does not look up the curve. Hypotheses: as for
`export_key_err_no_algorithm` without `BlobErrSpecs`, with `get_tag_value` returning `Algorithm(a)`
for a `RawAlgorithm a`, and the assumption `KeyParameterCloneSpec`. -/
theorem export_key_ok_raw (hclone : KeyParameterCloneSpec) (data : Slice Std.U8)
    (params : Slice KeyParam) (kb : sw_keyblob.KeyBlob)
    (hp : ParsesTo data params (ok (.Ok kb))) (comb : Slice KeyParam)
    (hcomb : CombinedOf kb comb) (a : Algorithm.Algorithm)
    (hget : sw_keyblob.get_tag_value comb Tag.Tag.ALGORITHM = ok (some (algV a)))
    (ha : RawAlgorithm a) :
    ∃ c, sw_keyblob.export_key data params
        = ok (.Ok (KeyFormat.KeyFormat.RAW, kb.key_material, c)) ∧ c.val = comb.val := by
  obtain ⟨hidden, ⟨rots, hv, hr, hh, hd⟩, hn⟩ := hp
  subst hr hd
  obtain ⟨cs, hex, hcs⟩ := ek_comb hclone kb comb hcomb
  refine ⟨cs, ?_, by rw [← hcs]; simp [Vec.deref]⟩
  unfold sw_keyblob.export_key
  simp only [lift, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or_else,
    ite_self, arg_new_debug_eq, args_new_eq, bind_ok, Std.bind_assoc, hh, hn, hex, hcs, hget,
    uncurry_apply_pair]
  rcases ha with rfl | rfl | rfl <;>
    simp [algAES, algTripleDes, algHMAC, KeyFormat.KeyFormat.RAW, I32.ofInt, IScalar.ofInt,
      IScalar.ofIntCore]

/-- conditional: when the algorithm lookup returns `Algorithm(RSA)`, the branch selects `PKCS8`
and rejects the pair. Under the hypotheses below, `export_key` returns an error with root cause
`INVALID_KEY_BLOB`.
Hypotheses: as for `export_key_ok_raw`, with `Algorithm(RSA)`, and `BlobErrFmtSpecs`. -/
theorem export_key_err_rsa (root : anyhow.Error → ErrRoot) (hspecs : BlobErrFmtSpecs root)
    (hclone : KeyParameterCloneSpec) (data : Slice Std.U8) (params : Slice KeyParam)
    (kb : sw_keyblob.KeyBlob) (hp : ParsesTo data params (ok (.Ok kb)))
    (comb : Slice KeyParam) (hcomb : CombinedOf kb comb)
    (hget : sw_keyblob.get_tag_value comb Tag.Tag.ALGORITHM = ok (some (algV algRSA))) :
    ∃ e, sw_keyblob.export_key data params = ok (.Err e) ∧ IsBlobErr root e := by
  obtain ⟨hnew, hctx, hfmt⟩ := hspecs
  obtain ⟨hidden, ⟨rots, hv, hr, hh, hd⟩, hn⟩ := hp
  subst hr hd
  obtain ⟨cs, hex, hcs⟩ := ek_comb hclone kb comb hcomb
  obtain ⟨e0, he0, hr0⟩ := hnew (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
  obtain ⟨s0, hs0⟩ := hfmt noArgs
  obtain ⟨e1, he1, hr1⟩ := hctx e0 s0
  refine ⟨e1, ?_, by unfold IsBlobErr; rw [hr1, hr0]⟩
  unfold sw_keyblob.export_key
  simp [lift, hh, hn, hex, hcs, hget, core.result.Result.Insts.CoreOpsTry.branch,
    core.option.Option.ok_or_else, algRSA, KeyFormat.KeyFormat.PKCS8, I32.ofInt, IScalar.ofInt,
    IScalar.ofIntCore, he0, hs0, core.hint.must_use, he1]

/-- conditional: for an EC key with no parameter that has the tag `EC_CURVE`, `export_key` returns
an error whose root cause is `INVALID_KEY_BLOB`. Hypotheses: as for `export_key_ok_raw`, with
`Algorithm(EC)`, `get_tag_value comb EC_CURVE` returning `none`, and `BlobErrSpecs`. -/
theorem export_key_err_no_curve (root : anyhow.Error → ErrRoot) (hspecs : BlobErrSpecs root)
    (hclone : KeyParameterCloneSpec) (data : Slice Std.U8) (params : Slice KeyParam)
    (kb : sw_keyblob.KeyBlob) (hp : ParsesTo data params (ok (.Ok kb)))
    (comb : Slice KeyParam) (hcomb : CombinedOf kb comb)
    (hget : sw_keyblob.get_tag_value comb Tag.Tag.ALGORITHM = ok (some (algV algEC)))
    (hcurve : sw_keyblob.get_tag_value comb Tag.Tag.EC_CURVE = ok none) :
    ∃ e, sw_keyblob.export_key data params = ok (.Err e) ∧ IsBlobErr root e := by
  obtain ⟨⟨hnew, hctx, hfmt⟩, hstr⟩ := hspecs
  obtain ⟨hidden, ⟨rots, hv, hr, hh, hd⟩, hn⟩ := hp
  subst hr hd
  obtain ⟨cs, hex, hcs⟩ := ek_comb hclone kb comb hcomb
  obtain ⟨e0, he0, hr0⟩ := hnew (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
  obtain ⟨a, ha⟩ :=
    hstr (toStr "keystore2/src/sw_keyblob.rs:82: Failed to determine curve for EC key!")
  obtain ⟨s0, hs0⟩ := hfmt a
  obtain ⟨e1, he1, hr1⟩ := hctx e0 s0
  refine ⟨e1, ?_, by unfold IsBlobErr; rw [hr1, hr0]⟩
  unfold sw_keyblob.export_key
  simp [lift, hh, hn, hex, hcs, hget, hcurve, core.result.Result.Insts.CoreOpsTry.branch,
    core.option.Option.ok_or_else, algEC, KeyFormat.KeyFormat.PKCS8, I32.ofInt, IScalar.ofInt,
    IScalar.ofIntCore,
    sw_keyblob.export_key.closure_1.Insts.CoreOpsFunctionFnOnceTupleError.call_once,
    he0, ha, hs0, core.hint.must_use, he1,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- conditional: for an EC key whose returned `EC_CURVE` value is not `EcCurve` of P-224, P-256,
P-384, P-521 or Curve25519, `export_key` returns an error whose root cause is `INVALID_KEY_BLOB`.
Hypotheses: as for `export_key_err_no_curve`, with `BlobErrFmtSpecs` in place of `BlobErrSpecs`,
`get_tag_value comb EC_CURVE` returning `some cv` and `cv` not a `KnownCurve`. -/
theorem export_key_err_curve (root : anyhow.Error → ErrRoot) (hspecs : BlobErrFmtSpecs root)
    (hclone : KeyParameterCloneSpec) (data : Slice Std.U8) (params : Slice KeyParam)
    (kb : sw_keyblob.KeyBlob) (hp : ParsesTo data params (ok (.Ok kb)))
    (comb : Slice KeyParam) (hcomb : CombinedOf kb comb)
    (hget : sw_keyblob.get_tag_value comb Tag.Tag.ALGORITHM = ok (some (algV algEC)))
    (cv : ParamValue) (hcurve : sw_keyblob.get_tag_value comb Tag.Tag.EC_CURVE = ok (some cv))
    (hcv : ¬ KnownCurve cv) :
    ∃ e, sw_keyblob.export_key data params = ok (.Err e) ∧ IsBlobErr root e := by
  obtain ⟨hnew, hctx, hfmt⟩ := hspecs
  obtain ⟨hidden, ⟨rots, hvv, hr, hh, hd⟩, hn⟩ := hp
  subst hr hd
  obtain ⟨cs, hex, hcs⟩ := ek_comb hclone kb comb hcomb
  obtain ⟨e0, he0, hr0⟩ := hnew (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
  obtain ⟨s0, hs0⟩ := hfmt noArgs
  obtain ⟨e1, he1, hr1⟩ := hctx e0 s0
  refine ⟨e1, ?_, by unfold IsBlobErr; rw [hr1, hr0]⟩
  unfold sw_keyblob.export_key
  cases cv with
  | EcCurve c =>
    have n4 : c ≠ 4#i32 := fun h => hcv ⟨c, rfl, Or.inl h⟩
    have n0 : c ≠ 0#i32 :=
      fun h => hcv ⟨c, rfl, Or.inr ⟨_, Or.inl ⟨by simp [h, EcCurve.EcCurve.P_224], rfl⟩⟩⟩
    have n1 : c ≠ 1#i32 :=
      fun h => hcv ⟨c, rfl, Or.inr ⟨_, Or.inr (Or.inl ⟨by simp [h, EcCurve.EcCurve.P_256], rfl⟩)⟩⟩
    have n2 : c ≠ 2#i32 := fun h =>
      hcv ⟨c, rfl, Or.inr ⟨_, Or.inr (Or.inr (Or.inl ⟨by simp [h, EcCurve.EcCurve.P_384], rfl⟩))⟩⟩
    have n3 : c ≠ 3#i32 := fun h =>
      hcv ⟨c, rfl, Or.inr ⟨_, Or.inr (Or.inr (Or.inr ⟨by simp [h, EcCurve.EcCurve.P_521], rfl⟩))⟩⟩
    simp only [lift, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or_else,
      ite_self, arg_new_debug_eq, args_new_eq, bind_ok, Std.bind_assoc, KeyFormat.KeyFormat.PKCS8,
      I32.ofInt, IScalar.ofInt, IScalar.ofIntCore, IScalarTy.I32_numBits_eq, Nat.reducePow,
      Int.reducePow, Int.reduceMod, Int.toNat_one, Fin.mk_one, Fin.isValue,
      BitVec.reduceBitVecOfFin, hh, hn, hex, hcs, hget, algEC, Int.reduceToNat, Fin.reduceFinMk,
      hcurve, uncurry_apply_pair]
    split <;> first
      | (simp [he0, hs0, core.hint.must_use, he1]; done)
      | exact absurd rfl n4 | exact absurd rfl n0 | exact absurd rfl n1 | exact absurd rfl n2
      | exact absurd rfl n3
  | _ =>
    simp [lift, hh, hn, hex, hcs, hget, hcurve, core.result.Result.Insts.CoreOpsTry.branch,
      core.option.Option.ok_or_else, algEC, KeyFormat.KeyFormat.PKCS8, I32.ofInt, IScalar.ofInt,
      IScalar.ofIntCore, he0, hs0, core.hint.must_use, he1]

/-- conditional: for an EC key on Curve25519, `export_key` returns `Ok` of the format `PKCS8`, the
key material of the blob without change, and the two parameter lists joined. In the Rust source
this branch neither checks nor wraps the key material. Hypotheses: as for
`export_key_err_no_curve` without `BlobErrSpecs`, with `get_tag_value comb EC_CURVE` returning
`EcCurve(CURVE_25519)` in place of `none`. -/
theorem export_key_ok_curve25519 (hclone : KeyParameterCloneSpec) (data : Slice Std.U8)
    (params : Slice KeyParam) (kb : sw_keyblob.KeyBlob)
    (hp : ParsesTo data params (ok (.Ok kb))) (comb : Slice KeyParam)
    (hcomb : CombinedOf kb comb)
    (hget : sw_keyblob.get_tag_value comb Tag.Tag.ALGORITHM = ok (some (algV algEC)))
    (hcurve : sw_keyblob.get_tag_value comb Tag.Tag.EC_CURVE = ok (some (curveV curve25519))) :
    ∃ c, sw_keyblob.export_key data params
        = ok (.Ok (KeyFormat.KeyFormat.PKCS8, kb.key_material, c)) ∧ c.val = comb.val := by
  obtain ⟨hidden, ⟨rots, hv, hr, hh, hd⟩, hn⟩ := hp
  subst hr hd
  obtain ⟨cs, hex, hcs⟩ := ek_comb hclone kb comb hcomb
  refine ⟨cs, ?_, by rw [← hcs]; simp [Vec.deref]⟩
  unfold sw_keyblob.export_key
  simp [lift, hh, hn, hex, hcs, hget, hcurve, core.result.Result.Insts.CoreOpsTry.branch,
    core.option.Option.ok_or_else, algEC, curve25519, KeyFormat.KeyFormat.PKCS8, I32.ofInt,
    IScalar.ofInt, IScalar.ofIntCore, curveV]

/-- conditional: for an EC key on a NIST curve whose wrapped content is at most `0xffff` bytes
long, `export_key` returns `Ok` of the format `PKCS8`, the PKCS#8 `PrivateKeyInfo` of the key
material (`pkcs8Wrap`, built with the algorithm identifier `alg` of the curve), and the two
parameter lists joined. `pkcs8_wrap_nist_key` is translated, so its outcome is derived, not
assumed. The success path of `pkcs8_wrap_nist_key` evaluates no opaque call, and no push on it
comes near the capacity bound. Hypotheses: as for `export_key_err_no_curve` without `BlobErrSpecs`,
with `get_tag_value comb EC_CURVE` returning `EcCurve(c)` in place of `none`, `alg` the identifier
of `c`, and the length of the content `pkcs8Body alg key` at most `0xffff`. -/
theorem export_key_ok_nist (hclone : KeyParameterCloneSpec) (data : Slice Std.U8)
    (params : Slice KeyParam) (kb : sw_keyblob.KeyBlob)
    (hp : ParsesTo data params (ok (.Ok kb))) (comb : Slice KeyParam)
    (hcomb : CombinedOf kb comb)
    (hget : sw_keyblob.get_tag_value comb Tag.Tag.ALGORITHM = ok (some (algV algEC)))
    (c : EcCurve.EcCurve)
    (hcurve : sw_keyblob.get_tag_value comb Tag.Tag.EC_CURVE = ok (some (curveV c)))
    (alg : Slice Std.U8) (hc : NistAlgId c alg)
    (hbody : (pkcs8Body (nums alg.val) (nums (Vec.deref kb.key_material).val)).length ≤ 0xffff) :
    ∃ w cs, sw_keyblob.export_key data params = ok (.Ok (KeyFormat.KeyFormat.PKCS8, w, cs)) ∧
      nums w.val = pkcs8Wrap (nums alg.val) (nums (Vec.deref kb.key_material).val) ∧
      cs.val = comb.val := by
  obtain ⟨hidden, ⟨rots, hv, hr, hh, hd⟩, hn⟩ := hp
  subst hr hd
  obtain ⟨cs, hex, hcs⟩ := ek_comb hclone kb comb hcomb
  obtain ⟨w, hw, hwv⟩ := pkcs8_wrap_nist_key_ok (Vec.deref kb.key_material) c alg hc hbody
  refine ⟨w, cs, ?_, hwv, by rw [← hcs]; simp [Vec.deref]⟩
  unfold sw_keyblob.export_key
  rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    (simp [I32.ofInt, IScalar.ofInt, IScalar.ofIntCore, EcCurve.EcCurve.P_224,
       EcCurve.EcCurve.P_256, EcCurve.EcCurve.P_384, EcCurve.EcCurve.P_521] at hw
     simp [lift, hh, hn, hex, hcs, hget, hcurve, core.result.Result.Insts.CoreOpsTry.branch,
       core.option.Option.ok_or_else, algEC, KeyFormat.KeyFormat.PKCS8, I32.ofInt, IScalar.ofInt,
       IScalar.ofIntCore, curveV, EcCurve.EcCurve.P_224, EcCurve.EcCurve.P_256,
       EcCurve.EcCurve.P_384, EcCurve.EcCurve.P_521, hw])

/-- conditional: for an EC key on a NIST curve and a key material longer than `0xffff` bytes,
`export_key` returns an error whose root cause is `INVALID_KEY_BLOB` (`pkcs8_wrap_nist_key` cannot
encode the length). Hypotheses: as for `export_key_ok_nist`, with `c` a `NistCurve` in place of
`alg` and the bound on the content, the key material longer than `0xffff` bytes, and
`BlobErrFmtSpecs`. -/
theorem export_key_err_nist_key_len (root : anyhow.Error → ErrRoot)
    (hspecs : BlobErrFmtSpecs root) (hclone : KeyParameterCloneSpec) (data : Slice Std.U8)
    (params : Slice KeyParam) (kb : sw_keyblob.KeyBlob)
    (hp : ParsesTo data params (ok (.Ok kb))) (comb : Slice KeyParam)
    (hcomb : CombinedOf kb comb)
    (hget : sw_keyblob.get_tag_value comb Tag.Tag.ALGORITHM = ok (some (algV algEC)))
    (c : EcCurve.EcCurve)
    (hcurve : sw_keyblob.get_tag_value comb Tag.Tag.EC_CURVE = ok (some (curveV c)))
    (hc : NistCurve c) (hkey : 0xffff < (Vec.deref kb.key_material).val.length) :
    ∃ e, sw_keyblob.export_key data params = ok (.Err e) ∧ IsBlobErr root e := by
  obtain ⟨hidden, ⟨rots, hv, hr, hh, hd⟩, hn⟩ := hp
  subst hr hd
  obtain ⟨cs, hex, hcs⟩ := ek_comb hclone kb comb hcomb
  obtain ⟨e, hw, hre⟩ := pkcs8_wrap_nist_key_err_key_len root hspecs (Vec.deref kb.key_material) c
    hc hkey
  refine ⟨e, ?_, hre⟩
  unfold sw_keyblob.export_key
  obtain ⟨alg, hc'⟩ := hc
  rcases hc' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    (simp [I32.ofInt, IScalar.ofInt, IScalar.ofIntCore, EcCurve.EcCurve.P_224,
       EcCurve.EcCurve.P_256, EcCurve.EcCurve.P_384, EcCurve.EcCurve.P_521] at hw
     simp [lift, hh, hn, hex, hcs, hget, hcurve, core.result.Result.Insts.CoreOpsTry.branch,
       core.option.Option.ok_or_else, algEC, KeyFormat.KeyFormat.PKCS8, I32.ofInt, IScalar.ofInt,
       IScalar.ofIntCore, curveV, EcCurve.EcCurve.P_224, EcCurve.EcCurve.P_256,
       EcCurve.EcCurve.P_384, EcCurve.EcCurve.P_521, hw,
       core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
       core.convert.FromSame.from])

/-- conditional: for an EC key on a NIST curve, a key material of at most `0xffff` bytes and a
wrapped content longer than `0xffff` bytes, `export_key` returns an error whose root cause is
`INVALID_KEY_BLOB`. Together with `export_key_ok_nist` and `export_key_err_nist_key_len` this
covers every outcome of `pkcs8_wrap_nist_key` on a NIST curve, under `BlobErrFmtSpecs`. Those
assumptions keep the opaque calls that build the error (`Error::new`, `format`, `context`) from
failing; without them an outer failure is possible on the two error paths. The success path
evaluates no opaque call: the generated body only pushes, extends, measures lengths and adds small
numbers, and no push comes near the capacity bound. Hypotheses: as for `export_key_ok_nist`, with
the key at most `0xffff` bytes, the content longer than `0xffff` bytes in place of the bound on it,
and `BlobErrFmtSpecs`. -/
theorem export_key_err_nist_body_len (root : anyhow.Error → ErrRoot)
    (hspecs : BlobErrFmtSpecs root) (hclone : KeyParameterCloneSpec) (data : Slice Std.U8)
    (params : Slice KeyParam) (kb : sw_keyblob.KeyBlob)
    (hp : ParsesTo data params (ok (.Ok kb))) (comb : Slice KeyParam)
    (hcomb : CombinedOf kb comb)
    (hget : sw_keyblob.get_tag_value comb Tag.Tag.ALGORITHM = ok (some (algV algEC)))
    (c : EcCurve.EcCurve)
    (hcurve : sw_keyblob.get_tag_value comb Tag.Tag.EC_CURVE = ok (some (curveV c)))
    (alg : Slice Std.U8) (hc : NistAlgId c alg)
    (hkey : (Vec.deref kb.key_material).val.length ≤ 0xffff)
    (hbody : 0xffff < (pkcs8Body (nums alg.val) (nums (Vec.deref kb.key_material).val)).length) :
    ∃ e, sw_keyblob.export_key data params = ok (.Err e) ∧ IsBlobErr root e := by
  obtain ⟨hidden, ⟨rots, hv, hr, hh, hd⟩, hn⟩ := hp
  subst hr hd
  obtain ⟨cs, hex, hcs⟩ := ek_comb hclone kb comb hcomb
  obtain ⟨e, hw, hre⟩ := pkcs8_wrap_nist_key_err_body_len root hspecs (Vec.deref kb.key_material) c
    alg hc hkey hbody
  refine ⟨e, ?_, hre⟩
  unfold sw_keyblob.export_key
  rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    (simp [I32.ofInt, IScalar.ofInt, IScalar.ofIntCore, EcCurve.EcCurve.P_224,
       EcCurve.EcCurve.P_256, EcCurve.EcCurve.P_384, EcCurve.EcCurve.P_521] at hw
     simp [lift, hh, hn, hex, hcs, hget, hcurve, core.result.Result.Insts.CoreOpsTry.branch,
       core.option.Option.ok_or_else, algEC, KeyFormat.KeyFormat.PKCS8, I32.ofInt, IScalar.ofInt,
       IScalar.ofIntCore, curveV, EcCurve.EcCurve.P_224, EcCurve.EcCurve.P_256,
       EcCurve.EcCurve.P_384, EcCurve.EcCurve.P_521, hw,
       core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
       core.convert.FromSame.from])

/-- Recover the parse and the actual tag lookups from the returned triple. NIST wrapping
specifies bytes constructed by this function, not whether an ASN.1 decoder accepts them. -/
theorem export_key_ok_of_result (hclone : KeyParameterCloneSpec) (data : Slice Std.U8)
    (params : Slice KeyParam) (fmt : KeyFormat.KeyFormat) (key : Vec Std.U8) (cs : Vec KeyParam)
    (h : sw_keyblob.export_key data params = ok (.Ok (fmt, key, cs))) :
    ∃ kb, ParsesTo data params (ok (.Ok kb)) ∧ CombinedOf kb (Vec.deref cs) ∧
      ((∃ a, sw_keyblob.get_tag_value (Vec.deref cs) Tag.Tag.ALGORITHM = ok (some (algV a)) ∧
        RawAlgorithm a ∧ fmt = KeyFormat.KeyFormat.RAW ∧ key = kb.key_material) ∨
       (sw_keyblob.get_tag_value (Vec.deref cs) Tag.Tag.ALGORITHM = ok (some (algV algEC)) ∧
        fmt = KeyFormat.KeyFormat.PKCS8 ∧ ∃ c,
        sw_keyblob.get_tag_value (Vec.deref cs) Tag.Tag.EC_CURVE = ok (some (curveV c)) ∧
        ((c = curve25519 ∧ key = kb.key_material) ∨
         (∃ alg, NistAlgId c alg ∧
           sw_keyblob.pkcs8_wrap_nist_key (Vec.deref kb.key_material) c = ok (.Ok key) ∧
           nums key.val = pkcs8Wrap (nums alg.val) (nums kb.key_material.val))))) := by
  have h0 := h
  clear h
  obtain ⟨kb, hp⟩ := ek_ok_parse data params _ h0
  obtain ⟨hidden, ⟨rots, hv, hr, hh, hd⟩, hn⟩ := hp
  have hp' : ParsesTo data params (ok (.Ok kb)) := ⟨_, ⟨rots, hv, hr, hh, hd⟩, hn⟩
  have hfit : CombinedFits kb := by
    by_contra hover
    have hover' : ¬ ((kb.hw_enforced.val).length + (Vec.deref kb.sw_enforced).val.length ≤
        Std.Usize.max) := by
      unfold CombinedFits at hover
      simpa [Vec.deref] using hover
    have hpanic : sw_keyblob.export_key data params = fail .panic := by
      subst hr hd
      unfold sw_keyblob.export_key
      simp [lift, hh, hn, core.result.Result.Insts.CoreOpsTry.branch,
        alloc.vec.Vec.extend_from_slice, hover']
    rw [hpanic] at h0
    simp at h0
  have hlt : (kb.hw_enforced.val ++ kb.sw_enforced.val).length ≤ Std.Usize.max := by
    unfold CombinedFits at hfit
    simpa using hfit
  obtain ⟨cs0, hex, hcs0⟩ := ek_comb hclone kb
    (Slice.from (kb.hw_enforced.val ++ kb.sw_enforced.val) hlt)
    (by unfold CombinedOf; simp)
  refine ⟨kb, hp', ?_⟩
  have hcomb : CombinedOf kb (Vec.deref cs0) := by
    rw [hcs0]; unfold CombinedOf; simp
  subst hr hd
  have h := h0
  unfold sw_keyblob.export_key at h
  simp only [lift, core.result.Result.Insts.CoreOpsTry.branch, arg_new_debug_eq, args_new_eq,
    bind_ok, hh, hn, hex] at h
  cases hg : sw_keyblob.get_tag_value (Vec.deref cs0) Tag.Tag.ALGORITHM with
  | vis i k => simp [hg] at h
  | div => simp [hg] at h
  | ret o =>
    cases o with
    | none =>
      simp only [hg, core.option.Option.ok_or_else,
        sw_keyblob.export_key.closure.Insts.CoreOpsFunctionFnOnceTupleError.call_once,
        core.hint.must_use, bind_ok, Std.bind_assoc, ite_self,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair] at h
      exact absurd h (by (repeat (apply bind_ne_ok; intro _)); simp)
    | some v =>
      cases v with
      | Algorithm a =>
        by_cases hRaw : RawAlgorithm a
        · obtain ⟨c, hc, hcv⟩ := export_key_ok_raw hclone data params kb hp' (Vec.deref cs0) hcomb
            a hg hRaw
          rw [hc] at h0
          simp only [ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl, rfl⟩ := h0
          have hd : Vec.deref c = Vec.deref cs0 := by
            apply Slice.ext; simp [Vec.deref, hcv]
          rw [hd]
          exact ⟨hcomb, Or.inl ⟨a, hg, hRaw, rfl, rfl⟩⟩
        · by_cases hEC : a = algEC
          · subst hEC
            cases hg2 : sw_keyblob.get_tag_value (Vec.deref cs0) Tag.Tag.EC_CURVE with
            | vis i k =>
              simp [hg, hg2, core.option.Option.ok_or_else, algEC, KeyFormat.KeyFormat.PKCS8,
                I32.ofInt, IScalar.ofInt, IScalar.ofIntCore] at h
            | div =>
              simp [hg, hg2, core.option.Option.ok_or_else, algEC, KeyFormat.KeyFormat.PKCS8,
                I32.ofInt, IScalar.ofInt, IScalar.ofIntCore] at h
            | ret o2 =>
              cases o2 with
              | none =>
                simp only [hg, algEC, I32.ofInt, IScalar.ofInt, IScalar.ofIntCore,
                  IScalarTy.I32_numBits_eq, Nat.reducePow, Int.reducePow, Int.reduceMod,
                  Int.reduceToNat, Fin.reduceFinMk, BitVec.reduceBitVecOfFin,
                  core.option.Option.ok_or_else, ite_self, core.hint.must_use, bind_ok, hg2,
                  sw_keyblob.export_key.closure_1.Insts.CoreOpsFunctionFnOnceTupleError.call_once,
                  Std.bind_assoc,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from, bind_tc_ok, uncurry_apply_pair,
                  KeyFormat.KeyFormat.PKCS8, Int.toNat_one, Fin.mk_one, Fin.isValue] at h
                exact absurd h (by (repeat (apply bind_ne_ok; intro _)); simp)
              | some cv =>
                cases cv with
                | EcCurve c =>
                  by_cases h25 : c = curve25519
                  · subst h25
                    obtain ⟨c', hc', hcv⟩ := export_key_ok_curve25519 hclone data params kb hp'
                      (Vec.deref cs0) hcomb hg hg2
                    rw [hc'] at h0
                    simp only [ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h0
                    obtain ⟨rfl, rfl, rfl⟩ := h0
                    have hd : Vec.deref c' = Vec.deref cs0 := by
                      apply Slice.ext; simp [Vec.deref, hcv]
                    rw [hd]
                    exact ⟨hcomb, Or.inr ⟨hg, rfl, curve25519, hg2, Or.inl ⟨rfl, rfl⟩⟩⟩
                  · by_cases hN : NistCurve c
                    · obtain ⟨alg, hc⟩ := hN
                      have hc0 := hc
                      rcases hc0 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
                      · simp only [hg, algEC, I32.ofInt, IScalar.ofInt, IScalar.ofIntCore,
                          IScalarTy.I32_numBits_eq, Nat.reducePow, Int.reducePow, Int.reduceMod,
                          Int.reduceToNat, Fin.reduceFinMk, BitVec.reduceBitVecOfFin,
                          core.option.Option.ok_or_else, ite_self, hg2, EcCurve.EcCurve.P_224,
                          EuclideanDomain.zero_mod, Int.toNat_zero, Fin.zero_eta, Fin.isValue,
                          EcCurve.EcCurve.P_256, Int.toNat_one, Fin.mk_one, EcCurve.EcCurve.P_384,
                          EcCurve.EcCurve.P_521, Std.bind_assoc, bind_ok, uncurry_apply_pair,
                          KeyFormat.KeyFormat.PKCS8] at h
                        obtain ⟨r3, hw, h'⟩ := bind_eq_ok_inv _ _ _ h
                        cases r3 with
                        | Err e =>
                          simp [from_residual_err] at h'
                        | Ok w =>
                          simp only [bind_ok, ok.injEq, core.result.Result.Ok.injEq,
                            Prod.mk.injEq] at h'
                          obtain ⟨hf, rfl, rfl⟩ := h'
                          have hwb : wrapBody alg (Vec.deref kb.key_material) = ok (.Ok w) := by
                            rw [← wrap_eq_body (Vec.deref kb.key_material) _ alg hc]
                            simpa [I32.ofInt, IScalar.ofInt, IScalar.ofIntCore,
                              EcCurve.EcCurve.P_224, EcCurve.EcCurve.P_256, EcCurve.EcCurve.P_384,
                              EcCurve.EcCurve.P_521] using hw
                          have hw' := (wrap_eq_body (Vec.deref kb.key_material) _ alg hc).trans hwb
                          have hbody := wrap_body_ok_inv alg _ (nist_alg_len _ alg hc) w hwb
                          obtain ⟨out0, hout0, hnum⟩ :=
                            pkcs8_wrap_nist_key_ok (Vec.deref kb.key_material) _ alg hc hbody
                          rw [hw'] at hout0
                          simp only [ok.injEq, core.result.Result.Ok.injEq] at hout0
                          subst hout0
                          refine ⟨hcomb, Or.inr ⟨hg, ?_, _, hg2, Or.inr ⟨alg, hc, hw', ?_⟩⟩⟩
                          · simpa [KeyFormat.KeyFormat.PKCS8, I32.ofInt, IScalar.ofInt,
                              IScalar.ofIntCore] using hf.symm
                          · simpa [Vec.deref] using hnum
                    · simp only [hg, algEC, I32.ofInt, IScalar.ofInt, IScalar.ofIntCore,
                        IScalarTy.I32_numBits_eq, Nat.reducePow, Int.reducePow, Int.reduceMod,
                        Int.reduceToNat, Fin.reduceFinMk, BitVec.reduceBitVecOfFin,
                        core.option.Option.ok_or_else, ite_self, hg2, Std.bind_assoc, bind_ok,
                        uncurry_apply_pair, KeyFormat.KeyFormat.PKCS8, Int.toNat_one, Fin.mk_one,
                        Fin.isValue] at h
                      have n0 : c ≠ 0#i32 :=
                        fun h => hN ⟨_, Or.inl ⟨by simp [h, EcCurve.EcCurve.P_224], rfl⟩⟩
                      have n1 : c ≠ 1#i32 :=
                        fun h => hN ⟨_, Or.inr (Or.inl ⟨by simp [h, EcCurve.EcCurve.P_256], rfl⟩)⟩
                      have n2 : c ≠ 2#i32 := fun h =>
                        hN ⟨_, Or.inr (Or.inr (Or.inl ⟨by simp [h, EcCurve.EcCurve.P_384], rfl⟩))⟩
                      have n3 : c ≠ 3#i32 := fun h =>
                        hN ⟨_, Or.inr (Or.inr (Or.inr ⟨by simp [h, EcCurve.EcCurve.P_521], rfl⟩))⟩
                      split at h <;> first
                        | exact absurd rfl h25
                        | exact absurd rfl n0 | exact absurd rfl n1 | exact absurd rfl n2
                        | exact absurd rfl n3
                        | (exfalso; revert h
                           simp only [core.hint.must_use, bind_ok, imp_false]
                           intro h
                           exact absurd h (by (repeat (apply bind_ne_ok; intro _)); simp))
                | _ =>
                  simp only [hg, algEC, I32.ofInt, IScalar.ofInt, IScalar.ofIntCore,
                    IScalarTy.I32_numBits_eq, Nat.reducePow, Int.reducePow, Int.reduceMod,
                    Int.reduceToNat, Fin.reduceFinMk, BitVec.reduceBitVecOfFin,
                    core.option.Option.ok_or_else, ite_self, core.hint.must_use, bind_ok, hg2,
                    Std.bind_assoc, uncurry_apply_pair, KeyFormat.KeyFormat.PKCS8, Int.toNat_one,
                    Fin.mk_one, Fin.isValue] at h
                  all_goals exact absurd h (by (repeat (apply bind_ne_ok; intro _)); simp)
          · have n32 : a ≠ 32#i32 := fun h => hRaw (Or.inl h)
            have n33 : a ≠ 33#i32 := fun h => hRaw (Or.inr (Or.inl h))
            have n128 : a ≠ 128#i32 := fun h => hRaw (Or.inr (Or.inr h))
            have n3 : a ≠ 3#i32 := hEC
            simp only [hg, core.option.Option.ok_or_else, ite_self, Std.bind_assoc, bind_ok,
              uncurry_apply_pair] at h
            split at h <;> first
              | exact absurd (Or.inl rfl) hRaw | exact absurd (Or.inr (Or.inl rfl)) hRaw
              | exact absurd (Or.inr (Or.inr rfl)) hRaw | exact absurd rfl hEC
              | (exfalso; revert h
                 simp only [KeyFormat.KeyFormat.PKCS8, I32.ofInt, IScalar.ofInt, IScalar.ofIntCore,
                   IScalarTy.I32_numBits_eq, Nat.reducePow, Int.reducePow, Int.reduceMod,
                   Int.toNat_one, Fin.mk_one, Fin.isValue, BitVec.reduceBitVecOfFin,
                   IScalar.mk.injEq, BitVec.reduceEq, imp_self, core.hint.must_use, bind_ok,
                   imp_false]
                 intro h
                 exact absurd h (by (repeat (apply bind_ne_ok; intro _)); simp))
      | _ =>
        simp only [hg, core.option.Option.ok_or_else, ite_self, core.hint.must_use, bind_ok,
          Std.bind_assoc, uncurry_apply_pair] at h
        all_goals exact absurd h (by (repeat (apply bind_ne_ok; intro _)); simp)

end Keystore2Verify.SwKeyblob

namespace keystore2.sw_keyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.SwKeyblob Keystore2Verify.StepAdapters
open Keystore2Verify.SpecStyle
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open alloc.vec

private theorem parsesTo_unique {data : Slice Std.U8} {params : Slice KeyParam}
    {r1 r2 : Result (core.result.Result KeyBlob anyhow.Error)}
    (h1 : ParsesTo data params r1) (h2 : ParsesTo data params r2) : r1 = r2 := by
  obtain ⟨h1', ⟨rots1, hv1, hr1, hh1, hd1⟩, hn1⟩ := h1
  obtain ⟨h2', ⟨rots2, hv2, hr2, hh2, hd2⟩, hn2⟩ := h2
  subst hr1 hd1 hr2 hd2
  rw [hh1] at hh2
  have hv := Result.ok_injective hh2
  subst hv
  rw [← hn1, hn2]

private theorem ok_or_else_some {T E F : Type} (inst : core.ops.function.FnOnce F Unit E)
    (v : T) (f : F) : core.option.Option.ok_or_else inst (some v) f = ok (.Ok v) := by
  unfold core.option.Option.ok_or_else
  simp only [Std.bind_ok]
  change (if true = true then ok (core.result.Result.Ok v) else ok (core.result.Result.Ok v)) = _
  simp only [↓reduceIte]

private theorem ok_or_else_none {T E F : Type} (inst : core.ops.function.FnOnce F Unit E)
    (f : F) :
    core.option.Option.ok_or_else (T := T) inst none f =
      (do let t ← inst.call_once f (); ok (.Err t)) := by
  unfold core.option.Option.ok_or_else
  simp only [Std.bind_assoc, Std.bind_ok]
  rfl

private theorem bloberr_debug_step {T P_out : Type} {N : Std.Usize}
    (root : anyhow.Error → ErrRoot) (h_specs : BlobErrFmtSpecs root)
    (dbg : core.fmt.Debug T) (x : T) (pieces : Std.Array Std.U8 N)
    {P : core.result.Result P_out anyhow.Error → Prop}
    (hP : ∀ e, IsBlobErr root e → P (.Err e)) :
    (do
      let e ← anyhow.error.Error.new error.Error.Insts.CoreErrorError
        (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
      let a ← core.fmt.rt.Argument.new_debug dbg x
      let a1 ← core.fmt.Arguments.new pieces (Array.make 1#usize [ a ])
      let s ← alloc.fmt.format a1
      let s1 ← core.hint.must_use s
      let e1 ← anyhow.error.Error.context alloc.string.String.Insts.CoreFmtDisplay e s1
      ok (core.result.Result.Err e1)) ⦃ P ⦄ := by
  obtain ⟨h_new, h_ctx, h_fmt⟩ := h_specs
  obtain ⟨e_new, he_new, hr0⟩ := h_new (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
  step with of_eq_ok he_new as ⟨e, he_eq⟩
  step*
  obtain ⟨e_ctx, he_ctx, hr1⟩ := h_ctx e s1
  step with of_eq_ok he_ctx as ⟨e1, he1_eq⟩
  apply hP e1
  unfold IsBlobErr
  rw [he1_eq, hr1, he_eq, hr0]

/-- **Spec theorem for `keystore2::sw_keyblob::export_key`**

Extracts key material and combined key characteristics (`hw_enforced ++ sw_enforced`) from a
legacy software keyblob. Relies on `BlobErrSpecs`, `KeyParameterCloneSpec`, returning
`hidden_params` + `KeyBlob::new_from_serialized` (`h_parse`), vector capacity (`h_fits`), and
returning opaque `sw_keyblob::get_tag_value` lookups (`h_alg`, `h_curve`):
- propagates `KeyBlob::new_from_serialized` errors unchanged;
- returns `INVALID_KEY_BLOB` if `ALGORITHM` is missing, unknown, or `RSA`;
- returns `Ok (RAW, key_material, combined)` for `AES`, `TRIPLE_DES`, and `HMAC`;
- for `EC`, returns `INVALID_KEY_BLOB` if `EC_CURVE` is missing or unknown,
  `Ok (PKCS8, key_material, combined)` for `CURVE_25519`, and wraps NIST curves via
  `pkcs8_wrap_nist_key` (returning `Ok (PKCS8, pkcs8Wrap, combined)` when the body fits in
  `0xffff` bytes and `INVALID_KEY_BLOB` otherwise).
Intent: sw_keyblob.rs:55-110. -/
@[step]
theorem export_key_spec (data : Slice Std.U8) (params : Slice KeyParam)
    (root : anyhow.Error → ErrRoot)
    (h_specs : BlobErrSpecs root)
    (h_clone : KeyParameterCloneSpec)
    (h_parse : ∃ r_kb, ParsesTo data params (ok r_kb))
    (h_fits : ∀ kb, ParsesTo data params (ok (.Ok kb)) → CombinedFits kb)
    (h_alg : ∀ kb comb, ParsesTo data params (ok (.Ok kb)) → CombinedOf kb comb →
      ∃ o_alg, get_tag_value comb Tag.Tag.ALGORITHM = ok o_alg)
    (h_curve : ∀ kb comb, ParsesTo data params (ok (.Ok kb)) → CombinedOf kb comb →
      get_tag_value comb Tag.Tag.ALGORITHM = ok (some (algV algEC)) →
      ∃ o_curve, get_tag_value comb Tag.Tag.EC_CURVE = ok o_curve) :
    export_key data params
      ⦃ (result : core.result.Result
          (KeyFormat.KeyFormat × alloc.vec.Vec Std.U8 × alloc.vec.Vec KeyParam)
          anyhow.Error) =>
        (∀ e, ParsesTo data params (ok (.Err e)) → result = .Err e) ∧
        (∀ kb comb, ParsesTo data params (ok (.Ok kb)) → CombinedOf kb comb →
          (get_tag_value comb Tag.Tag.ALGORITHM = ok none →
            ∃ e, result = .Err e ∧ IsBlobErr root e) ∧
          (∀ v, get_tag_value comb Tag.Tag.ALGORITHM = ok (some v) → ¬ KnownAlgorithm v →
            ∃ e, result = .Err e ∧ IsBlobErr root e) ∧
          (get_tag_value comb Tag.Tag.ALGORITHM = ok (some (algV algRSA)) →
            ∃ e, result = .Err e ∧ IsBlobErr root e) ∧
          (∀ a, get_tag_value comb Tag.Tag.ALGORITHM = ok (some (algV a)) → RawAlgorithm a →
            ∃ cs, result = .Ok (KeyFormat.KeyFormat.RAW, kb.key_material, cs) ∧
              cs.val = comb.val) ∧
          (get_tag_value comb Tag.Tag.ALGORITHM = ok (some (algV algEC)) →
            (get_tag_value comb Tag.Tag.EC_CURVE = ok none →
              ∃ e, result = .Err e ∧ IsBlobErr root e) ∧
            (∀ cv, get_tag_value comb Tag.Tag.EC_CURVE = ok (some cv) → ¬ KnownCurve cv →
              ∃ e, result = .Err e ∧ IsBlobErr root e) ∧
            (get_tag_value comb Tag.Tag.EC_CURVE = ok (some (curveV curve25519)) →
              ∃ cs, result = .Ok (KeyFormat.KeyFormat.PKCS8, kb.key_material, cs) ∧
                cs.val = comb.val) ∧
            (∀ c alg, get_tag_value comb Tag.Tag.EC_CURVE = ok (some (curveV c)) →
              NistAlgId c alg →
              ((pkcs8Body (nums alg.val) (nums kb.key_material.val)).length ≤ 0xffff →
                ∃ w cs, result = .Ok (KeyFormat.KeyFormat.PKCS8, w, cs) ∧
                  nums w.val = pkcs8Wrap (nums alg.val) (nums kb.key_material.val) ∧
                  cs.val = comb.val) ∧
              (0xffff < (pkcs8Body (nums alg.val) (nums kb.key_material.val)).length →
                ∃ e, result = .Err e ∧ IsBlobErr root e)))) ⦄ := by
  let ExportRes :=
    core.result.Result (KeyFormat.KeyFormat × Vec Std.U8 × Vec KeyParam) anyhow.Error
  let Post (result : ExportRes) : Prop :=
    (∀ e, ParsesTo data params (ok (.Err e)) → result = .Err e) ∧
    (∀ kb comb, ParsesTo data params (ok (.Ok kb)) → CombinedOf kb comb →
      (get_tag_value comb Tag.Tag.ALGORITHM = ok none →
        ∃ e, result = .Err e ∧ IsBlobErr root e) ∧
      (∀ v, get_tag_value comb Tag.Tag.ALGORITHM = ok (some v) → ¬ KnownAlgorithm v →
        ∃ e, result = .Err e ∧ IsBlobErr root e) ∧
      (get_tag_value comb Tag.Tag.ALGORITHM = ok (some (algV algRSA)) →
        ∃ e, result = .Err e ∧ IsBlobErr root e) ∧
      (∀ a, get_tag_value comb Tag.Tag.ALGORITHM = ok (some (algV a)) → RawAlgorithm a →
        ∃ cs, result = .Ok (KeyFormat.KeyFormat.RAW, kb.key_material, cs) ∧
          cs.val = comb.val) ∧
      (get_tag_value comb Tag.Tag.ALGORITHM = ok (some (algV algEC)) →
        (get_tag_value comb Tag.Tag.EC_CURVE = ok none →
          ∃ e, result = .Err e ∧ IsBlobErr root e) ∧
        (∀ cv, get_tag_value comb Tag.Tag.EC_CURVE = ok (some cv) → ¬ KnownCurve cv →
          ∃ e, result = .Err e ∧ IsBlobErr root e) ∧
        (get_tag_value comb Tag.Tag.EC_CURVE = ok (some (curveV curve25519)) →
          ∃ cs, result = .Ok (KeyFormat.KeyFormat.PKCS8, kb.key_material, cs) ∧
            cs.val = comb.val) ∧
        (∀ c alg, get_tag_value comb Tag.Tag.EC_CURVE = ok (some (curveV c)) →
          NistAlgId c alg →
          ((pkcs8Body (nums alg.val) (nums kb.key_material.val)).length ≤ 0xffff →
            ∃ w cs, result = .Ok (KeyFormat.KeyFormat.PKCS8, w, cs) ∧
              nums w.val = pkcs8Wrap (nums alg.val) (nums kb.key_material.val) ∧
              cs.val = comb.val) ∧
          (0xffff < (pkcs8Body (nums alg.val) (nums kb.key_material.val)).length →
            ∃ e, result = .Err e ∧ IsBlobErr root e))))
  change export_key data params ⦃ Post ⦄
  obtain ⟨r_kb, hp_all⟩ := h_parse
  obtain ⟨hidden, ⟨rots, hv, hrots, hhid, hhid_eq⟩, hnfs⟩ := hp_all
  have hp_this : ParsesTo data params (ok r_kb) :=
    ⟨hidden, ⟨rots, hv, hrots, hhid, hhid_eq⟩, hnfs⟩
  subst hrots hhid_eq
  unfold export_key
  step as ⟨s_rot, hs_rot⟩
  subst hs_rot
  step with of_eq_ok hhid as ⟨hv', hhv_eq⟩
  subst hhv_eq
  step with of_eq_ok hnfs as ⟨r, hr_eq⟩
  subst hr_eq
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    refine ⟨fun e' he' => ?_, fun kb _ hkb _ => ?_⟩
    · have hu := parsesTo_unique hp_this he'
      have h1 := Result.ok_injective hu
      injection h1 with h2
      rw [h2]
    · have hu := parsesTo_unique hp_this hkb
      cases Result.ok_injective hu
  | Ok kb =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    have hfit := h_fits kb hp_this
    have hlt : (kb.hw_enforced.val ++ kb.sw_enforced.val).length ≤ Std.Usize.max := by
      unfold CombinedFits at hfit
      simpa only [List.length_append, alloc.vec.Vec.length] using hfit
    let comb0 : Slice KeyParam := Slice.from (kb.hw_enforced.val ++ kb.sw_enforced.val) hlt
    have hcomb0 : CombinedOf kb comb0 := by
      unfold CombinedOf; simp only [comb0, Slice.from_val]
    obtain ⟨cs0, hex, hcs0⟩ := ek_comb h_clone kb comb0 hcomb0
    step with of_eq_ok hex as ⟨hw_enf, hhw_eq⟩
    subst hhw_eq
    rw [hcs0]
    obtain ⟨o_alg, halg⟩ := h_alg kb comb0 hp_this hcomb0
    step with of_eq_ok halg as ⟨o, ho_eq⟩
    subst ho_eq
    have huniq_kb : ∀ kb' comb', ParsesTo data params (ok (.Ok kb')) → CombinedOf kb' comb' →
        kb' = kb ∧ comb' = comb0 := by
      intro kb' comb' hkb' hcomb'
      have hu := Result.ok_injective (parsesTo_unique hp_this hkb')
      injection hu with hkeq
      subst hkeq
      exact ⟨rfl, Slice.ext _ _ (hcomb'.trans hcomb0.symm)⟩
    have herr_post : ∀ (e : anyhow.Error),
        ∀ e', ParsesTo data params (ok (.Err e')) →
          (core.result.Result.Err e : ExportRes) = .Err e' := by
      intro e e' he'
      cases Result.ok_injective (parsesTo_unique hp_this he')
    cases o with
    | none =>
      rw [ok_or_else_none]
      simp only [export_key.closure.Insts.CoreOpsFunctionFnOnceTupleError.call_once,
        Std.bind_assoc]
      obtain ⟨⟨h_new, h_ctx, h_fmt⟩, h_str⟩ := h_specs
      obtain ⟨e_new, he_new, hr0⟩ := h_new (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
      step with of_eq_ok he_new as ⟨e, he_eq⟩
      step
      step
      step as ⟨s_msg, _⟩
      obtain ⟨e_ctx, he_ctx, hr1⟩ := h_ctx e s_msg
      step with of_eq_ok he_ctx as ⟨e1, he1_eq⟩
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
      have hblob : IsBlobErr root e1 := by unfold IsBlobErr; rw [he1_eq, hr1, he_eq, hr0]
      refine ⟨herr_post e1, fun kb' comb' hkb' hcomb' => ?_⟩
      obtain ⟨rfl, rfl⟩ := huniq_kb kb' comb' hkb' hcomb'
      refine ⟨fun _ => ⟨e1, rfl, hblob⟩, fun _ hv _ => ?_, fun hrsa => ?_,
        fun _ hraw _ => ?_, fun hec => ?_⟩
      · rw [halg] at hv; cases Result.ok_injective hv
      · rw [halg] at hrsa; cases Result.ok_injective hrsa
      · rw [halg] at hraw; cases Result.ok_injective hraw
      · rw [halg] at hec; cases Result.ok_injective hec
    | some val1 =>
      step with of_eq_ok (ok_or_else_some _ val1 ()) as ⟨r1, hr1_eq⟩
      subst hr1_eq
      simp only [Std.bind_ok]
      have h_bad_alg : ¬ KnownAlgorithm val1 → ∀ e, IsBlobErr root e → Post (.Err e) := by
        intro hnk e hblob
        refine ⟨herr_post e, fun kb' comb' hkb' hcomb' => ?_⟩
        obtain ⟨rfl, rfl⟩ := huniq_kb kb' comb' hkb' hcomb'
        refine ⟨fun hnone => ?_, fun _ _ _ => ⟨e, rfl, hblob⟩, fun hrsa => ?_,
          fun a hraw ha => ?_, fun hec => ?_⟩
        · rw [halg] at hnone; cases Result.ok_injective hnone
        · rw [halg] at hrsa
          have h1 := Result.ok_injective hrsa; injection h1 with h2
          exact absurd ⟨algRSA, h2, Or.inr (Or.inl rfl)⟩ hnk
        · rw [halg] at hraw
          have h1 := Result.ok_injective hraw; injection h1 with h2
          exact absurd ⟨a, h2, Or.inl ha⟩ hnk
        · rw [halg] at hec
          have h1 := Result.ok_injective hec; injection h1 with h2
          exact absurd ⟨algEC, h2, Or.inr (Or.inr rfl)⟩ hnk
      have h_raw_post : ∀ a, val1 = algV a → RawAlgorithm a →
          Post (.Ok (KeyFormat.KeyFormat.RAW, kb.key_material, hw_enf)) := by
        intro a hva hraw
        refine ⟨fun e' he' => (by cases Result.ok_injective (parsesTo_unique hp_this he')),
          fun kb' comb' hkb' hcomb' => ?_⟩
        obtain ⟨rfl, rfl⟩ := huniq_kb kb' comb' hkb' hcomb'
        refine ⟨fun hnone => ?_, fun v hv hnk => ?_, fun hrsa => ?_,
          fun _ _ _ => ⟨hw_enf, rfl, by rw [← hcs0]; simp only [Vec.deref, Slice.from_val]⟩,
          fun hec => ?_⟩
        · rw [halg] at hnone; cases Result.ok_injective hnone
        · rw [halg] at hv
          have h1 := Result.ok_injective hv; injection h1 with h2
          exact absurd ⟨a, h2.symm.trans hva, Or.inl hraw⟩ hnk
        · rw [halg] at hrsa
          have h1 := Result.ok_injective hrsa; injection h1 with h2
          rw [hva] at h2; injection h2 with ha_eq
          exfalso
          rcases hraw with rfl | rfl | rfl <;>
            (simp only [algAES, algTripleDes, algHMAC, algRSA] at ha_eq; revert ha_eq; decide)
        · rw [halg] at hec
          have h1 := Result.ok_injective hec; injection h1 with h2
          rw [hva] at h2; injection h2 with ha_eq
          exfalso
          rcases hraw with rfl | rfl | rfl <;>
            (simp only [algAES, algTripleDes, algHMAC, algEC] at ha_eq; revert ha_eq; decide)
      cases val1 with
      | Algorithm a =>
        dsimp only
        by_cases hRaw : RawAlgorithm a
        · rcases hRaw with rfl | rfl | rfl <;>
          · simp only [algAES, algTripleDes, algHMAC, KeyFormat.KeyFormat.RAW, I32.ofInt,
              IScalar.ofInt, IScalar.ofIntCore, IScalarTy.I32_numBits_eq, Nat.reducePow,
              Int.reducePow, Int.reduceMod, Int.reduceToNat, Fin.reduceFinMk,
              BitVec.reduceBitVecOfFin, WP.spec_ok]
            simpa only [KeyFormat.KeyFormat.RAW, I32.ofInt, IScalar.ofInt, IScalar.ofIntCore,
              IScalarTy.I32_numBits_eq, Nat.reducePow, Int.reducePow, Int.reduceMod,
              Int.reduceToNat, Fin.reduceFinMk, BitVec.reduceBitVecOfFin] using
              h_raw_post _ rfl (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
                exact Or.inr (Or.inr rfl))
        · by_cases hRSA : a = algRSA
          · subst hRSA
            simp only [algRSA, KeyFormat.KeyFormat.PKCS8, I32.ofInt, IScalar.ofInt,
              IScalar.ofIntCore, IScalarTy.I32_numBits_eq, Nat.reducePow, Int.reducePow,
              Int.reduceMod, Int.reduceToNat, Fin.reduceFinMk, BitVec.reduceBitVecOfFin]
            split
            · rename_i h13
              exact absurd h13 (by decide)
            · obtain ⟨⟨h_new, h_ctx, h_fmt⟩, _⟩ := h_specs
              obtain ⟨e_new, he_new, hr0⟩ :=
                h_new (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
              step with of_eq_ok he_new as ⟨e, he_eq⟩
              step*
              obtain ⟨e_ctx, he_ctx, hr1⟩ := h_ctx e s5
              step with of_eq_ok he_ctx as ⟨e1, he1_eq⟩
              have hblob : IsBlobErr root e1 := by unfold IsBlobErr; rw [he1_eq, hr1, he_eq, hr0]
              refine ⟨herr_post e1, fun kb' comb' hkb' hcomb' => ?_⟩
              obtain ⟨rfl, rfl⟩ := huniq_kb kb' comb' hkb' hcomb'
              refine ⟨fun hnone => ?_, fun v hv hnk => ?_, fun _ => ⟨e1, rfl, hblob⟩,
                fun a' hraw ha' => ?_, fun hec => ?_⟩
              · rw [halg] at hnone; cases Result.ok_injective hnone
              · rw [halg] at hv
                have h1 := Result.ok_injective hv; injection h1 with h2
                exact absurd ⟨algRSA, h2.symm, Or.inr (Or.inl rfl)⟩ hnk
              · rw [halg] at hraw
                have h1 := Result.ok_injective hraw; injection h1 with h2
                injection h2 with ha_eq
                exfalso
                rcases ha' with rfl | rfl | rfl <;>
                  (simp only [algAES, algTripleDes, algHMAC, algRSA] at ha_eq
                   revert ha_eq; decide)
              · rw [halg] at hec
                have h1 := Result.ok_injective hec; injection h1 with h2
                injection h2 with ha_eq
                exfalso
                simp only [algRSA, algEC] at ha_eq; revert ha_eq; decide
          · by_cases hEC : a = algEC
            · subst hEC
              simp only [algEC, KeyFormat.KeyFormat.PKCS8, I32.ofInt, IScalar.ofInt,
                IScalar.ofIntCore, IScalarTy.I32_numBits_eq, Nat.reducePow, Int.reducePow,
                Int.reduceMod, Int.reduceToNat, Fin.reduceFinMk, BitVec.reduceBitVecOfFin]
              obtain ⟨o_curve, hcurve⟩ := h_curve kb comb0 hp_this hcomb0 halg
              step with of_eq_ok hcurve as ⟨o1, ho1_eq⟩
              subst ho1_eq
              have h_ec_base : ∀ (res : ExportRes),
                  (∀ e', ParsesTo data params (ok (.Err e')) → res = .Err e') →
                  (∀ kb' comb', ParsesTo data params (ok (.Ok kb')) → CombinedOf kb' comb' →
                    (get_tag_value comb' Tag.Tag.ALGORITHM = ok (some (algV algEC)) →
                      (get_tag_value comb' Tag.Tag.EC_CURVE = ok none →
                        ∃ e, res = .Err e ∧ IsBlobErr root e) ∧
                      (∀ cv, get_tag_value comb' Tag.Tag.EC_CURVE = ok (some cv) →
                        ¬ KnownCurve cv → ∃ e, res = .Err e ∧ IsBlobErr root e) ∧
                      (get_tag_value comb' Tag.Tag.EC_CURVE = ok (some (curveV curve25519)) →
                        ∃ cs, res = .Ok (KeyFormat.KeyFormat.PKCS8, kb'.key_material, cs) ∧
                          cs.val = comb'.val) ∧
                      (∀ c alg, get_tag_value comb' Tag.Tag.EC_CURVE = ok (some (curveV c)) →
                        NistAlgId c alg →
                        ((pkcs8Body (nums alg.val) (nums kb'.key_material.val)).length ≤ 0xffff →
                          ∃ w cs, res = .Ok (KeyFormat.KeyFormat.PKCS8, w, cs) ∧
                            nums w.val = pkcs8Wrap (nums alg.val) (nums kb'.key_material.val) ∧
                            cs.val = comb'.val) ∧
                        (0xffff < (pkcs8Body (nums alg.val) (nums kb'.key_material.val)).length →
                          ∃ e, res = .Err e ∧ IsBlobErr root e)))) →
                  Post res := by
                intro res hres_err hres_ec
                refine ⟨hres_err, fun kb' comb' hkb' hcomb' => ?_⟩
                obtain ⟨rfl, rfl⟩ := huniq_kb kb' comb' hkb' hcomb'
                refine ⟨fun hnone => ?_, fun v hv hnk => ?_, fun hrsa => ?_,
                  fun a' hraw ha' => ?_, hres_ec _ _ hkb' hcomb'⟩
                · rw [halg] at hnone; cases Result.ok_injective hnone
                · rw [halg] at hv
                  have h1 := Result.ok_injective hv; injection h1 with h2
                  exact absurd ⟨algEC, h2.symm, Or.inr (Or.inr rfl)⟩ hnk
                · rw [halg] at hrsa
                  have h1 := Result.ok_injective hrsa; injection h1 with h2
                  injection h2 with ha_eq
                  exfalso
                  simp only [algEC, algRSA] at ha_eq; revert ha_eq; decide
                · rw [halg] at hraw
                  have h1 := Result.ok_injective hraw; injection h1 with h2
                  injection h2 with ha_eq
                  exfalso
                  rcases ha' with rfl | rfl | rfl <;>
                    (simp only [algAES, algTripleDes, algHMAC, algEC] at ha_eq
                     revert ha_eq; decide)
              cases o1 with
              | none =>
                rw [ok_or_else_none]
                simp only [export_key.closure_1.Insts.CoreOpsFunctionFnOnceTupleError.call_once,
                  Std.bind_assoc]
                obtain ⟨⟨h_new, h_ctx, h_fmt⟩, h_str⟩ := h_specs
                obtain ⟨e_new, he_new, hr0⟩ :=
                  h_new (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
                step with of_eq_ok he_new as ⟨e, he_eq⟩
                step
                step
                step as ⟨s_msg, _⟩
                obtain ⟨e_ctx, he_ctx, hr1⟩ := h_ctx e s_msg
                step with of_eq_ok he_ctx as ⟨e1, he1_eq⟩
                simp only [
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
                have hblob : IsBlobErr root e1 := by
                  unfold IsBlobErr; rw [he1_eq, hr1, he_eq, hr0]
                refine h_ec_base (.Err e1) (herr_post e1) (fun kb' comb' hkb' hcomb' _ => ?_)
                obtain ⟨rfl, rfl⟩ := huniq_kb kb' comb' hkb' hcomb'
                refine ⟨fun _ => ⟨e1, rfl, hblob⟩, fun _ hc _ => ?_, fun hc25 => ?_,
                  fun _ _ hc _ => ?_⟩
                · rw [hcurve] at hc; cases Result.ok_injective hc
                · rw [hcurve] at hc25; cases Result.ok_injective hc25
                · rw [hcurve] at hc; cases Result.ok_injective hc
              | some val2 =>
                step with of_eq_ok (ok_or_else_some _ val2 ()) as ⟨r2, hr2_eq⟩
                subst hr2_eq
                simp only [Std.bind_ok]
                have h_bad_curve : ¬ KnownCurve val2 → ∀ e, IsBlobErr root e → Post (.Err e) := by
                  intro hnkc e hblob
                  refine h_ec_base (.Err e) (herr_post e) (fun kb' comb' hkb' hcomb' _ => ?_)
                  obtain ⟨rfl, rfl⟩ := huniq_kb kb' comb' hkb' hcomb'
                  refine ⟨fun hnone => ?_, fun _ _ _ => ⟨e, rfl, hblob⟩, fun hc25 => ?_,
                    fun c alg hc hna => ?_⟩
                  · rw [hcurve] at hnone; cases Result.ok_injective hnone
                  · rw [hcurve] at hc25
                    have h1' := Result.ok_injective hc25; injection h1' with h2'
                    exact absurd ⟨curve25519, h2', Or.inl rfl⟩ hnkc
                  · rw [hcurve] at hc
                    have h1' := Result.ok_injective hc; injection h1' with h2'
                    exact absurd ⟨c, h2', Or.inr ⟨alg, hna⟩⟩ hnkc
                cases val2 with
                | EcCurve ec =>
                  dsimp only
                  by_cases h25 : ec = curve25519
                  · subst h25
                    simp only [curve25519, I32.ofInt, IScalar.ofInt,
                      IScalar.ofIntCore, IScalarTy.I32_numBits_eq, Nat.reducePow, Int.reducePow,
                      Int.reduceMod, Int.reduceToNat, Fin.reduceFinMk, BitVec.reduceBitVecOfFin,
                      WP.spec_ok]
                    simpa only [KeyFormat.KeyFormat.PKCS8, I32.ofInt, IScalar.ofInt,
                      IScalar.ofIntCore, IScalarTy.I32_numBits_eq, Nat.reducePow, Int.reducePow,
                      Int.reduceMod, Int.reduceToNat, Fin.reduceFinMk,
                      BitVec.reduceBitVecOfFin] using
                      h_ec_base (.Ok (KeyFormat.KeyFormat.PKCS8, kb.key_material, hw_enf))
                        (fun e' he' => (by cases Result.ok_injective (parsesTo_unique hp_this he')))
                        (fun kb' comb' hkb' hcomb' _ => by
                          obtain ⟨rfl, rfl⟩ := huniq_kb kb' comb' hkb' hcomb'
                          refine ⟨fun hnone => ?_, fun cv hcv hnkc => ?_,
                            fun _ => ⟨hw_enf, rfl,
                              by rw [← hcs0]; simp only [Vec.deref, Slice.from_val]⟩,
                            fun c alg hc hna => ?_⟩
                          · rw [hcurve] at hnone; cases Result.ok_injective hnone
                          · rw [hcurve] at hcv
                            have h1 := Result.ok_injective hcv; injection h1 with h2
                            exact absurd ⟨curve25519, h2.symm, Or.inl rfl⟩ hnkc
                          · rw [hcurve] at hc
                            have h1 := Result.ok_injective hc; injection h1 with h2
                            injection h2 with hc_eq
                            exfalso
                            rcases hna with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                              (simp only [curve25519, EcCurve.EcCurve.P_224, EcCurve.EcCurve.P_256,
                                EcCurve.EcCurve.P_384, EcCurve.EcCurve.P_521] at hc_eq
                               revert hc_eq; decide))
                  · by_cases hN : NistCurve ec
                    · obtain ⟨alg0, halg0⟩ := hN
                      have hkm_deref : (Vec.deref kb.key_material).val = kb.key_material.val := by
                        simp only [Vec.deref, Slice.from_val]
                      have halg_u : ∀ alg', NistAlgId ec alg' → alg' = alg0 := by
                        intro alg' h'
                        rcases halg0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                        rcases h' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
                        first | rfl | (exfalso; simp only [EcCurve.EcCurve.P_224,
                          EcCurve.EcCurve.P_256, EcCurve.EcCurve.P_384,
                          EcCurve.EcCurve.P_521] at h1; revert h1; decide)
                      have hwrap_post : ∀ (r3 : core.result.Result (Vec Std.U8) anyhow.Error),
                          (∀ alg, NistAlgId ec alg →
                            (pkcs8Body (nums alg.val) (nums (Vec.deref kb.key_material).val)).length
                              ≤ 0xffff →
                            ∃ out, r3 = .Ok out ∧
                              nums out.val =
                                pkcs8Wrap (nums alg.val) (nums (Vec.deref kb.key_material).val)) →
                          (¬ NistCurve ec ∨
                            (∃ alg, NistAlgId ec alg ∧
                              0xffff < (pkcs8Body (nums alg.val)
                                (nums (Vec.deref kb.key_material).val)).length) →
                            ∃ e, r3 = .Err e ∧ IsBlobErr root e) →
                          (match r3 with
                            | .Ok w => Post (.Ok (KeyFormat.KeyFormat.PKCS8, w, hw_enf))
                            | .Err e => Post (.Err e)) := by
                        intro r3 hr3_ok hr3_err
                        cases hr3 : r3 with
                        | Ok w =>
                          refine h_ec_base (.Ok (KeyFormat.KeyFormat.PKCS8, w, hw_enf))
                            (fun e' he' => by
                              cases Result.ok_injective (parsesTo_unique hp_this he'))
                            (fun kb' comb' hkb' hcomb' _ => ?_)
                          obtain ⟨rfl, rfl⟩ := huniq_kb kb' comb' hkb' hcomb'
                          refine ⟨fun hnone => ?_, fun cv hcv hnkc => ?_, fun hc25 => ?_,
                            fun c alg hc hna => ?_⟩
                          · rw [hcurve] at hnone; cases Result.ok_injective hnone
                          · rw [hcurve] at hcv
                            have h1 := Result.ok_injective hcv; injection h1 with h2
                            exact absurd ⟨ec, h2.symm, Or.inr ⟨alg0, halg0⟩⟩ hnkc
                          · rw [hcurve] at hc25
                            have h1 := Result.ok_injective hc25; injection h1 with h2
                            injection h2 with hc_eq; exact absurd hc_eq h25
                          · rw [hcurve] at hc
                            have h1 := Result.ok_injective hc; injection h1 with h2
                            injection h2 with hc_eq; subst hc_eq
                            refine ⟨fun hle => ?_, fun hgt => ?_⟩
                            · obtain ⟨out, hout, hnum⟩ :=
                                hr3_ok alg hna (by rw [hkm_deref]; exact hle)
                              rw [hr3] at hout; injection hout with hw_eq; subst hw_eq
                              exact ⟨w, hw_enf, rfl, by rw [← hkm_deref]; exact hnum,
                                by rw [← hcs0]; simp only [Vec.deref, Slice.from_val]⟩
                            · obtain ⟨e, he, _⟩ :=
                                hr3_err (Or.inr ⟨alg, hna, by rw [hkm_deref]; exact hgt⟩)
                              rw [hr3] at he; cases he
                        | Err e =>
                          have hgt0 : 0xffff < (pkcs8Body (nums alg0.val)
                              (nums kb.key_material.val)).length := by
                            by_contra hle
                            obtain ⟨out, hout, _⟩ := hr3_ok alg0 halg0 (by rw [hkm_deref]; omega)
                            rw [hr3] at hout; cases hout
                          obtain ⟨e', he', hblob⟩ :=
                            hr3_err (Or.inr ⟨alg0, halg0, by rw [hkm_deref]; exact hgt0⟩)
                          rw [hr3] at he'; injection he' with hee; subst hee
                          refine h_ec_base (.Err e) (herr_post e)
                            (fun kb' comb' hkb' hcomb' _ => ?_)
                          obtain ⟨rfl, rfl⟩ := huniq_kb kb' comb' hkb' hcomb'
                          refine ⟨fun hnone => ?_, fun cv hcv hnkc => ?_, fun hc25 => ?_,
                            fun c alg hc hna => ?_⟩
                          · rw [hcurve] at hnone; cases Result.ok_injective hnone
                          · rw [hcurve] at hcv
                            have h1' := Result.ok_injective hcv; injection h1' with h2'
                            exact absurd ⟨ec, h2'.symm, Or.inr ⟨alg0, halg0⟩⟩ hnkc
                          · rw [hcurve] at hc25
                            have h1' := Result.ok_injective hc25; injection h1' with h2'
                            injection h2' with hc_eq; exact absurd hc_eq h25
                          · rw [hcurve] at hc
                            have h1' := Result.ok_injective hc; injection h1' with h2'
                            injection h2' with hc_eq; subst hc_eq
                            have halg_eq := halg_u alg hna; subst halg_eq
                            exact ⟨fun hle => by omega, fun _ => ⟨e, rfl, hblob⟩⟩
                      rcases halg0 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                      · simp only [EcCurve.EcCurve.P_224, EcCurve.EcCurve.P_256,
                          EcCurve.EcCurve.P_384, EcCurve.EcCurve.P_521, I32.ofInt, IScalar.ofInt,
                          IScalar.ofIntCore, IScalarTy.I32_numBits_eq, Nat.reducePow,
                          Int.reducePow, Int.reduceMod, Int.reduceToNat, Fin.reduceFinMk,
                          BitVec.reduceBitVecOfFin]
                        step with pkcs8_wrap_nist_key_spec (Vec.deref kb.key_material) _ root
                          h_specs.1 as ⟨r3, hr3_ok, hr3_err⟩
                        simp only [EcCurve.EcCurve.P_224, EcCurve.EcCurve.P_256,
                          EcCurve.EcCurve.P_384, EcCurve.EcCurve.P_521, I32.ofInt, IScalar.ofInt,
                          IScalar.ofIntCore, IScalarTy.I32_numBits_eq, Nat.reducePow,
                          Int.reducePow, Int.reduceMod, Int.reduceToNat, Fin.reduceFinMk,
                          BitVec.reduceBitVecOfFin] at hwrap_post
                        have hp3 := hwrap_post r3 hr3_ok hr3_err
                        cases r3 with
                        | Ok w =>
                          simp only [Std.bind_ok, WP.spec_ok]
                          simpa only [KeyFormat.KeyFormat.PKCS8, I32.ofInt, IScalar.ofInt,
                            IScalar.ofIntCore, IScalarTy.I32_numBits_eq, Nat.reducePow,
                            Int.reducePow, Int.reduceMod, Int.reduceToNat, Fin.reduceFinMk,
                            BitVec.reduceBitVecOfFin] using hp3
                        | Err e =>
                          simp only [Std.bind_ok,
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                            core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
                          exact hp3
                    · have hnkc : ¬ KnownCurve (curveV ec) := by
                        rintro ⟨c, hc_eq, rfl | hN'⟩
                        · injection hc_eq with h; exact h25 h
                        · injection hc_eq with h; exact hN (h ▸ hN')
                      have n0 : ec ≠ 0#i32 :=
                        fun h => hN ⟨_, Or.inl ⟨by simp only [h, EcCurve.EcCurve.P_224], rfl⟩⟩
                      have n1 : ec ≠ 1#i32 := fun h => hN ⟨_, Or.inr (Or.inl
                        ⟨by simp only [h, EcCurve.EcCurve.P_256], rfl⟩)⟩
                      have n2 : ec ≠ 2#i32 := fun h => hN ⟨_, Or.inr (Or.inr (Or.inl
                        ⟨by simp only [h, EcCurve.EcCurve.P_384], rfl⟩))⟩
                      have n3 : ec ≠ 3#i32 := fun h => hN ⟨_, Or.inr (Or.inr (Or.inr
                        ⟨by simp only [h, EcCurve.EcCurve.P_521], rfl⟩))⟩
                      have n4 : ec ≠ 4#i32 := h25
                      split <;> first
                        | exact absurd rfl n4 | exact absurd rfl n0 | exact absurd rfl n1
                        | exact absurd rfl n2 | exact absurd rfl n3
                        | (apply bloberr_debug_step root h_specs.1; exact h_bad_curve hnkc)
                | _ =>
                  apply bloberr_debug_step root h_specs.1
                  exact h_bad_curve (by rintro ⟨_, h, _⟩; cases h)
            · have hnk : ¬ KnownAlgorithm (algV a) := by
                rintro ⟨a', ha', hRaw' | rfl | rfl⟩
                · injection ha' with h; exact hRaw (h ▸ hRaw')
                · injection ha' with h; exact hRSA h
                · injection ha' with h; exact hEC h
              have n32 : a ≠ 32#i32 := fun h => hRaw (Or.inl h)
              have n33 : a ≠ 33#i32 := fun h => hRaw (Or.inr (Or.inl h))
              have n128 : a ≠ 128#i32 := fun h => hRaw (Or.inr (Or.inr h))
              have n1 : a ≠ 1#i32 := fun h => hRSA (by simpa only [algRSA] using h)
              have n3 : a ≠ 3#i32 := fun h => hEC (by simpa only [algEC] using h)
              split <;> first
                | exact absurd rfl n32 | exact absurd rfl n33 | exact absurd rfl n128
                | exact absurd rfl n1 | exact absurd rfl n3
                | (apply bloberr_debug_step root h_specs.1; exact h_bad_alg hnk)
      | _ =>
        apply bloberr_debug_step root h_specs.1
        exact h_bad_alg (by rintro ⟨_, h, _⟩; cases h)

end keystore2.sw_keyblob
