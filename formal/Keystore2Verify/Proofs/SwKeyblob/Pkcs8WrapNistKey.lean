/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Lemmas.SwKeyblobWrap
import Keystore2Verify.Proofs.SwKeyblob.AddDerLen
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::sw_keyblob::pkcs8_wrap_nist_key`

Specifications for PKCS#8-wrapping NIST elliptic-curve keys.

Source: "keystore2/src/sw_keyblob.rs"
-/

namespace Keystore2Verify.SwKeyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- conditional: for a NIST curve and a key whose wrapped content is at most `0xffff` bytes long,
`pkcs8_wrap_nist_key` returns `Ok` of the PKCS#8 `PrivateKeyInfo` of the key (`pkcs8Wrap`), built
with the algorithm identifier of the curve. Hypotheses: `alg` is the identifier of `curve`, and
the length of `pkcs8Body alg key` is at most `0xffff`. -/
theorem pkcs8_wrap_nist_key_ok (nist_key : Slice Std.U8) (curve : EcCurve.EcCurve)
    (alg : Slice Std.U8) (hc : NistAlgId curve alg)
    (hbody : (pkcs8Body (nums alg.val) (nums nist_key.val)).length ≤ 0xffff) :
    ∃ out, sw_keyblob.pkcs8_wrap_nist_key nist_key curve = ok (.Ok out) ∧
      nums out.val = pkcs8Wrap (nums alg.val) (nums nist_key.val) := by
  rw [wrap_eq_body nist_key curve alg hc]
  exact wrap_body_ok alg nist_key hbody

/-- conditional: for a curve that is not one of the four NIST curves (Curve25519 included),
`pkcs8_wrap_nist_key` returns an error whose root cause is `INVALID_KEY_BLOB`. The curve is
checked first, so this holds for every key. Hypotheses: `BlobErrFmtSpecs`. -/
theorem pkcs8_wrap_nist_key_err_curve (root : anyhow.Error → ErrRoot)
    (hspecs : BlobErrFmtSpecs root) (nist_key : Slice Std.U8) (curve : EcCurve.EcCurve)
    (hc : ¬ NistCurve curve) :
    ∃ e, sw_keyblob.pkcs8_wrap_nist_key nist_key curve = ok (.Err e) ∧ IsBlobErr root e := by
  exact wrap_err_curve root hspecs nist_key curve hc

/-- conditional: for a NIST curve and a key longer than `0xffff` bytes, `pkcs8_wrap_nist_key`
returns an error whose root cause is `INVALID_KEY_BLOB` (the length of the octet string does not
fit in a DER length). Hypotheses: `BlobErrFmtSpecs`. -/
theorem pkcs8_wrap_nist_key_err_key_len (root : anyhow.Error → ErrRoot)
    (hspecs : BlobErrFmtSpecs root) (nist_key : Slice Std.U8) (curve : EcCurve.EcCurve)
    (hc : NistCurve curve) (hkey : 0xffff < nist_key.val.length) :
    ∃ e, sw_keyblob.pkcs8_wrap_nist_key nist_key curve = ok (.Err e) ∧ IsBlobErr root e := by
  obtain ⟨alg, hc'⟩ := hc
  rw [wrap_eq_body nist_key curve alg hc']
  exact wrap_body_err_key root hspecs alg nist_key hkey

/-- conditional: for a NIST curve and a key of at most `0xffff` bytes whose wrapped content is
longer than `0xffff` bytes, `pkcs8_wrap_nist_key` returns an error whose root cause is
`INVALID_KEY_BLOB` (the length of the content does not fit in a DER length). Hypotheses: `alg` is
the identifier of `curve`, the key is at most `0xffff` bytes, the content is longer than `0xffff`
bytes, and `BlobErrFmtSpecs`. -/
theorem pkcs8_wrap_nist_key_err_body_len (root : anyhow.Error → ErrRoot)
    (hspecs : BlobErrFmtSpecs root) (nist_key : Slice Std.U8) (curve : EcCurve.EcCurve)
    (alg : Slice Std.U8) (hc : NistAlgId curve alg) (hkey : nist_key.val.length ≤ 0xffff)
    (hbody : 0xffff < (pkcs8Body (nums alg.val) (nums nist_key.val)).length) :
    ∃ e, sw_keyblob.pkcs8_wrap_nist_key nist_key curve = ok (.Err e) ∧ IsBlobErr root e := by
  rw [wrap_eq_body nist_key curve alg hc]
  exact wrap_body_err_body root hspecs alg nist_key (nist_alg_len curve alg hc) hkey hbody
end Keystore2Verify.SwKeyblob

namespace keystore2.sw_keyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.SwKeyblob Keystore2Verify.StepAdapters
open Keystore2Verify.SpecStyle
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

private theorem wrapBody_spec (alg nist_key : Slice Std.U8)
    (root : anyhow.Error → ErrRoot)
    (h_specs : BlobErrFmtSpecs root)
    (h_alg : alg.val.length ≤ 0xffff) :
    wrapBody alg nist_key
      ⦃ (result : core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) =>
        ((pkcs8Body (nums alg.val) (nums nist_key.val)).length ≤ 0xffff →
          ∃ out, result = .Ok out ∧
            nums out.val = pkcs8Wrap (nums alg.val) (nums nist_key.val)) ∧
        (0xffff < (pkcs8Body (nums alg.val) (nums nist_key.val)).length →
          ∃ e, result = .Err e ∧ IsBlobErr root e) ⦄ := by
  have hmax : 4294967295 ≤ Std.Usize.max := by scalar_tac
  have hd3 := derLen_length_le nist_key.val.length
  have hbl : (pkcs8Body (nums alg.val) (nums nist_key.val)).length =
      3 + alg.val.length + (1 + (derLen nist_key.val.length).length + nist_key.val.length) := by
    simp only [pkcs8Body, nums, List.length_append, List.length_cons, List.length_nil,
      List.length_map]
  unfold wrapBody
  step as ⟨nos, hnos_val⟩
  have hcap1 : (Slice.len nist_key).val ≤ 0xffff →
      nos.val.length + (derLen (Slice.len nist_key).val).length ≤ Std.Usize.max := by
    intro _
    rw [hnos_val]
    simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append, List.length_singleton,
      Slice.len_val, Slice.length]
    omega
  step with add_der_len_spec nos (Slice.len nist_key) root h_specs hcap1
    as ⟨r, nos1, hr_ok, hr_err⟩
  cases hr : r with
  | Err e =>
    have hgt : 0xffff < nist_key.val.length := by
      by_contra hle
      have h1 := (hr_ok (by simp only [Slice.len_val, Slice.length]; omega)).1
      rw [hr] at h1
      cases h1
    obtain ⟨e', he', _, hblob⟩ := hr_err (by simp only [Slice.len_val, Slice.length]; exact hgt)
    rw [hr] at he'
    injection he' with hee
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact ⟨fun hle => by omega, fun _ => ⟨e, rfl, hee ▸ hblob⟩⟩
  | Ok u =>
    have hkey_le : nist_key.val.length ≤ 0xffff := by
      by_contra hgt
      obtain ⟨e', he', _, _⟩ := hr_err (by simp only [Slice.len_val, Slice.length]; omega)
      rw [hr] at he'
      cases he'
    have hnos1_nums : nums nos1.val = nums nos.val ++ derLen nist_key.val.length := by
      simpa only [Slice.len_val, Slice.length] using
        (hr_ok (by simp only [Slice.len_val, Slice.length]; exact hkey_le)).2
    have hnos1_len : nos1.val.length = 1 + (derLen nist_key.val.length).length := by
      have := congrArg List.length hnos1_nums
      simp only [nums, hnos_val, alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append,
        List.map_singleton, List.length_map, List.length_append, List.length_singleton] at this
      exact this
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    obtain ⟨n2, hn2, hn2v⟩ := extend_ok_aux nos1 nist_key (by omega)
    step with of_eq_ok hn2 as ⟨nos2, hnos2_eq⟩
    subst hnos2_eq
    step as ⟨buf, hbuf_val⟩
    have hl2 : nos2.val.length = 1 + (derLen nist_key.val.length).length + nist_key.val.length := by
      rw [hn2v, List.length_append, hnos1_len]
    step as ⟨i3, hi3_val⟩
    · simp only [Slice.len_val, Slice.length, der_version_val, List.length_cons, List.length_nil]
      omega
    step as ⟨i5, hi5_val⟩
    · rw [hi3_val]
      simp only [Slice.len_val, Slice.length, der_version_val, List.length_cons, List.length_nil,
        alloc.vec.Vec.len_val, alloc.vec.Vec.length, hl2]
      omega
    have hi5n : i5.val = (pkcs8Body (nums alg.val) (nums nist_key.val)).length := by
      rw [hi5_val, hi3_val, hbl]
      simp only [Slice.len_val, Slice.length, der_version_val, List.length_cons, List.length_nil,
        alloc.vec.Vec.len_val, alloc.vec.Vec.length, hl2]
    have hd5 := derLen_length_le i5.val
    have hcap2 : i5.val ≤ 0xffff → buf.val.length + (derLen i5.val).length ≤ Std.Usize.max := by
      intro _
      rw [hbuf_val]
      simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append, List.length_singleton]
      omega
    step with add_der_len_spec buf i5 root h_specs hcap2 as ⟨r1, buf1, hr1_ok, hr1_err⟩
    cases hr1 : r1 with
    | Err e =>
      have hgt : 0xffff < i5.val := by
        by_contra hle
        have h1 := (hr1_ok (by omega)).1
        rw [hr1] at h1
        cases h1
      obtain ⟨e', he', _, hblob⟩ := hr1_err hgt
      rw [hr1] at he'
      injection he' with hee
      simp only [Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
      exact ⟨fun hle => by omega, fun _ => ⟨e, rfl, hee ▸ hblob⟩⟩
    | Ok u1 =>
      have hbody_le : i5.val ≤ 0xffff := by
        by_contra hgt
        obtain ⟨e', he', _, _⟩ := hr1_err (by omega)
        rw [hr1] at he'
        cases he'
      have hbuf1_nums : nums buf1.val = nums buf.val ++ derLen i5.val := (hr1_ok hbody_le).2
      have hbuf1_len : buf1.val.length = 1 + (derLen i5.val).length := by
        have := congrArg List.length hbuf1_nums
        simp only [nums, hbuf_val, alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append,
          List.map_singleton, List.length_map, List.length_append, List.length_singleton] at this
        exact this
      simp only [Std.bind_ok]
      obtain ⟨b2, hb2, hb2v⟩ := extend_ok_aux buf1 DER_VERSION_0 (by
        simp only [der_version_val, List.length_cons, List.length_nil]
        omega)
      step with of_eq_ok hb2 as ⟨buf2, hbuf2_eq⟩
      subst hbuf2_eq
      obtain ⟨b3, hb3, hb3v⟩ := extend_ok_aux buf2 alg (by
        rw [hb2v, List.length_append, der_version_val]
        simp only [List.length_cons, List.length_nil]
        omega)
      step with of_eq_ok hb3 as ⟨buf3, hbuf3_eq⟩
      subst hbuf3_eq
      have hdv : (alloc.vec.Vec.deref nos2).val = nos2.val := by
        simp only [alloc.vec.Vec.deref, Slice.from_val]
      obtain ⟨b4, hb4, hb4v⟩ := extend_ok_aux buf3 (alloc.vec.Vec.deref nos2) (by
        rw [hb3v, hb2v, hdv, List.length_append, List.length_append, der_version_val]
        simp only [List.length_cons, List.length_nil]
        omega)
      step with of_eq_ok hb4 as ⟨buf4, hbuf4_eq⟩
      subst hbuf4_eq
      refine ⟨fun _ => ⟨buf4, rfl, ?_⟩, fun hgt => by omega⟩
      simp only [pkcs8Wrap, ← hi5n]
      have hb1n : nums buf1.val = [48] ++ derLen i5.val := by
        rw [hbuf1_nums, hbuf_val]
        simp only [nums, alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append,
          List.map_singleton]
        rfl
      have hn2n : nums nos2.val = [4] ++ derLen nist_key.val.length ++ nums nist_key.val := by
        rw [hn2v, nums_append, hnos1_nums, hnos_val]
        simp only [nums, alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append,
          List.map_singleton]
        rfl
      rw [hb4v, hb3v, hb2v]
      simp only [nums_append, hb1n, hdv, hn2n, der_version_val]
      simp only [pkcs8Body, nums, List.length_map, List.map_cons, List.map_nil, List.append_assoc]
      rfl

/-- **Spec theorem for `keystore2::sw_keyblob::pkcs8_wrap_nist_key`**

Under `BlobErrFmtSpecs`, `pkcs8_wrap_nist_key` wraps `nist_key` in a DER-encoded PKCS#8
`PrivateKeyInfo` (`pkcs8Wrap`) using the curve's `AlgorithmIdentifier` (`NistAlgId`) whenever
`curve` is a NIST curve (`P_224`, `P_256`, `P_384`, `P_521`) and the wrapped content length fits
in `0xffff` bytes; otherwise (non-NIST curve or length exceeding `0xffff`) it returns an
`INVALID_KEY_BLOB` error.
Intent: sw_keyblob.rs:157-187. -/
@[step]
theorem pkcs8_wrap_nist_key_spec (nist_key : Slice Std.U8) (curve : EcCurve.EcCurve)
    (root : anyhow.Error → ErrRoot)
    (h_specs : BlobErrFmtSpecs root) :
    pkcs8_wrap_nist_key nist_key curve
      ⦃ (result : core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) =>
        (∀ alg, NistAlgId curve alg →
          (pkcs8Body (nums alg.val) (nums nist_key.val)).length ≤ 0xffff →
          ∃ out, result = .Ok out ∧
            nums out.val = pkcs8Wrap (nums alg.val) (nums nist_key.val)) ∧
        ((¬ NistCurve curve ∨
          ∃ alg, NistAlgId curve alg ∧
            0xffff < (pkcs8Body (nums alg.val) (nums nist_key.val)).length) →
          ∃ e, result = .Err e ∧ IsBlobErr root e) ⦄ := by
  by_cases hc : NistCurve curve
  · obtain ⟨alg, halg⟩ := hc
    rw [wrap_eq_body nist_key curve alg halg]
    have halg_uniq : ∀ alg', NistAlgId curve alg' → alg' = alg := by
      intro alg' h'
      rcases halg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
      first | rfl | (exfalso; simp only [EcCurve.EcCurve.P_224, EcCurve.EcCurve.P_256,
        EcCurve.EcCurve.P_384, EcCurve.EcCurve.P_521] at h1; revert h1; decide)
    apply WP.spec_mono (wrapBody_spec alg nist_key root h_specs (nist_alg_len curve alg halg))
    intro r ⟨hok, herr⟩
    refine ⟨fun alg' h' hle => ?_, fun hbad => ?_⟩
    · rw [halg_uniq alg' h'] at hle ⊢
      exact hok hle
    · rcases hbad with hnc | ⟨alg', h', hgt⟩
      · exact absurd ⟨alg, halg⟩ hnc
      · rw [halg_uniq alg' h'] at hgt
        exact herr hgt
  · have n0 : curve ≠ 0#i32 :=
      fun h => hc ⟨_, Or.inl ⟨by simp only [h, EcCurve.EcCurve.P_224], rfl⟩⟩
    have n1 : curve ≠ 1#i32 :=
      fun h => hc ⟨_, Or.inr (Or.inl ⟨by simp only [h, EcCurve.EcCurve.P_256], rfl⟩)⟩
    have n2 : curve ≠ 2#i32 := fun h =>
      hc ⟨_, Or.inr (Or.inr (Or.inl ⟨by simp only [h, EcCurve.EcCurve.P_384], rfl⟩))⟩
    have n3 : curve ≠ 3#i32 := fun h =>
      hc ⟨_, Or.inr (Or.inr (Or.inr ⟨by simp only [h, EcCurve.EcCurve.P_521], rfl⟩))⟩
    unfold pkcs8_wrap_nist_key
    split <;> first
      | exact absurd rfl n0
      | exact absurd rfl n1
      | exact absurd rfl n2
      | exact absurd rfl n3
      | (obtain ⟨h_new, h_ctx, h_fmt⟩ := h_specs
         obtain ⟨e_new, he_new, hr0⟩ :=
           h_new (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
         step with of_eq_ok he_new as ⟨e, he_eq⟩
         step*
         obtain ⟨e_ctx, he_ctx, hr1⟩ := h_ctx e s1
         step with of_eq_ok he_ctx as ⟨e1, he1_eq⟩
         refine ⟨fun alg halg _ => absurd ⟨alg, halg⟩ hc, fun _ => ⟨e1, rfl, ?_⟩⟩
         unfold IsBlobErr
         rw [he1_eq, hr1, he_eq, hr0])

end keystore2.sw_keyblob
