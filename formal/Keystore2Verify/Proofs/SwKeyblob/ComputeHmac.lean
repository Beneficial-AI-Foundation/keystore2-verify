/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Lemmas.SwKeyblobParseHmac
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-! Equations involving `data ++ hd` use the Aeneas vector capacity. A slice witnessing that
concatenation need not fit Rust's `isize::MAX` byte bound or be allocatable on a device. -/

namespace Keystore2Verify.SwKeyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- The slice of a vector that holds the bytes `msg`. -/
private theorem deref_eq_of_val (c : alloc.vec.Vec Std.U8) (msg : Slice Std.U8)
    (h : msg.val = c.val) : alloc.vec.Vec.deref c = msg :=
  have hdv : (alloc.vec.Vec.deref c).val = c.val := by simp [alloc.vec.Vec.deref]
  Slice.ext _ _ (hdv.trans h.symm)

/-- The two byte lists of a slice and a vector fit in the vector model. -/
private theorem fits_of_msg (data : Slice Std.U8) (hd : alloc.vec.Vec Std.U8) (msg : Slice Std.U8)
    (hmsg : msg.val = data.val ++ hd.val) : data.val.length + hd.val.length ≤ Std.Usize.max := by
  have := Slice.length_ineq msg
  rw [hmsg, List.length_append] at this
  exact this

/-- conditional: if `serialize_params hidden` returns `Ok hd` and `hmac_sha256` returns `Ok tag`
on the key `LEGACY_HMAC_KEY` and the message `data ++ hd`, then `compute_hmac` returns `Ok` of
the first 8 bytes of `tag`. Hypotheses: the two outcomes, `msg` is the bytes `data ++ hd`, and
the assumption `AllocVecTruncateSpec`. -/
theorem compute_hmac_ok (htrunc : AllocVecTruncateSpec) (data : Slice Std.U8)
    (hidden : Slice KeyParam) (hd tag : alloc.vec.Vec Std.U8) (msg : Slice Std.U8)
    (hser : sw_keyblob.serialize_params hidden = ok (.Ok hd))
    (hmsg : msg.val = data.val ++ hd.val)
    (hhmac : keystore2_crypto.hmac_sha256 sw_keyblob.KeyBlob.LEGACY_HMAC_KEY msg
      = ok (.Ok tag)) :
    ∃ t, sw_keyblob.KeyBlob.compute_hmac data hidden = ok (.Ok t) ∧
      t.val = tag.val.take 8 := by
  obtain ⟨v, c, hv, hc, hcv⟩ := hmac_combine_ok data hd (fits_of_msg data hd msg hmsg)
  have hm := deref_eq_of_val c msg (by rw [hmsg, hcv])
  obtain ⟨w, hw, hwv⟩ := htrunc tag sw_keyblob.KeyBlob.MAC_LEN
  refine ⟨w, ?_, by rw [hwv, mac_len_eq]; rfl⟩
  unfold sw_keyblob.KeyBlob.compute_hmac
  simp [hser, hv, hc, hm, hhmac, hw, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- conditional: under the hypotheses of `compute_hmac_ok` and the assumption
`KeystoreCryptoHmacSha256Spec`
(an `Ok` tag has 32 bytes), the MAC that `compute_hmac` returns has exactly 8 bytes. -/
theorem compute_hmac_ok_length (htrunc : AllocVecTruncateSpec)
    (hlen : KeystoreCryptoHmacSha256Spec) (data : Slice Std.U8) (hidden : Slice KeyParam)
    (hd tag : alloc.vec.Vec Std.U8) (msg : Slice Std.U8)
    (hser : sw_keyblob.serialize_params hidden = ok (.Ok hd))
    (hmsg : msg.val = data.val ++ hd.val)
    (hhmac : keystore2_crypto.hmac_sha256 sw_keyblob.KeyBlob.LEGACY_HMAC_KEY msg
      = ok (.Ok tag)) :
    ∃ t, sw_keyblob.KeyBlob.compute_hmac data hidden = ok (.Ok t) ∧ t.val.length = 8 := by
  obtain ⟨t, ht, htv⟩ := compute_hmac_ok htrunc data hidden hd tag msg hser hmsg hhmac
  refine ⟨t, ht, ?_⟩
  rw [htv]
  simp [hlen _ _ _ hhmac]

/-- conditional: if `serialize_params hidden` returns `Err e`, then `compute_hmac` returns the
same error `e`: the error value is passed through unchanged. In the Rust source this path
returns before `hmac_sha256` is called. Hypothesis: the outcome of `serialize_params`. -/
theorem compute_hmac_err_serialize (data : Slice Std.U8)
    (hidden : Slice KeyParam) (e : anyhow.Error)
    (hser : sw_keyblob.serialize_params hidden = ok (.Err e)) :
    sw_keyblob.KeyBlob.compute_hmac data hidden = ok (.Err e) := by
  unfold sw_keyblob.KeyBlob.compute_hmac
  simp [hser, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- conditional: if `serialize_params hidden` fails, then `compute_hmac` returns the same
`fail x`. Hypothesis: the outcome of `serialize_params`. -/
theorem compute_hmac_fail_serialize (data : Slice Std.U8) (hidden : Slice KeyParam) (x : Error)
    (hser : sw_keyblob.serialize_params hidden = fail x) :
    sw_keyblob.KeyBlob.compute_hmac data hidden = fail x := by
  unfold sw_keyblob.KeyBlob.compute_hmac
  simp [hser]

/-- conditional: if `serialize_params hidden` returns `Ok hd` and `hmac_sha256` returns the
crypto error `x` on the message `data ++ hd`, then `compute_hmac` returns an error whose root
cause is `x`. Hypotheses: the two outcomes, `msg` is the bytes `data ++ hd`, and the assumption
`CryptoFromSpec`. -/
theorem compute_hmac_err_hmac (root : anyhow.Error → ErrRoot) (hfrom : CryptoFromSpec root)
    (data : Slice Std.U8) (hidden : Slice KeyParam) (hd : alloc.vec.Vec Std.U8)
    (msg : Slice Std.U8) (x : keystore2_crypto.error.Error)
    (hser : sw_keyblob.serialize_params hidden = ok (.Ok hd))
    (hmsg : msg.val = data.val ++ hd.val)
    (hhmac : keystore2_crypto.hmac_sha256 sw_keyblob.KeyBlob.LEGACY_HMAC_KEY msg
      = ok (.Err x)) :
    ∃ e', sw_keyblob.KeyBlob.compute_hmac data hidden = ok (.Err e') ∧
      root e' = ErrRoot.crypto x := by
  obtain ⟨v, c, hv, hc, hcv⟩ := hmac_combine_ok data hd (fits_of_msg data hd msg hmsg)
  have hm := deref_eq_of_val c msg (by rw [hmsg, hcv])
  obtain ⟨e, he, hr⟩ := hfrom x
  refine ⟨e, ?_, hr⟩
  unfold sw_keyblob.KeyBlob.compute_hmac
  simp [hser, hv, hc, hm, hhmac, he, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The returned bytes come from truncating the primitive tag for the actual serialized input. -/
theorem compute_hmac_ok_of_result (htrunc : AllocVecTruncateSpec) (data : Slice Std.U8)
    (hidden : Slice KeyParam) (t : alloc.vec.Vec Std.U8)
    (h : sw_keyblob.KeyBlob.compute_hmac data hidden = ok (.Ok t)) :
    ∃ (hd : alloc.vec.Vec Std.U8) (msg : Slice Std.U8) (tag : alloc.vec.Vec Std.U8),
      sw_keyblob.serialize_params hidden = ok (.Ok hd) ∧
      msg.val = data.val ++ hd.val ∧
      keystore2_crypto.hmac_sha256 sw_keyblob.KeyBlob.LEGACY_HMAC_KEY msg = ok (.Ok tag) ∧
      t.val = tag.val.take 8 := by
  rcases result_trichotomy (sw_keyblob.serialize_params hidden) with
    ⟨r, hs⟩ | ⟨x, hs⟩ | hs
  · cases r with
    | Ok hd =>
      by_cases hfit : data.val.length + hd.val.length ≤ Std.Usize.max
      · obtain ⟨v, c, hv, hc, hcv⟩ := hmac_combine_ok data hd hfit
        refine ⟨hd, alloc.vec.Vec.deref c, ?_⟩
        rcases result_trichotomy (keystore2_crypto.hmac_sha256
            sw_keyblob.KeyBlob.LEGACY_HMAC_KEY (alloc.vec.Vec.deref c)) with
          ⟨r, hr⟩ | ⟨x, hr⟩ | hr
        · cases r with
          | Ok tag =>
            obtain ⟨t', ht', htv⟩ := compute_hmac_ok htrunc data hidden hd tag
              (alloc.vec.Vec.deref c) hs (by simp [alloc.vec.Vec.deref, hcv]) hr
            rw [ht'] at h
            simp only [ok.injEq, core.result.Result.Ok.injEq] at h
            subst h
            exact ⟨tag, hs, by simp [alloc.vec.Vec.deref, hcv], hr, htv⟩
          | Err e =>
            unfold sw_keyblob.KeyBlob.compute_hmac at h
            simp only [hs, core.result.Result.Insts.CoreOpsTry.branch, hv,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              bind_ok, core.convert.FromSame.from, bind_tc_ok, hc, hr] at h
            revert h
            cases anyhow.Error.Insts.CoreConvertFrom.from
              keystore2_crypto.error.Error.Insts.CoreErrorError e <;> simp
        · unfold sw_keyblob.KeyBlob.compute_hmac at h
          simp [hs, hv, hc, hr, core.result.Result.Insts.CoreOpsTry.branch] at h
        · unfold sw_keyblob.KeyBlob.compute_hmac at h
          simp [hs, hv, hc, hr, core.result.Result.Insts.CoreOpsTry.branch] at h
      · have hl : ¬ (data.val.length + hd.val.length ≤ Std.Usize.max) := hfit
        obtain ⟨v, hv, hvv⟩ := to_vec_u8 data
        have hl' : ¬ (v.length + (alloc.vec.Vec.deref hd).length ≤ Std.Usize.max) := by
          have hdv : (alloc.vec.Vec.deref hd).val = hd.val := by simp [alloc.vec.Vec.deref]
          simp only [alloc.vec.Vec.length, Slice.length, hdv, hvv]
          exact hl
        have hext : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v (alloc.vec.Vec.deref hd)
            = fail .panic := by
          unfold alloc.vec.Vec.extend_from_slice
          simp [hl']
        unfold sw_keyblob.KeyBlob.compute_hmac at h
        simp [hs, hv, hext, core.result.Result.Insts.CoreOpsTry.branch] at h
    | Err e =>
      rw [compute_hmac_err_serialize data hidden e hs] at h
      simp at h
  · rw [compute_hmac_fail_serialize data hidden x hs] at h
    simp at h
  · unfold sw_keyblob.KeyBlob.compute_hmac at h
    simp [hs] at h

/-- The length specs constrain the observed MAC without assuming a successful primitive call. -/
theorem compute_hmac_ok_length_of_result (htrunc : AllocVecTruncateSpec)
    (hlen : KeystoreCryptoHmacSha256Spec) (data : Slice Std.U8) (hidden : Slice KeyParam)
    (t : alloc.vec.Vec Std.U8) (h : sw_keyblob.KeyBlob.compute_hmac data hidden = ok (.Ok t)) :
    t.val.length = 8 := by
  obtain ⟨hd, msg, tag, hs, hm, hr, ht⟩ := compute_hmac_ok_of_result htrunc data hidden t h
  rw [ht]
  simp [hlen _ _ _ hr]

end Keystore2Verify.SwKeyblob

namespace keystore2.sw_keyblob.KeyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.SwKeyblob Keystore2Verify.StepAdapters
open Keystore2Verify.SpecStyle
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for `keystore2::sw_keyblob::KeyBlob::compute_hmac`**

Computes the 8-byte truncated HMAC-SHA256 of `data || serialize_params(hidden)` under
`LEGACY_HMAC_KEY`. Relies on the opaque callees `sw_keyblob::serialize_params` (`h_ser`) and
`keystore2_crypto::hmac_sha256` (`h_hmac`, `KeystoreCryptoHmacSha256Spec`), together with
`AllocVecTruncateSpec` and `CryptoFromSpec`. Propagates serialization errors unchanged, wraps
HMAC-SHA256 errors with `ErrRoot.crypto`, and truncates an `Ok` 32-byte tag to its first 8 bytes.
Intent: sw_keyblob.rs:265-272. -/
@[step]
theorem compute_hmac_spec (data : Slice Std.U8) (hidden : Slice KeyParam)
    (root : anyhow.Error → ErrRoot)
    (h_trunc : AllocVecTruncateSpec)
    (h_hmac_len : KeystoreCryptoHmacSha256Spec)
    (h_from : CryptoFromSpec root)
    (r_ser : core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error)
    (h_ser : sw_keyblob.serialize_params hidden = ok r_ser)
    (h_cap : ∀ hd, r_ser = .Ok hd → data.val.length + hd.val.length ≤ Std.Usize.max)
    (h_hmac : ∀ (hd : alloc.vec.Vec Std.U8) (msg : Slice Std.U8),
      r_ser = .Ok hd → msg.val = data.val ++ hd.val →
      ∃ r_mac, keystore2_crypto.hmac_sha256 LEGACY_HMAC_KEY msg = ok r_mac) :
    compute_hmac data hidden
      ⦃ (result : core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) =>
        (∀ e, r_ser = .Err e → result = .Err e) ∧
        (∀ (hd : alloc.vec.Vec Std.U8) (msg : Slice Std.U8),
          r_ser = .Ok hd → msg.val = data.val ++ hd.val →
          (∀ tag, keystore2_crypto.hmac_sha256 LEGACY_HMAC_KEY msg = ok (.Ok tag) →
            ∃ t, result = .Ok t ∧ t.val = tag.val.take 8 ∧ t.val.length = 8) ∧
          (∀ x, keystore2_crypto.hmac_sha256 LEGACY_HMAC_KEY msg = ok (.Err x) →
            ∃ e', result = .Err e' ∧ root e' = ErrRoot.crypto x)) ⦄ := by
  unfold compute_hmac
  step with of_eq_ok h_ser as ⟨r, hr⟩
  subst hr
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact ⟨fun e' he => (by injection he with he'; rw [he']),
      fun _ _ h => (by cases h)⟩
  | Ok hd =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    have hfit := h_cap hd rfl
    obtain ⟨v, c, hv, hc, hcv⟩ := hmac_combine_ok data hd hfit
    step with of_eq_ok hv as ⟨combined, hcomb⟩
    subst hcomb
    step with of_eq_ok hc as ⟨combined1, hcomb1⟩
    subst hcomb1
    have hs1 : (alloc.vec.Vec.deref combined1).val = data.val ++ hd.val := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hcv]
    obtain ⟨r_mac, hmac⟩ := h_hmac hd (alloc.vec.Vec.deref combined1) rfl hs1
    step with of_eq_ok hmac as ⟨r1, hr1⟩
    subst hr1
    cases r1 with
    | Ok tag =>
      simp only [Std.bind_ok]
      step as ⟨val2, hval2⟩
      refine ⟨fun _ h => (by cases h), fun hd' msg' hhd hmsg => ?_⟩
      injection hhd with hhd'
      subst hhd'
      have hmeq : msg' = alloc.vec.Vec.deref combined1 := Slice.ext _ _ (hmsg.trans hs1.symm)
      subst hmeq
      refine ⟨fun tag' htag => ?_, fun x hx => ?_⟩
      · rw [hmac] at htag
        have htag1 := Result.ok_injective htag
        injection htag1 with htag2
        subst htag2
        refine ⟨val2, rfl, ?_, ?_⟩
        · rw [hval2, mac_len_eq]
          rfl
        · rw [hval2, mac_len_eq]
          have hlen := h_hmac_len LEGACY_HMAC_KEY (alloc.vec.Vec.deref combined1) tag hmac
          simp only [List.length_take, hlen]
          decide
      · rw [hmac] at hx
        cases Result.ok_injective hx
    | Err x =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        Std.bind_ok]
      obtain ⟨e', he', hr'⟩ := h_from x
      step with of_eq_ok he' as ⟨e_res, he_res⟩
      subst he_res
      refine ⟨fun _ h => (by cases h), fun hd' msg' hhd hmsg => ?_⟩
      injection hhd with hhd'
      subst hhd'
      have hmeq : msg' = alloc.vec.Vec.deref combined1 := Slice.ext _ _ (hmsg.trans hs1.symm)
      subst hmeq
      refine ⟨fun tag htag => ?_, fun x' hx => ?_⟩
      · rw [hmac] at htag
        cases Result.ok_injective htag
      · rw [hmac] at hx
        have hx1 := Result.ok_injective hx
        injection hx1 with hx2
        subst hx2
        exact ⟨e_res, rfl, hr'⟩

end keystore2.sw_keyblob.KeyBlob
