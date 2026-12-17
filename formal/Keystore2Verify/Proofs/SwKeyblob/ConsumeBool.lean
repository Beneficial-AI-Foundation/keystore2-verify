/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.SwKeyblob.ConsumeU8
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::sw_keyblob::consume_bool`

Specifications for parsing a boolean tag byte from a keyblob.

Source: "keystore2/src/sw_keyblob.rs"
-/

namespace Keystore2Verify.SwKeyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- conditional: on an empty slice, `consume_bool` returns an error whose root cause is
`INVALID_KEY_BLOB`, and the slice is returned unchanged. Hypotheses: `BlobErrSpecs` and the
assumption `CoreSliceFirstSpec`. -/
theorem consume_bool_err_empty (root : anyhow.Error → ErrRoot) (hspecs : BlobErrSpecs root)
    (hfirst : CoreSliceFirstSpec) (data : Slice Std.U8) (h : data.val = []) :
    ∃ e, sw_keyblob.consume_bool data = ok (.Err e, data) ∧ IsBlobErr root e := by
  obtain ⟨e, he, hr⟩ := consume_u8_err root hspecs hfirst data h
  refine ⟨e, ?_, hr⟩
  unfold sw_keyblob.consume_bool
  simp [he, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- conditional: on a slice that starts with the byte 1, `consume_bool` returns `Ok true`, and
the slice moves forward by one byte. Hypothesis: the assumption `CoreSliceFirstSpec`. -/
theorem consume_bool_true (hfirst : CoreSliceFirstSpec) (data : Slice Std.U8)
    (rest : List Std.U8) (h : data.val = 1#u8 :: rest) :
    ∃ data', sw_keyblob.consume_bool data = ok (.Ok true, data') ∧ data'.val = rest := by
  obtain ⟨data1, hd, hv⟩ := consume_u8_ok hfirst data 1#u8 rest h
  refine ⟨data1, ?_, hv⟩
  unfold sw_keyblob.consume_bool
  simp [hd, core.result.Result.Insts.CoreOpsTry.branch]

/-- conditional: on a slice that starts with a byte other than 1 (0 included), `consume_bool`
returns an error whose root cause is `INVALID_KEY_BLOB`, and the slice has moved forward by one
byte. It never returns `Ok false`. Hypotheses: `BlobErrSpecs` and the assumption
`CoreSliceFirstSpec`. -/
theorem consume_bool_err_value (root : anyhow.Error → ErrRoot) (hspecs : BlobErrSpecs root)
    (hfirst : CoreSliceFirstSpec) (data : Slice Std.U8) (b : Std.U8) (rest : List Std.U8)
    (h : data.val = b :: rest) (hb : b.val ≠ 1) :
    ∃ e data', sw_keyblob.consume_bool data = ok (.Err e, data') ∧ IsBlobErr root e ∧
      data'.val = rest := by
  obtain ⟨⟨hnew, hctx, hfmt⟩, hstr⟩ := hspecs
  obtain ⟨data1, hd, hv⟩ := consume_u8_ok hfirst data b rest h
  obtain ⟨e0, he0, hr0⟩ := hnew (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
  obtain ⟨a, ha⟩ :=
    hstr (toStr "keystore2/src/sw_keyblob.rs:315: bool value other than 1 encountered")
  obtain ⟨s, hs⟩ := hfmt a
  obtain ⟨e1, he1, hr1⟩ := hctx e0 s
  refine ⟨e1, data1, ?_, by unfold IsBlobErr; rw [hr1, hr0], hv⟩
  have hb1 : b ≠ 1#u8 := fun hh => hb (by rw [hh]; rfl)
  unfold sw_keyblob.consume_bool
  simp [hd, core.result.Result.Insts.CoreOpsTry.branch, hb1, he0, ha, hs,
    core.hint.must_use, he1]
end Keystore2Verify.SwKeyblob

namespace keystore2.sw_keyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.SwKeyblob Keystore2Verify.StepAdapters
open Keystore2Verify.SpecStyle
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for `keystore2::sw_keyblob::consume_bool`**

Under `BlobErrSpecs` and `CoreSliceFirstSpec`, `consume_bool` returns an `INVALID_KEY_BLOB` error
leaving `data` unchanged on an empty slice, returns `Ok true` advancing `data` by one byte when the
leading byte is `1`, and returns an `INVALID_KEY_BLOB` error advancing `data` by one byte for any
other leading byte (it never returns `Ok false`).
Intent: sw_keyblob.rs:310-317. -/
@[step]
theorem consume_bool_spec (data : Slice Std.U8)
    (root : anyhow.Error → ErrRoot)
    (h_specs : BlobErrSpecs root)
    (h_first : CoreSliceFirstSpec) :
    consume_bool data ⦃ (result : core.result.Result Bool anyhow.Error × Slice Std.U8) =>
      (data.val = [] →
        ∃ e, result.1 = .Err e ∧ result.2 = data ∧ IsBlobErr root e) ∧
      (∀ rest, data.val = 1#u8 :: rest →
        result.1 = .Ok true ∧ result.2.val = rest) ∧
      (∀ b rest, data.val = b :: rest → b.val ≠ 1 →
        ∃ e, result.1 = .Err e ∧ result.2.val = rest ∧ IsBlobErr root e) ⦄ := by
  unfold consume_bool
  step with consume_u8_spec data root h_specs h_first as ⟨r, data1, hr_nil, hr_cons⟩
  cases hr : r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    refine ⟨fun hnil => ?_, fun rest h1 => ?_, fun b rest hcons _ => ?_⟩
    · obtain ⟨e', he', hd', hblob⟩ := hr_nil hnil
      rw [hr] at he'
      injection he' with hee
      exact ⟨e, rfl, hd', hee ▸ hblob⟩
    · have ⟨h1', _⟩ := hr_cons 1#u8 rest h1
      rw [hr] at h1'
      cases h1'
    · have ⟨hb', _⟩ := hr_cons b rest hcons
      rw [hr] at hb'
      cases hb'
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    split
    · rename_i hval
      subst hval
      rw [WP.spec_ok]
      refine ⟨fun hnil => ?_, fun rest h1 => ?_, fun b rest hcons hb => ?_⟩
      · obtain ⟨e', he', _, _⟩ := hr_nil hnil
        rw [hr] at he'
        cases he'
      · exact ⟨rfl, (hr_cons 1#u8 rest h1).2⟩
      · have ⟨hb', _⟩ := hr_cons b rest hcons
        rw [hr] at hb'
        injection hb' with hb1
        exact absurd (by rw [← hb1]; rfl) hb
    · rename_i hne
      obtain ⟨⟨h_new, h_ctx, h_fmt⟩, h_str⟩ := h_specs
      obtain ⟨e_new, he_new, hr0⟩ := h_new (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
      step with of_eq_ok he_new as ⟨e, he_eq⟩
      step*
      obtain ⟨e_ctx, he_ctx, hr1⟩ := h_ctx e s1
      step with of_eq_ok he_ctx as ⟨e1, he1_eq⟩
      refine ⟨fun hnil => ?_, fun rest h1 => ?_, fun b rest hcons _ => ?_⟩
      · obtain ⟨e', he', _, _⟩ := hr_nil hnil
        rw [hr] at he'
        cases he'
      · have ⟨h1', _⟩ := hr_cons 1#u8 rest h1
        rw [hr] at h1'
        injection h1' with hv1
        exact absurd hv1 hne
      · refine ⟨e1, rfl, (hr_cons b rest hcons).2, ?_⟩
        unfold IsBlobErr
        rw [he1_eq, hr1, he_eq, hr0]

end keystore2.sw_keyblob
