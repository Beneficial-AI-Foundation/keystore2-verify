/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.SwKeyblob
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::sw_keyblob::consume_u8`

Specifications for parsing a single `u8` byte from a keyblob.

Source: "keystore2/src/sw_keyblob.rs"
-/

namespace Keystore2Verify.SwKeyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- conditional: on an empty slice, `consume_u8` returns an error whose root cause is
`INVALID_KEY_BLOB`, and the slice is returned unchanged. Hypotheses: `BlobErrSpecs` and the
assumption `CoreSliceFirstSpec` for `first`. -/
theorem consume_u8_err (root : anyhow.Error → ErrRoot) (hspecs : BlobErrSpecs root)
    (hfirst : CoreSliceFirstSpec) (data : Slice Std.U8) (h : data.val = []) :
    ∃ e, sw_keyblob.consume_u8 data = ok (.Err e, data) ∧ IsBlobErr root e := by
  obtain ⟨⟨hnew, hctx, hfmt⟩, hstr⟩ := hspecs
  obtain ⟨e0, he0, hr0⟩ := hnew (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
  obtain ⟨a, ha⟩ := hstr (toStr "keystore2/src/sw_keyblob.rs:303: failed to find 1 byte")
  obtain ⟨s, hs⟩ := hfmt a
  obtain ⟨e1, he1, hr1⟩ := hctx e0 s
  have hf := hfirst data
  simp only [h, List.head?_nil] at hf
  refine ⟨e1, ?_, by unfold IsBlobErr; rw [hr1, hr0]⟩
  unfold sw_keyblob.consume_u8
  simp [hf, he0, ha, hs, core.hint.must_use, he1]

/-- conditional: on a slice that starts with the byte `b`, `consume_u8` returns `Ok b`, and the
slice moves forward by one byte. Hypothesis: the assumption `CoreSliceFirstSpec` for `first`. -/
theorem consume_u8_ok (hfirst : CoreSliceFirstSpec) (data : Slice Std.U8) (b : Std.U8)
    (rest : List Std.U8) (h : data.val = b :: rest) :
    ∃ data', sw_keyblob.consume_u8 data = ok (.Ok b, data') ∧ data'.val = rest := by
  have hf := hfirst data
  simp only [h, List.head?_cons] at hf
  unfold sw_keyblob.consume_u8
  simp [hf, core.slice.index.SliceIndexRangeFromUsizeSlice.index, Slice.drop, h]
end Keystore2Verify.SwKeyblob

namespace keystore2.sw_keyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.SwKeyblob Keystore2Verify.StepAdapters
open Keystore2Verify.SpecStyle
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for `keystore2::sw_keyblob::consume_u8`**

Under `BlobErrSpecs` and `CoreSliceFirstSpec`, `consume_u8` returns an `INVALID_KEY_BLOB` error
and leaves `data` unchanged when `data` is empty, and otherwise consumes and returns the leading
byte and advances `data` by one byte.
Intent: sw_keyblob.rs:297-305. -/
@[step]
theorem consume_u8_spec (data : Slice Std.U8)
    (root : anyhow.Error → ErrRoot)
    (h_specs : BlobErrSpecs root)
    (h_first : CoreSliceFirstSpec) :
    consume_u8 data ⦃ (result : core.result.Result Std.U8 anyhow.Error × Slice Std.U8) =>
      (data.val = [] →
        ∃ e, result.1 = .Err e ∧ result.2 = data ∧ IsBlobErr root e) ∧
      (∀ b rest, data.val = b :: rest →
        result.1 = .Ok b ∧ result.2.val = rest) ⦄ := by
  unfold consume_u8
  step as ⟨o, ho_post⟩
  cases ho : o with
  | none =>
    rw [ho] at ho_post
    have hnil : data.val = [] := by
      cases hd : data.val with
      | nil => rfl
      | cons b rest => simp only [hd, List.head?_cons, reduceCtorEq] at ho_post
    obtain ⟨⟨h_new, h_ctx, h_fmt⟩, h_str⟩ := h_specs
    obtain ⟨e_new, he_new, hr0⟩ := h_new (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
    step with of_eq_ok he_new as ⟨e, he_eq⟩
    step*
    obtain ⟨e_ctx, he_ctx, hr1⟩ := h_ctx e s1
    step with of_eq_ok he_ctx as ⟨e1, he1_eq⟩
    refine ⟨fun _ => ⟨e1, rfl, ?_⟩, fun b rest hcons => (by rw [hnil] at hcons; cases hcons)⟩
    unfold IsBlobErr
    rw [he1_eq, hr1, he_eq, hr0]
  | some b =>
    rw [ho] at ho_post
    have hcons : ∃ rest, data.val = b :: rest := by
      cases hd : data.val with
      | nil => simp only [hd, List.head?_nil, reduceCtorEq] at ho_post
      | cons b' rest =>
        simp only [hd, List.head?_cons, Option.some.injEq] at ho_post
        exact ⟨rest, by rw [ho_post]⟩
    obtain ⟨rest, hrest⟩ := hcons
    have hlen : 1 ≤ data.val.length := by rw [hrest]; simp only [List.length_cons]; omega
    step*
    refine ⟨fun hnil => (by rw [hrest] at hnil; cases hnil), fun b' rest' hcons' => ?_⟩
    rw [hrest] at hcons'
    injection hcons' with hb hr
    subst hb hr
    refine ⟨rfl, ?_⟩
    simp only [data1_post, hrest, List.drop_succ_cons, List.drop_zero]

end keystore2.sw_keyblob
