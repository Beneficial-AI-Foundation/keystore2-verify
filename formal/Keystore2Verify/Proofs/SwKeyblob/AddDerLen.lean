/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Lemmas.SwKeyblobReaders
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::sw_keyblob::add_der_len`

Specifications for DER length-prefix encoding.

Source: "keystore2/src/sw_keyblob.rs"
-/

namespace Keystore2Verify.SwKeyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- conditional: for a length up to `0xffff`, `add_der_len` appends the DER encoding of the
length (`derLen`) to the buffer and returns `Ok ()`. The bytes already in the buffer stay.
Hypotheses: the length is at most `0xffff`, and the encoding fits in the buffer (one push
per byte of `derLen len`). The capacity bound is the one of the Aeneas vector model (at most
`usize::MAX` bytes); Rust allows `isize::MAX` bytes and reaches its limit earlier, and between the
two bounds the model returns a value where Rust panics. So this statement describes the model and
is not a capacity guarantee for the Rust code. -/
theorem add_der_len_ok (buf : alloc.vec.Vec Std.U8) (len : Std.Usize)
    (hlen : len.val ≤ 0xffff)
    (hcap : buf.val.length + (derLen len.val).length ≤ Std.Usize.max) :
    ∃ buf', sw_keyblob.add_der_len buf len = ok (.Ok (), buf') ∧
      nums buf'.val = nums buf.val ++ derLen len.val := by
  have hu8 : ∀ n : Nat, n < 256 → n % 256 = n := fun n h => Nat.mod_eq_of_lt h
  unfold sw_keyblob.add_der_len
  by_cases h1 : len.val ≤ 127
  · obtain ⟨b1, hb1, hv1⟩ := push_ok_aux buf (UScalar.cast .U8 len)
      (by simp [derLen, h1] at hcap; omega)
    simp [lift, h1, hb1]
    simp [nums, hv1, derLen, h1, UScalar.cast_val_eq,
      Nat.mod_eq_of_lt (show len.val < 256 by omega)]
  by_cases h2 : len.val ≤ 255
  · have hd : derLen len.val = [0x81, len.val] := by simp [derLen, h1, h2]
    rw [hd] at hcap
    obtain ⟨b1, hb1, hv1⟩ := push_ok_aux buf 129#u8 (by simp at hcap; omega)
    obtain ⟨b2, hb2, hv2⟩ := push_ok_aux b1 (UScalar.cast .U8 len)
      (by rw [hv1]; simp at hcap ⊢; omega)
    simp [lift, h1, h2, hb1, hb2]
    simp [nums, hv2, hv1, hd, UScalar.cast_val_eq,
      Nat.mod_eq_of_lt (show len.val < 256 by omega)]
  · have hd : derLen len.val = [0x82, len.val / 256, len.val % 256] := by
      simp [derLen, h1, h2]
    rw [hd] at hcap
    obtain ⟨z, hz, hzv⟩ := usize_shr8 len
    obtain ⟨b1, hb1, hv1⟩ := push_ok_aux buf 130#u8 (by simp at hcap; omega)
    obtain ⟨b2, hb2, hv2⟩ := push_ok_aux b1 (UScalar.cast .U8 z)
      (by rw [hv1]; simp at hcap ⊢; omega)
    obtain ⟨b3, hb3, hv3⟩ := push_ok_aux b2 (UScalar.cast .U8 (len &&& 255#usize))
      (by rw [hv2, hv1]; simp at hcap ⊢; omega)
    have hl : len.val ≤ 65535 := hlen
    simp [lift, h1, h2, hl, hz, hb1, hb2, hb3]
    simp [nums, hv3, hv2, hv1, hd, UScalar.cast_val_eq, hzv,
      Nat.mod_eq_of_lt (show len.val / 256 < 256 by omega)]
    have : len.val &&& 255 = len.val % 256 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod len.val 8
    simp [this]

/-- conditional: for a length above `0xffff`, `add_der_len` returns an error whose root cause is
`INVALID_KEY_BLOB`, and the buffer is returned unchanged. Hypotheses: the length is above
`0xffff`, and the shared assumptions of `BlobErrFmtSpecs`. -/
theorem add_der_len_err (root : anyhow.Error → ErrRoot) (hspecs : BlobErrFmtSpecs root)
    (buf : alloc.vec.Vec Std.U8) (len : Std.Usize) (hlen : 0xffff < len.val) :
    ∃ e, sw_keyblob.add_der_len buf len = ok (.Err e, buf) ∧ IsBlobErr root e := by
  obtain ⟨hnew, hctx, hfmt⟩ := hspecs
  obtain ⟨e0, he0, hr0⟩ := hnew (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
  obtain ⟨s, hs⟩ := hfmt noArgs
  obtain ⟨e1, he1, hr1⟩ := hctx e0 s
  refine ⟨e1, ?_, by unfold IsBlobErr; rw [hr1, hr0]⟩
  have h1 : ¬ len.val ≤ 127 := by omega
  have h2 : ¬ len.val ≤ 255 := by omega
  have h3 : ¬ len.val ≤ 65535 := by omega
  unfold sw_keyblob.add_der_len
  simp [h1, h2, h3, he0, hs, core.hint.must_use, he1]
end Keystore2Verify.SwKeyblob

namespace keystore2.sw_keyblob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.SwKeyblob Keystore2Verify.StepAdapters
open Keystore2Verify.SpecStyle
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for `keystore2::sw_keyblob::add_der_len`**

For lengths up to `0xffff` that fit within the Aeneas vector model capacity, `add_der_len` appends
the DER length encoding (`derLen`) to `buf` and returns `Ok ()`. For lengths above `0xffff`, under
`BlobErrFmtSpecs`, it leaves `buf` unchanged and returns an `INVALID_KEY_BLOB` error.
Intent: sw_keyblob.rs:190-204. -/
@[step]
theorem add_der_len_spec (buf : alloc.vec.Vec Std.U8) (len : Std.Usize)
    (root : anyhow.Error → ErrRoot)
    (h_specs : BlobErrFmtSpecs root)
    (h_cap : len.val ≤ 0xffff →
      buf.val.length + (derLen len.val).length ≤ Std.Usize.max) :
    add_der_len buf len ⦃ (result : core.result.Result Unit anyhow.Error × alloc.vec.Vec Std.U8) =>
      (len.val ≤ 0xffff →
        result.1 = .Ok () ∧ nums result.2.val = nums buf.val ++ derLen len.val) ∧
      (0xffff < len.val →
        ∃ e, result.1 = .Err e ∧ result.2 = buf ∧ IsBlobErr root e) ⦄ := by
  unfold add_der_len
  split
  · have hle : len.val ≤ 127 := by scalar_tac
    have hc : buf.val.length + 1 ≤ Std.Usize.max := by
      have := h_cap (by omega)
      simp only [derLen, hle, ↓reduceIte, List.length_singleton] at this
      exact this
    step*
    refine ⟨fun _ => ?_, fun h => by omega⟩
    simp only [nums, buf1_post, List.map_append, List.map_singleton, derLen, hle, ↓reduceIte,
      i_post, UScalar.cast_val_eq, UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (show len.val < 2 ^ 8 by omega)]
  · split
    · have h1 : ¬ len.val ≤ 127 := by scalar_tac
      have h2 : len.val ≤ 255 := by scalar_tac
      have hc : buf.val.length + 2 ≤ Std.Usize.max := by
        have := h_cap (by omega)
        simp only [derLen, h1, h2, ↓reduceIte, List.length_cons, List.length_nil] at this
        omega
      step
      step
      step
      · scalar_tac
      refine ⟨fun _ => ?_, fun h => by omega⟩
      simp only [nums, buf2_post, buf1_post, List.map_append, List.append_assoc, List.cons_append,
        List.nil_append, derLen, h1, h2, ↓reduceIte, i_post, List.map_cons, List.map_nil,
        UScalar.cast_val_eq, UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (show len.val < 2 ^ 8 by omega)]
      rfl
    · split
      · have h1 : ¬ len.val ≤ 127 := by scalar_tac
        have h2 : ¬ len.val ≤ 255 := by scalar_tac
        have h3 : len.val ≤ 65535 := by scalar_tac
        have hc : buf.val.length + 3 ≤ Std.Usize.max := by
          have := h_cap (by omega)
          simp only [derLen, h1, h2, ↓reduceIte, List.length_cons, List.length_nil] at this
          omega
        step
        step
        · have := System.Platform.numBits_eq
          have h8 : (8#i32).val = 8 := by decide
          omega
        step
        step
        · scalar_tac
        step
        step
        step
        · scalar_tac
        refine ⟨fun _ => ?_, fun h => by omega⟩
        have hshr : i.val = len.val / 256 := by
          rw [i_post, Nat.shiftRight_eq_div_pow]
        have hmod : i2.val = len.val % 256 := by
          rw [i2_post]
          exact Nat.and_two_pow_sub_one_eq_mod len.val 8
        simp only [nums, buf3_post, buf2_post, buf1_post, List.map_append, List.append_assoc,
          List.cons_append, List.nil_append, derLen, h1, h2, ↓reduceIte, i1_post, i3_post,
          List.map_cons, List.map_nil, UScalar.cast_val_eq, UScalarTy.numBits, hshr, hmod]
        rw [Nat.mod_eq_of_lt (show len.val / 256 < 2 ^ 8 by omega),
          Nat.mod_eq_of_lt (show len.val % 256 < 2 ^ 8 by omega)]
        rfl
      · have hgt : 0xffff < len.val := by scalar_tac
        obtain ⟨h_new, h_ctx, h_fmt⟩ := h_specs
        obtain ⟨e_new, he_new, hr0⟩ := h_new (error.Error.Km ErrorCode.ErrorCode.INVALID_KEY_BLOB)
        step with of_eq_ok he_new as ⟨e, he_eq⟩
        step*
        obtain ⟨e_ctx, he_ctx, hr1⟩ := h_ctx e s1
        step with of_eq_ok he_ctx as ⟨e1, he1_eq⟩
        refine ⟨fun h => by omega, fun _ => ⟨e1, rfl, ?_⟩⟩
        unfold IsBlobErr
        rw [he1_eq, hr1, he_eq, hr0]

end keystore2.sw_keyblob
