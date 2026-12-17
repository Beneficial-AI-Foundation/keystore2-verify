/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.KmCompat
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `wrap_keyblob`

`wrap_keyblob` returns the prefix `SoftKeyMintForV1Blob`, the blob and its HMAC tag, and turns a
failure of `hmac_sha256` into an error with the root cause `HmacSha256Failed`.

Source: "keystore2/src/km_compat.rs"
-/

namespace keystore2.km_compat
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.KmCompat Keystore2Verify.SpecStyle
open Keystore2Verify.StepAdapters

@[local step]
private theorem extend_from_slice_u8_spec (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.length + s.length ≤ Std.Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ (v' : alloc.vec.Vec Std.U8) =>
      v'.val = v.val ++ s.val ∧ v'.length = v.length + s.length ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  simp only [h, ↓reduceDIte]
  have hl := List.clone_spec (clone := core.clone.CloneU8.clone) (l := s.val) (fun _ _ => rfl)
  step with hl as ⟨l, hl_val, _⟩
  refine ⟨?_, ?_⟩
  · simp only [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val, hl_val]
  · simp only [alloc.vec.Vec.length, alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val,
      hl_val, List.length_append, Slice.length]

/-- **Spec theorem for `keystore2::km_compat::wrap_keyblob`**

conditional: if `hmac_sha256` of the wrapper key and `keyblob` returns the tag `tag`, then
`wrap_keyblob` returns the prefix `SoftKeyMintForV1Blob`, then `keyblob`, then `tag`. If
`hmac_sha256` returns an error `x`, then `wrap_keyblob` returns an error whose root cause is the
crypto error `HmacSha256Failed` (the one error that `hmac_sha256` returns). The message of the error
is not stated (message text not specified, idealisation I6).
Hypotheses: the assumptions `AllocFmtFormatSpec` and `CoreFmtArgumentsFromStrNonconstSpec` (in
the Rust source the error message is built before the result of `hmac_sha256` is examined) and
the assumption `CryptoCtxSpec` about `context`; the assumption that `HMAC_SHA256_LEN`, which
sizes the buffer, is 32; the assumption about `hmac_sha256`, which gives a tag of 32 bytes; that
the buffer of `20 + keyblob.len() + 32` bytes is at most `isize::MAX` bytes (above that,
`Vec::with_capacity` panics with a capacity overflow, which the model does not represent:
idealisation I5). Both paths call every one of these functions.
Intent: the doc comment and body of `wrap_keyblob` (km_compat.rs:88-99) with `HMAC_SHA256_LEN` = 32
(keystore2/src/crypto/lib.rs:43): the buffer holds the prefix, the blob and a 32-byte tag.
Intent: the doc comment and body of `wrap_keyblob` (km_compat.rs:88-99): a failure of the HMAC is
passed to the caller with a context; `hmac_sha256` reports a failed BoringSSL call as
`HmacSha256Failed` (keystore2/src/crypto/lib.rs:93-94). -/
@[step]
theorem wrap_keyblob_spec (root : anyhow.Error → ErrRoot) (keyblob : Slice Std.U8)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : CryptoCtxSpec root (alloc.vec.Vec Std.U8))
    (hn : HmacSha256LenSpec) (hh : HmacSha256Spec)
    (hcap : KEYBLOB_PREFIX.length + keyblob.val.length + 32 ≤ Std.Isize.max) :
    wrap_keyblob keyblob ⦃ (result : core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) =>
      match result with
      | .Ok v => ∃ tag, keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY keyblob = ok (.Ok tag) ∧
          v.val = KEYBLOB_PREFIX.val ++ keyblob.val ++ tag.val
      | .Err e => ∃ x, keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY keyblob = ok (.Err x) ∧
          root e = ErrRoot.crypto keystore2_crypto.error.Error.HmacSha256Failed ⦄ := by
  have hle_max : KEYBLOB_PREFIX.length + keyblob.val.length + 32 ≤ Std.Usize.max := by
    have : Std.Isize.max ≤ (Std.Usize.max : Int) := by
      rcases System.Platform.numBits_eq with h | h <;>
        simp [Std.Isize.max, Std.Usize.max, Std.Isize.numBits, Std.Usize.numBits, h]
    omega
  have hn_spec : keystore2_crypto.HMAC_SHA256_LEN ⦃ (n : Std.Usize) => n = 32#usize ⦄ :=
    spec_eq_iff_ok.mpr hn
  have hh_spec :
      keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY keyblob ⦃ (r :
          core.result.Result (alloc.vec.Vec Std.U8) keystore2_crypto.error.Error) =>
        keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY keyblob = ok r ∧
        (∀ tag, r = .Ok tag → tag.val.length = 32) ∧
        (∀ x, r = .Err x → x = keystore2_crypto.error.Error.HmacSha256Failed) ⦄ := by
    obtain ⟨r, hr, htaglen, herr⟩ := hh KEYBLOB_HMAC_KEY keyblob
    exact spec_of_ok hr ⟨hr, htaglen, herr⟩
  have hctx_ok : ∀ (tag : alloc.vec.Vec Std.U8) (s : String),
      core.result.Result.Insts.AnyhowContext.context
        (anyhow.context.ext.StdError.Blanket keystore2_crypto.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay (.Ok tag) s
        ⦃ (r : core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) => r = .Ok tag ⦄ :=
    fun tag s => spec_eq_iff_ok.mpr (hctx.1 tag s)
  have hctx_err : ∀ (x : keystore2_crypto.error.Error) (s : String),
      core.result.Result.Insts.AnyhowContext.context
        (anyhow.context.ext.StdError.Blanket keystore2_crypto.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay (.Err x) s
        ⦃ (r : core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) =>
          ∃ e, r = .Err e ∧ root e = ErrRoot.crypto x ⦄ := by
    intro x s
    obtain ⟨e, he, hroot⟩ := hctx.2 x s
    exact spec_of_ok he ⟨e, rfl, hroot⟩
  have hcap_empty : ∀ n, (alloc.vec.Vec.with_capacity Std.U8 n).val = [] :=
    fun _ => by simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from,
      alloc.vec.Vec.val, Slice.from_val]
  have hcap_len : ∀ n, (alloc.vec.Vec.with_capacity Std.U8 n).length = 0 :=
    fun n => by rw [alloc.vec.Vec.length, hcap_empty]; rfl
  unfold wrap_keyblob
  step*
  cases r with
  | Ok tag =>
    have htag32 := r_post1 tag rfl
    step as ⟨r1, hr1⟩
    subst hr1
    step as ⟨cf, hcf⟩
    subst hcf
    step*
    · rw [result2_post1, result1_post1, hcap_len]
      have hlen_t : (alloc.vec.Vec.deref tag).length = 32 := by
        simpa [alloc.vec.Vec.deref, Slice.length] using htag32
      scalar_tac
    · refine ⟨tag, r_post, ?_⟩
      rw [result3_post, result2_post, result1_post, hcap_empty]
      simp only [List.nil_append, List.append_assoc, alloc.vec.Vec.deref, Slice.from_val]
  | Err x =>
    have hx := r_post2 x rfl
    subst hx
    step as ⟨r1, e, hr1, hroot⟩
    subst hr1
    step as ⟨cf, hcf⟩
    subst hcf
    step*
    · exact e
    · rfl
    · subst result_post
      exact ⟨_, r_post, hroot⟩

end keystore2.km_compat
