import Keystore2Verify.Specs.Defs.KmCompat

/-!
# Spec theorem for `wrap_keyblob`

`wrap_keyblob` returns the prefix `SoftKeyMintForV1Blob`, the blob and its HMAC tag, and turns a
failure of `hmac_sha256` into an error with the root cause `HmacSha256Failed`.

Source: "keystore2/src/km_compat.rs"
-/

namespace keystore2.km_compat
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.KmCompat

private lemma extend_from_slice_u8 (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.val.length + s.val.length ≤ Std.Usize.max) :
    ∃ v', alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok v' ∧
      v'.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice
  have h' : v.length + s.length ≤ Std.Usize.max := h
  obtain ⟨l, hl, hlv⟩ :
      ∃ l, List.clone core.clone.CloneU8.clone s.val = ok l ∧ l.val = s.val := by
    have hs := List.clone_spec (clone := core.clone.CloneU8.clone) (l := s.val) (fun _ _ => rfl)
    cases hx : List.clone core.clone.CloneU8.clone s.val <;> rw [hx] at hs <;> simp_all
  simp [h', hl, hlv]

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
  have hn' : keystore2_crypto.HMAC_SHA256_LEN = ok 32#usize := hn
  have hle_max : KEYBLOB_PREFIX.length + keyblob.val.length + 32 ≤ Std.Usize.max := by
    have : Std.Isize.max ≤ (Std.Usize.max : Int) := by
      rcases System.Platform.numBits_eq with h | h <;>
        simp [Std.Isize.max, Std.Usize.max, Std.Isize.numBits, Std.Usize.numBits, h]
    omega
  obtain ⟨i2, hi2, hi2v⟩ : ∃ i2, KEYBLOB_PREFIX.len + keyblob.len = ok i2 ∧
      i2.val = KEYBLOB_PREFIX.length + keyblob.val.length := by
    have hadd := UScalar.add_spec (x := KEYBLOB_PREFIX.len) (y := keyblob.len) (by scalar_tac)
    cases hx : KEYBLOB_PREFIX.len + keyblob.len <;> rw [hx] at hadd <;> simp_all [Slice.len]
  obtain ⟨i4, hi4, _⟩ : ∃ i4, i2 + 32#usize = ok i4 ∧
      i4.val = KEYBLOB_PREFIX.length + keyblob.val.length + 32 := by
    have hadd := UScalar.add_spec (x := i2) (y := 32#usize) (by scalar_tac)
    cases hx : i2 + 32#usize <;> rw [hx] at hadd <;> simp_all
  obtain ⟨r1, hr1, hr1v⟩ := extend_from_slice_u8 (alloc.vec.Vec.with_capacity Std.U8 i4)
    KEYBLOB_PREFIX (by simp [alloc.vec.Vec.with_capacity])
  obtain ⟨r2, hr2, hr2v⟩ := extend_from_slice_u8 r1 keyblob
    (by simp [hr1v, alloc.vec.Vec.with_capacity]; scalar_tac)
  obtain ⟨r, hr, htaglen, herr⟩ := hh KEYBLOB_HMAC_KEY keyblob
  obtain ⟨a, ha⟩ := hargs (toStr "keystore2/src/km_compat.rs:96: failed to calculate HMAC-SHA256")
  obtain ⟨s, hs⟩ := hfmt a
  unfold wrap_keyblob
  simp only [hi2, bind_ok, hn', hi4, hr1, hr2, hr, ha, hs, core.hint.must_use]
  cases r with
  | Ok tag =>
    have htag32 := htaglen tag rfl
    obtain ⟨r3, hr3, hr3v⟩ := extend_from_slice_u8 r2 (alloc.vec.Vec.deref tag)
      (by simp [hr2v, hr1v, alloc.vec.Vec.with_capacity, alloc.vec.Vec.deref, htag32]; omega)
    simp only [hctx.1 tag s, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hr3, WP.spec_ok]
    exact ⟨tag, rfl, by simp [hr3v, hr2v, hr1v, alloc.vec.Vec.with_capacity, alloc.vec.Vec.deref]⟩
  | Err x =>
    obtain ⟨e, he, hroot⟩ := hctx.2 x s
    have hx := herr x rfl
    subst hx
    simp [he, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, hroot]

end keystore2.km_compat
