/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.EcCrypto.DecryptMessage

/-!
# Regression tests for `ECDHPrivateKey::decrypt_message_spec`

Tests contrasting the previous specification with the exported `decrypt_message_spec`:
1. Wrong-answer rejection directly via `decrypt_message_spec`: rejecting an `Ok` plaintext when
   both `Current` and `LegacyTruncated` decryptions fail with `InvalidIvLength`, and pinning the
   exact `Ok pGood` plaintext when `Current` decryption succeeds (rejecting any `pBad ≠ pGood`).
2. Precondition coverage directly via `decrypt_message_spec`: an early `public_key` failure is
   covered even when unreached `aes_gcm_decrypt` fails at the Aeneas `Result` level.
3. Parametric witness showing the test premises are jointly satisfiable.
-/

namespace Keystore2Verify.Tests.EcCrypto.DecryptMessage
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.EcCrypto
open keystore2.ec_crypto.ECDHPrivateKey

/-- Previous postcondition of `decrypt_message_spec`. -/
private def oldPost (root : anyhow.Error → ErrRoot) (self : ec_crypto.ECDHPrivateKey)
    (sender salt iv ciphertext tag : Slice Std.U8)
    (result : core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) : Prop :=
  match result with
  | .Ok p => ∃ s, zvecDeref p = ok s ∧ s.length = ciphertext.length
  | .Err e' =>
    public_key self = ok (.Err e') ∨
    (∃ rpk e, public_key self = ok (.Ok rpk) ∧
      agree_key self salt sender sender (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Err e) ∧
      root e' = root e) ∨
    (∃ rpk e, public_key self = ok (.Ok rpk) ∧
      agree_key self salt sender sender (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.LegacyTruncated = ok (.Err e) ∧
      root e' = root e) ∨
    (∃ ks ce, keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = ok (.Err ce) ∧
      root e' = ErrRoot.crypto ce)

/-- Against the old specification: even when `aes_gcm_decrypt` rejects an invalid IV
for every key, `oldPost` accepts an `Ok` plaintext matching `ciphertext.length`. -/
theorem old_post_accepts_ok_on_invalid_iv (root : anyhow.Error → ErrRoot)
    (self : ec_crypto.ECDHPrivateKey) (sender salt iv ciphertext tag : Slice Std.U8)
    (fakePlain : keystore2_crypto.zvec.ZVec) (s : Slice Std.U8)
    (hd : zvecDeref fakePlain = ok s) (hl : s.length = ciphertext.length) :
    oldPost root self sender salt iv ciphertext tag (.Ok fakePlain) :=
  ⟨s, hd, hl⟩

/-- Direct application of `decrypt_message_spec`: when `aes_gcm_decrypt` returns
`InvalidIvLength` for every key slice, `decrypt_message` rejects every `Ok` result. -/
theorem new_post_rejects_ok_on_invalid_iv_from_spec
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec) (h_fmt : AllocFmtFormatSpec)
    (h_c : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (h_c131 : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (h_len : AesGcmDecryptSpec)
    (self : ec_crypto.ECDHPrivateKey) (sender salt iv ciphertext tag : Slice Std.U8)
    (h_pk : ∃ r, public_key self = ok r)
    (h_agree_cur : ∀ rpk, public_key self = ok (.Ok rpk) →
      ∃ r, agree_key self salt sender sender (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok r ∧
        ∀ e, r = .Err e → walks e)
    (h_dec_cur : ∀ rpk key, public_key self = ok (.Ok rpk) →
      agree_key self salt sender sender (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) →
      ∃ ks, zvecDeref key = ok ks)
    (h_agree_leg : ∀ rpk key ks e1, public_key self = ok (.Ok rpk) →
      agree_key self salt sender sender (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) →
      zvecDeref key = ok ks →
      keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = ok (.Err e1) →
      ∃ r, agree_key self salt sender sender (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.LegacyTruncated = ok r ∧
        ∀ e, r = .Err e → walks e)
    (h_dec_leg : ∀ rpk key ks e1 key2, public_key self = ok (.Ok rpk) →
      agree_key self salt sender sender (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) →
      zvecDeref key = ok ks →
      keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = ok (.Err e1) →
      agree_key self salt sender sender (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.LegacyTruncated = ok (.Ok key2) →
      ∃ ks2, zvecDeref key2 = ok ks2)
    (hinv : ∀ ks, keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks =
      ok (.Err keystore2_crypto.error.Error.InvalidIvLength)) :
    decrypt_message self sender salt iv ciphertext tag ⦃ fun res =>
      ∀ fakePlain, res ≠ .Ok fakePlain ⦄ := by
  have hspec := decrypt_message_spec walks root h_args h_fmt h_c h_c131 h_len
    self sender salt iv ciphertext tag h_pk h_agree_cur
    (fun rpk key hp ha =>
      let ⟨ks, hks⟩ := h_dec_cur rpk key hp ha
      ⟨ks, .Err .InvalidIvLength, hks, hinv ks⟩)
    h_agree_leg
    (fun rpk key ks e1 key2 hp ha hks hd hl =>
      let ⟨ks2, hks2⟩ := h_dec_leg rpk key ks e1 key2 hp ha hks hd hl
      ⟨ks2, .Err .InvalidIvLength, hks2, hinv ks2⟩)
  refine WP.spec_mono hspec ?_
  intro res hpost fakePlain hok
  subst hok
  rcases hpost.1 with ⟨_, _, ks, _, _, _, hdec⟩ | ⟨_, _, _, _, _, ks2, _, _, _, _, _, _, hdec⟩
  · rw [hinv ks] at hdec; cases Result.ok_injective hdec
  · rw [hinv ks2] at hdec; cases Result.ok_injective hdec

/-- Against the old specification: when `Current` decryption yields `pGood`,
`oldPost` still accepts any distinct same-length `pBad`. -/
theorem old_post_accepts_wrong_plaintext (root : anyhow.Error → ErrRoot)
    (self : ec_crypto.ECDHPrivateKey) (sender salt iv ciphertext tag : Slice Std.U8)
    (pBad : keystore2_crypto.zvec.ZVec) (sBad : Slice Std.U8)
    (hd : zvecDeref pBad = ok sBad) (hl : sBad.length = ciphertext.length) :
    oldPost root self sender salt iv ciphertext tag (.Ok pBad) :=
  ⟨sBad, hd, hl⟩

/-- Direct application of `decrypt_message_spec`: when `Current` decryption succeeds with `pGood`,
`decrypt_message` returns `Ok pGood` and rejects every `pBad ≠ pGood`. -/
theorem new_post_pins_current_plaintext_from_spec
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec) (h_fmt : AllocFmtFormatSpec)
    (h_c : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (h_c131 : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (h_len : AesGcmDecryptSpec)
    (self : ec_crypto.ECDHPrivateKey) (sender salt iv ciphertext tag : Slice Std.U8)
    (rpk : alloc.vec.Vec Std.U8) (key pGood : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8)
    (hpk : public_key self = ok (.Ok rpk))
    (ha : agree_key self salt sender sender (alloc.vec.Vec.deref rpk)
      keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key))
    (hks : zvecDeref key = ok ks)
    (hdec : keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = ok (.Ok pGood)) :
    decrypt_message self sender salt iv ciphertext tag ⦃ fun res =>
      res = .Ok pGood ∧ ∀ pBad, pGood ≠ pBad → res ≠ .Ok pBad ⦄ := by
  have hspec := decrypt_message_spec walks root h_args h_fmt h_c h_c131 h_len
    self sender salt iv ciphertext tag
    ⟨.Ok rpk, hpk⟩
    (fun rpk' h => by
      rw [hpk] at h; cases Result.ok_injective h
      exact ⟨.Ok key, ha, fun _ he => by cases he⟩)
    (fun rpk' key' hp ha' => by
      rw [hpk] at hp; cases Result.ok_injective hp
      rw [ha] at ha'; cases Result.ok_injective ha'
      exact ⟨ks, .Ok pGood, hks, hdec⟩)
    (fun rpk' key' ks' _ hp ha' hks' hd' => by
      rw [hpk] at hp; cases Result.ok_injective hp
      rw [ha] at ha'; cases Result.ok_injective ha'
      rw [hks] at hks'; cases Result.ok_injective hks'
      rw [hdec] at hd'; cases Result.ok_injective hd')
    (fun rpk' key' ks' _ _ hp ha' hks' hd' _ => by
      rw [hpk] at hp; cases Result.ok_injective hp
      rw [ha] at ha'; cases Result.ok_injective ha'
      rw [hks] at hks'; cases Result.ok_injective hks'
      rw [hdec] at hd'; cases Result.ok_injective hd')
  refine WP.spec_mono hspec ?_
  intro res hpost
  cases res with
  | Ok p =>
    rcases hpost.1 with
      ⟨rpk', key', ks', hpk', ha', hks', hdec'⟩ |
      ⟨rpk', key', ks', _, _, _, hpk', ha', hks', hdec', _⟩
    · rw [hpk] at hpk'; cases Result.ok_injective hpk'
      rw [ha] at ha'; cases Result.ok_injective ha'
      rw [hks] at hks'; cases Result.ok_injective hks'
      rw [hdec] at hdec'; cases Result.ok_injective hdec'
      exact ⟨rfl, fun pBad hne h => by cases h; exact hne rfl⟩
    · rw [hpk] at hpk'; cases Result.ok_injective hpk'
      rw [ha] at ha'; cases Result.ok_injective ha'
      rw [hks] at hks'; cases Result.ok_injective hks'
      rw [hdec] at hdec'; cases Result.ok_injective hdec'
  | Err e' =>
    exfalso
    rcases hpost with
      h1 | ⟨rpk', _, h1, ha', _⟩ | ⟨rpk', key', ks', _, _, h1, ha', hks', hd', _⟩ |
      ⟨rpk', key', ks', _, _, _, _, h1, ha', hks', hd', _⟩
    · rw [hpk] at h1; cases Result.ok_injective h1
    · rw [hpk] at h1; cases Result.ok_injective h1
      rw [ha] at ha'; cases Result.ok_injective ha'
    · rw [hpk] at h1; cases Result.ok_injective h1
      rw [ha] at ha'; cases Result.ok_injective ha'
      rw [hks] at hks'; cases Result.ok_injective hks'
      rw [hdec] at hd'; cases Result.ok_injective hd'
    · rw [hpk] at h1; cases Result.ok_injective h1
      rw [ha] at ha'; cases Result.ok_injective ha'
      rw [hks] at hks'; cases Result.ok_injective hks'
      rw [hdec] at hd'; cases Result.ok_injective hd'

/-- Against the old specification: requiring `aes_gcm_decrypt` for every key rejects
an early `public_key` failure when `aes_gcm_decrypt` fails. -/
theorem old_pre_rejects_early_pk_err (ciphertext iv tag : Slice Std.U8)
    (key : keystore2_crypto.zvec.ZVec) (ks : Slice Std.U8)
    (hks : zvecDeref key = ok ks)
    (hfail : keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = fail Error.panic) :
    ¬ (∀ k, ∃ ks' r, zvecDeref k = ok ks' ∧
      keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks' = ok r) := by
  intro hall
  obtain ⟨ks', r, hks', hr⟩ := hall key
  rw [hks] at hks'; have := Result.ok_injective hks'; subst this
  rw [hfail] at hr
  simp only [Result.fail, vis_not_ok] at hr

/-- Direct application of `decrypt_message_spec`: when `public_key` returns `Err ePk`,
`decrypt_message_spec` still applies and proves `res = .Err ePk` even if unreached
`aes_gcm_decrypt` fails with `fail Error.panic`. -/
theorem new_pre_accepts_early_pk_err_from_spec
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec) (h_fmt : AllocFmtFormatSpec)
    (h_c : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (h_c131 : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (h_len : AesGcmDecryptSpec)
    (self : ec_crypto.ECDHPrivateKey) (sender salt iv ciphertext tag : Slice Std.U8)
    (ePk : anyhow.Error) (hpk : public_key self = ok (.Err ePk)) :
    decrypt_message self sender salt iv ciphertext tag ⦃ fun res => res = .Err ePk ⦄ := by
  have hspec := decrypt_message_spec walks root h_args h_fmt h_c h_c131 h_len
    self sender salt iv ciphertext tag
    ⟨.Err ePk, hpk⟩
    (fun _ h => by rw [hpk] at h; cases Result.ok_injective h)
    (fun _ _ h _ => by rw [hpk] at h; cases Result.ok_injective h)
    (fun _ _ _ _ h _ _ _ => by rw [hpk] at h; cases Result.ok_injective h)
    (fun _ _ _ _ _ h _ _ _ _ => by rw [hpk] at h; cases Result.ok_injective h)
  refine WP.spec_mono hspec ?_
  intro res hpost
  cases res with
  | Ok _ =>
    rcases hpost.1 with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, h1, _⟩
    · rw [hpk] at h1; cases Result.ok_injective h1
    · rw [hpk] at h1; cases Result.ok_injective h1
  | Err e' =>
    rcases hpost with
      h1 | ⟨_, _, h1, _⟩ | ⟨_, _, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, _, h1, _⟩
    · rw [hpk] at h1; cases Result.ok_injective h1; rfl
    · rw [hpk] at h1; cases Result.ok_injective h1
    · rw [hpk] at h1; cases Result.ok_injective h1
    · rw [hpk] at h1; cases Result.ok_injective h1

/-- Parametric witness showing that the test premises (invalid 11-byte IV producing
`InvalidIvLength`, distinct 4-byte plaintexts `pGood ≠ pBad`, and a failing
unreached `aes_gcm_decrypt`) are jointly satisfiable. -/
theorem decrypt_message_test_premises_satisfiable :
    ∃ (ciphertext ivBad pGood pBad : List Std.U8)
      (decInv : List Std.U8 → Result (core.result.Result (List Std.U8)
        keystore2_crypto.error.Error))
      (decFail : List Std.U8 → Result (core.result.Result (List Std.U8)
        keystore2_crypto.error.Error)),
      ivBad.length = 11 ∧
      pGood.length = ciphertext.length ∧
      pBad.length = ciphertext.length ∧
      pGood ≠ pBad ∧
      (∀ ks, decInv ks = ok (.Err keystore2_crypto.error.Error.InvalidIvLength)) ∧
      decFail [0#u8] = fail Error.panic :=
  ⟨[1#u8, 2#u8, 3#u8, 4#u8], List.replicate 11 0#u8,
   [5#u8, 6#u8, 7#u8, 8#u8], [9#u8, 10#u8, 11#u8, 12#u8],
   fun _ => ok (.Err keystore2_crypto.error.Error.InvalidIvLength),
   fun _ => fail Error.panic,
   (by simp only [List.length_replicate]), rfl, rfl,
   (by decide),
   fun _ => rfl, rfl⟩

end Keystore2Verify.Tests.EcCrypto.DecryptMessage
