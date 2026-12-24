/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.EcCrypto.EncryptMessage

/-!
# Regression tests for `ECDHPrivateKey::encrypt_message_spec`

Tests contrasting the previous specification with the exported `encrypt_message_spec`:
1. Wrong-answer rejection directly via `encrypt_message_spec`: rejecting a swapped `(salt, tag)`
   tuple on success and rejecting a mismatched `aes_gcm_encrypt` error when `agree_key` fails.
2. Precondition coverage directly via `encrypt_message_spec`: an early `generate` failure is
   covered even when unreached `generate_salt` fails at the Aeneas `Result` level.
3. Parametric witness showing the test premises are jointly satisfiable.
-/

namespace Keystore2Verify.Tests.EcCrypto.EncryptMessage
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.EcCrypto
open keystore2.ec_crypto.ECDHPrivateKey

/-- Output 5-tuple of `encrypt_message`. -/
private abbrev EncTuple :=
  alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 ×
    alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8

/-- Previous postcondition of `encrypt_message_spec`. -/
private def oldPost (root : anyhow.Error → ErrRoot) (recipient message : Slice Std.U8)
    (result : core.result.Result EncTuple anyhow.Error) : Prop :=
  match result with
  | .Ok (spk, salt, iv, ct, tag) =>
    1 ≤ spk.val.length ∧ spk.val.length ≤ 133 ∧
    salt.val.length = 16 ∧ iv.val.length = 12 ∧
    tag.val.length = 16 ∧ ct.val.length = message.length
  | .Err e' =>
    (∃ e, generate = ok (.Err e) ∧ root e' = root e) ∨
    (∃ k e, generate = ok (.Ok k) ∧ public_key k = ok (.Err e) ∧ root e' = root e) ∨
    (∃ ce, keystore2_crypto.generate_salt = ok (.Err ce) ∧ root e' = ErrRoot.crypto ce) ∨
    (∃ k spk salt e, generate = ok (.Ok k) ∧ public_key k = ok (.Ok spk) ∧
      keystore2_crypto.generate_salt = ok (.Ok salt) ∧
      agree_key k (alloc.vec.Vec.deref salt) recipient (alloc.vec.Vec.deref spk) recipient
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Err e) ∧ root e' = root e) ∨
    (∃ ks ce, keystore2_crypto.aes_gcm_encrypt message ks = ok (.Err ce) ∧
      root e' = ErrRoot.crypto ce)

/-- Against the old specification: swapping the 16-byte `salt` and 16-byte `tag`
still satisfies `oldPost` because `oldPost` checks only lengths. -/
theorem old_post_accepts_swapped_salt_tag (root : anyhow.Error → ErrRoot)
    (recipient message : Slice Std.U8)
    (spk salt iv ct tag : alloc.vec.Vec Std.U8)
    (hspk1 : 1 ≤ spk.val.length) (hspk2 : spk.val.length ≤ 133)
    (hsalt : salt.val.length = 16) (hiv : iv.val.length = 12)
    (htag : tag.val.length = 16) (hct : ct.val.length = message.length) :
    oldPost root recipient message (.Ok (spk, tag, iv, ct, salt)) :=
  ⟨hspk1, hspk2, htag, hiv, hsalt, hct⟩

/-- Direct application of `encrypt_message_spec`: when `generate_salt` returns `salt` and
`salt ≠ tag`, `encrypt_message` rejects any swapped tuple `(spk, tag, iv, ct, salt)`. -/
theorem new_post_rejects_swapped_salt_tag_from_spec
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec) (h_fmt : AllocFmtFormatSpec)
    (h_c82 : ExternalsMore.AnyWalkedCtxSpec walks root ec_crypto.ECDHPrivateKey)
    (h_c83 : ExternalsMore.AnyWalkedCtxSpec walks root (alloc.vec.Vec Std.U8))
    (h_c84 : CryptoCtxSpec root (alloc.vec.Vec Std.U8))
    (h_c93 : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (h_c95 : CryptoCtxSpec root
      (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8))
    (h_oct : EcPointPointToOctSpec)
    (h_salt_len : KeystoreCryptoGenerateSaltSpec)
    (h_aes_len : AesGcmEncryptSpec)
    (recipient message : Slice Std.U8)
    (salt tag : alloc.vec.Vec Std.U8)
    (h_gen : ∃ r, generate = ok r ∧ ∀ e, r = .Err e → walks e)
    (h_pk : ∀ k, generate = ok (.Ok k) →
      ∃ r, public_key k = ok r ∧ ∀ e, r = .Err e → walks e)
    (hsalt : keystore2_crypto.generate_salt = ok (.Ok salt))
    (h_agree : ∀ k spk s, generate = ok (.Ok k) → public_key k = ok (.Ok spk) →
      keystore2_crypto.generate_salt = ok (.Ok s) →
      ∃ r, agree_key k (alloc.vec.Vec.deref s) recipient (alloc.vec.Vec.deref spk) recipient
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok r ∧ ∀ e, r = .Err e → walks e)
    (h_aes : ∀ k spk s key, generate = ok (.Ok k) → public_key k = ok (.Ok spk) →
      keystore2_crypto.generate_salt = ok (.Ok s) →
      agree_key k (alloc.vec.Vec.deref s) recipient (alloc.vec.Vec.deref spk) recipient
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) →
      ∃ ks r, zvecDeref key = ok ks ∧ keystore2_crypto.aes_gcm_encrypt message ks = ok r)
    (hne : salt ≠ tag) :
    encrypt_message recipient message ⦃ fun res =>
      ∀ spk iv ct, res ≠ .Ok (spk, tag, iv, ct, salt) ⦄ := by
  have hspec := encrypt_message_spec walks root h_args h_fmt h_c82 h_c83 h_c84 h_c93 h_c95
    h_oct h_salt_len h_aes_len recipient message h_gen h_pk
    (fun _ _ _ _ => ⟨.Ok salt, hsalt⟩) h_agree h_aes
  refine WP.spec_mono hspec ?_
  intro res hpost spk iv ct hswap
  subst hswap
  obtain ⟨⟨_, _, _, _, _, hs, _⟩, _⟩ := hpost
  rw [hsalt] at hs
  exact hne (by cases Result.ok_injective hs; rfl)

/-- Against the old specification: when `aes_gcm_encrypt` fails on some slice `ks`,
`oldPost` accepts an `EncryptionFailed` error even if `agree_key` failed earlier. -/
theorem old_post_accepts_wrong_err_on_agree_err (root : anyhow.Error → ErrRoot)
    (recipient message ks : Slice Std.U8) (eWrong : anyhow.Error)
    (hr : root eWrong = ErrRoot.crypto keystore2_crypto.error.Error.EncryptionFailed)
    (haes : keystore2_crypto.aes_gcm_encrypt message ks =
      ok (.Err keystore2_crypto.error.Error.EncryptionFailed)) :
    oldPost root recipient message (.Err eWrong) :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨ks, keystore2_crypto.error.Error.EncryptionFailed, haes, hr⟩)))

/-- Direct application of `encrypt_message_spec`: when `generate`, `public_key`, and
`generate_salt` succeed and `agree_key` fails with `eAgree`, `encrypt_message` returns `Err e'`
with `root e' = root eAgree` (rejecting any distinct error root). -/
theorem new_post_pins_agree_err_from_spec
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec) (h_fmt : AllocFmtFormatSpec)
    (h_c82 : ExternalsMore.AnyWalkedCtxSpec walks root ec_crypto.ECDHPrivateKey)
    (h_c83 : ExternalsMore.AnyWalkedCtxSpec walks root (alloc.vec.Vec Std.U8))
    (h_c84 : CryptoCtxSpec root (alloc.vec.Vec Std.U8))
    (h_c93 : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (h_c95 : CryptoCtxSpec root
      (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8))
    (h_oct : EcPointPointToOctSpec)
    (h_salt_len : KeystoreCryptoGenerateSaltSpec)
    (h_aes_len : AesGcmEncryptSpec)
    (recipient message : Slice Std.U8) (k : ec_crypto.ECDHPrivateKey)
    (spk salt : alloc.vec.Vec Std.U8) (eAgree : anyhow.Error)
    (hgen : generate = ok (.Ok k)) (hpk : public_key k = ok (.Ok spk))
    (hsalt : keystore2_crypto.generate_salt = ok (.Ok salt))
    (hagree : agree_key k (alloc.vec.Vec.deref salt) recipient (alloc.vec.Vec.deref spk)
      recipient keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Err eAgree))
    (hwalk : walks eAgree) :
    encrypt_message recipient message ⦃ fun res =>
      ∃ e', res = .Err e' ∧ root e' = root eAgree ⦄ := by
  have hspec := encrypt_message_spec walks root h_args h_fmt h_c82 h_c83 h_c84 h_c93 h_c95
    h_oct h_salt_len h_aes_len recipient message
    ⟨.Ok k, hgen, fun _ h => by cases h⟩
    (fun k' h => by
      rw [hgen] at h; cases Result.ok_injective h
      exact ⟨.Ok spk, hpk, fun _ he => by cases he⟩)
    (fun _ _ _ _ => ⟨.Ok salt, hsalt⟩)
    (fun k' spk' salt' hg hp hs => by
      rw [hgen] at hg; cases Result.ok_injective hg
      rw [hpk] at hp; cases Result.ok_injective hp
      rw [hsalt] at hs; cases Result.ok_injective hs
      exact ⟨.Err eAgree, hagree, fun _ he => by cases he; exact hwalk⟩)
    (fun k' spk' salt' _ hg hp hs ha => by
      rw [hgen] at hg; cases Result.ok_injective hg
      rw [hpk] at hp; cases Result.ok_injective hp
      rw [hsalt] at hs; cases Result.ok_injective hs
      rw [hagree] at ha; cases Result.ok_injective ha)
  refine WP.spec_mono hspec ?_
  intro res hpost
  cases res with
  | Ok tup =>
    rcases tup with ⟨spk', salt', iv', ct', tag'⟩
    obtain ⟨⟨k', _, _, hg, hp, hs, ha, _⟩, _⟩ := hpost
    rw [hgen] at hg; cases Result.ok_injective hg
    rw [hpk] at hp; cases Result.ok_injective hp
    rw [hsalt] at hs; cases Result.ok_injective hs
    rw [hagree] at ha; cases Result.ok_injective ha
  | Err e' =>
    rcases hpost with
      ⟨_, hg, _⟩ | ⟨_, _, hg, hp, _⟩ | ⟨_, _, _, hg, hp, hs, _⟩ |
      ⟨_, _, _, e, hg, hp, hs, ha, hr⟩ | ⟨_, _, _, _, _, _, hg, hp, hs, ha, _⟩
    · rw [hgen] at hg; cases Result.ok_injective hg
    · rw [hgen] at hg; cases Result.ok_injective hg
      rw [hpk] at hp; cases Result.ok_injective hp
    · rw [hsalt] at hs; cases Result.ok_injective hs
    · rw [hgen] at hg; cases Result.ok_injective hg
      rw [hpk] at hp; cases Result.ok_injective hp
      rw [hsalt] at hs; cases Result.ok_injective hs
      rw [hagree] at ha; cases Result.ok_injective ha
      exact ⟨e', rfl, hr⟩
    · rw [hgen] at hg; cases Result.ok_injective hg
      rw [hpk] at hp; cases Result.ok_injective hp
      rw [hsalt] at hs; cases Result.ok_injective hs
      rw [hagree] at ha; cases Result.ok_injective ha

/-- Against the old specification: requiring `generate_salt` unconditionally rejects
an early `generate` failure when `generate_salt` fails. -/
theorem old_pre_rejects_early_gen_err
    (hfail : keystore2_crypto.generate_salt = fail Error.panic) :
    ¬ (∃ r, keystore2_crypto.generate_salt = ok r) := by
  rintro ⟨r, hr⟩
  rw [hfail] at hr
  simp only [Result.fail, vis_not_ok] at hr

/-- Direct application of `encrypt_message_spec`: when `generate` returns `Err eGen`,
`encrypt_message_spec` still applies and proves `Err e'` with `root e' = root eGen` even if
unreached `generate_salt` fails with `fail Error.panic`. -/
theorem new_pre_accepts_early_gen_err_from_spec
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec) (h_fmt : AllocFmtFormatSpec)
    (h_c82 : ExternalsMore.AnyWalkedCtxSpec walks root ec_crypto.ECDHPrivateKey)
    (h_c83 : ExternalsMore.AnyWalkedCtxSpec walks root (alloc.vec.Vec Std.U8))
    (h_c84 : CryptoCtxSpec root (alloc.vec.Vec Std.U8))
    (h_c93 : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (h_c95 : CryptoCtxSpec root
      (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8))
    (h_oct : EcPointPointToOctSpec)
    (h_salt_len : KeystoreCryptoGenerateSaltSpec)
    (h_aes_len : AesGcmEncryptSpec)
    (recipient message : Slice Std.U8) (eGen : anyhow.Error)
    (hgen : generate = ok (.Err eGen)) (hwalk : walks eGen) :
    encrypt_message recipient message ⦃ fun res =>
      ∃ e', res = .Err e' ∧ root e' = root eGen ⦄ := by
  have hspec := encrypt_message_spec walks root h_args h_fmt h_c82 h_c83 h_c84 h_c93 h_c95
    h_oct h_salt_len h_aes_len recipient message
    ⟨.Err eGen, hgen, fun _ h => by cases h; exact hwalk⟩
    (fun _ hg => by rw [hgen] at hg; cases Result.ok_injective hg)
    (fun _ _ hg _ => by rw [hgen] at hg; cases Result.ok_injective hg)
    (fun _ _ _ hg _ _ => by rw [hgen] at hg; cases Result.ok_injective hg)
    (fun _ _ _ _ hg _ _ _ => by rw [hgen] at hg; cases Result.ok_injective hg)
  refine WP.spec_mono hspec ?_
  intro res hpost
  cases res with
  | Ok tup =>
    rcases tup with ⟨_, _, _, _, _⟩
    obtain ⟨⟨_, _, _, hg, _⟩, _⟩ := hpost
    rw [hgen] at hg; cases Result.ok_injective hg
  | Err e' =>
    rcases hpost with
      ⟨_, hg, hr⟩ | ⟨_, _, hg, _⟩ | ⟨_, _, _, hg, _⟩ | ⟨_, _, _, _, hg, _⟩ |
      ⟨_, _, _, _, _, _, hg, _⟩
    · rw [hgen] at hg; cases Result.ok_injective hg; exact ⟨e', rfl, hr⟩
    · rw [hgen] at hg; cases Result.ok_injective hg
    · rw [hgen] at hg; cases Result.ok_injective hg
    · rw [hgen] at hg; cases Result.ok_injective hg
    · rw [hgen] at hg; cases Result.ok_injective hg

/-- Parametric witness showing that the test premises (distinct 16-byte `salt` and
`tag`, 65-byte `spk`, 12-byte `iv`, 4-byte `ct`, distinct error roots, and a
failing unreached `generate_salt`) are jointly satisfiable. -/
theorem encrypt_message_test_premises_satisfiable :
    ∃ (spk salt iv ct tag : List Std.U8)
      (saltFail : Result (core.result.Result (List Std.U8) keystore2_crypto.error.Error)),
      1 ≤ spk.length ∧ spk.length ≤ 133 ∧
      salt.length = 16 ∧ iv.length = 12 ∧ tag.length = 16 ∧ ct.length = 4 ∧
      salt ≠ tag ∧
      ErrRoot.crypto keystore2_crypto.error.Error.EncryptionFailed ≠
        ErrRoot.crypto keystore2_crypto.error.Error.ECDHComputeKeyFailed ∧
      saltFail = fail Error.panic :=
  ⟨List.replicate 65 4#u8, List.replicate 16 17#u8, List.replicate 12 3#u8,
   List.replicate 4 9#u8, List.replicate 16 34#u8, fail Error.panic,
   by simp only [List.length_replicate]; omega,
   by simp only [List.length_replicate]; omega,
   by simp only [List.length_replicate],
   by simp only [List.length_replicate],
   by simp only [List.length_replicate],
   by simp only [List.length_replicate],
   (by decide),
   (by intro h; injection h with h; cases h),
   rfl⟩

end Keystore2Verify.Tests.EcCrypto.EncryptMessage
