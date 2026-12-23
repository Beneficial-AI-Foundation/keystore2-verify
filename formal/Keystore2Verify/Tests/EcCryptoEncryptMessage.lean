/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.EcCrypto.EncryptMessage

/-!
# Regression tests for `ECDHPrivateKey::encrypt_message_spec`

Tests contrasting the previous and strengthened specifications of `encrypt_message`:
1. Wrong-answer rejection: a swapped `(salt, tag)` tuple on success and a mismatched
   `aes_gcm_encrypt` error when `agree_key` fails earlier.
2. Precondition coverage: an early `generate` failure when unreached `generate_salt`
   fails at the Aeneas `Result` level.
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

/-- Strengthened postcondition of `encrypt_message_spec`. -/
private def newPost (root : anyhow.Error → ErrRoot) (recipient message : Slice Std.U8)
    (result : core.result.Result EncTuple anyhow.Error) : Prop :=
  match result with
  | .Ok (spk, salt, iv, ct, tag) =>
    (∃ k key ks,
      generate = ok (.Ok k) ∧
      public_key k = ok (.Ok spk) ∧
      keystore2_crypto.generate_salt = ok (.Ok salt) ∧
      agree_key k (alloc.vec.Vec.deref salt) recipient (alloc.vec.Vec.deref spk) recipient
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) ∧
      zvecDeref key = ok ks ∧
      keystore2_crypto.aes_gcm_encrypt message ks = ok (.Ok (ct, iv, tag))) ∧
    1 ≤ spk.val.length ∧ spk.val.length ≤ 133 ∧
    salt.val.length = 16 ∧ iv.val.length = 12 ∧
    tag.val.length = 16 ∧ ct.val.length = message.length
  | .Err e' =>
    (∃ e, generate = ok (.Err e) ∧ root e' = root e) ∨
    (∃ k e, generate = ok (.Ok k) ∧ public_key k = ok (.Err e) ∧ root e' = root e) ∨
    (∃ k spk ce, generate = ok (.Ok k) ∧ public_key k = ok (.Ok spk) ∧
      keystore2_crypto.generate_salt = ok (.Err ce) ∧ root e' = ErrRoot.crypto ce) ∨
    (∃ k spk salt e, generate = ok (.Ok k) ∧ public_key k = ok (.Ok spk) ∧
      keystore2_crypto.generate_salt = ok (.Ok salt) ∧
      agree_key k (alloc.vec.Vec.deref salt) recipient (alloc.vec.Vec.deref spk) recipient
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Err e) ∧ root e' = root e) ∨
    (∃ k spk salt key ks ce, generate = ok (.Ok k) ∧ public_key k = ok (.Ok spk) ∧
      keystore2_crypto.generate_salt = ok (.Ok salt) ∧
      agree_key k (alloc.vec.Vec.deref salt) recipient (alloc.vec.Vec.deref spk) recipient
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) ∧
      zvecDeref key = ok ks ∧
      keystore2_crypto.aes_gcm_encrypt message ks = ok (.Err ce) ∧ root e' = ErrRoot.crypto ce)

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

/-- Against the new specification: when `generate_salt` returns `salt` and
`tag ≠ salt`, `newPost` rejects the swapped tuple `(spk, tag, iv, ct, salt)`. -/
theorem new_post_rejects_swapped_salt_tag (root : anyhow.Error → ErrRoot)
    (recipient message : Slice Std.U8)
    (spk salt iv ct tag : alloc.vec.Vec Std.U8)
    (hsalt : keystore2_crypto.generate_salt = ok (.Ok salt))
    (hne : salt ≠ tag) :
    ¬ newPost root recipient message (.Ok (spk, tag, iv, ct, salt)) := by
  rintro ⟨⟨_, _, _, _, _, hs, _⟩, _⟩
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

/-- Against the new specification: when `generate`, `public_key`, and `generate_salt`
succeed and `agree_key` fails with `eAgree`, `newPost` rejects an error whose root
differs from `root eAgree`. -/
theorem new_post_rejects_wrong_err_on_agree_err (root : anyhow.Error → ErrRoot)
    (recipient message : Slice Std.U8) (k : ec_crypto.ECDHPrivateKey)
    (spk salt : alloc.vec.Vec Std.U8) (eAgree eWrong : anyhow.Error)
    (hgen : generate = ok (.Ok k)) (hpk : public_key k = ok (.Ok spk))
    (hsalt : keystore2_crypto.generate_salt = ok (.Ok salt))
    (hagree : agree_key k (alloc.vec.Vec.deref salt) recipient (alloc.vec.Vec.deref spk)
      recipient keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Err eAgree))
    (hne : root eWrong ≠ root eAgree) :
    ¬ newPost root recipient message (.Err eWrong) := by
  rintro (⟨_, hg, _⟩ | ⟨_, _, hg, hp, _⟩ | ⟨_, _, _, hg, hp, hs, _⟩ |
    ⟨_, _, _, e, hg, hp, hs, ha, hr⟩ | ⟨_, _, _, _, _, _, hg, hp, hs, ha, _⟩)
  · rw [hgen] at hg; cases Result.ok_injective hg
  · rw [hgen] at hg; cases Result.ok_injective hg
    rw [hpk] at hp; cases Result.ok_injective hp
  · rw [hsalt] at hs; cases Result.ok_injective hs
  · rw [hgen] at hg; cases Result.ok_injective hg
    rw [hpk] at hp; cases Result.ok_injective hp
    rw [hsalt] at hs; cases Result.ok_injective hs
    rw [hagree] at ha; cases Result.ok_injective ha
    exact hne hr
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

/-- Against the new specification: when `generate` returns `Err`, the
reachability-guarded `generate_salt` hypothesis holds vacuously. -/
theorem new_pre_accepts_early_gen_err (eGen : anyhow.Error)
    (hgen : generate = ok (.Err eGen)) :
    ∀ k spk, generate = ok (.Ok k) → public_key k = ok (.Ok spk) →
      ∃ r, keystore2_crypto.generate_salt = ok r := by
  intro k _ hg
  rw [hgen] at hg
  cases Result.ok_injective hg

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
