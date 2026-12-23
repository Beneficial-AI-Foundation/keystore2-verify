/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.EcCrypto.DecryptMessage

/-!
# Regression tests for `ECDHPrivateKey::decrypt_message_spec`

Tests contrasting the previous and strengthened specifications of `decrypt_message`:
1. Wrong-answer rejection: an `Ok` plaintext when both `Current` and `LegacyTruncated`
   decryptions fail with `InvalidIvLength`, and an unlinked same-length plaintext when
   `Current` decryption succeeds.
2. Precondition coverage: an early `public_key` failure when unreached `aes_gcm_decrypt`
   fails at the Aeneas `Result` level.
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

/-- Strengthened postcondition of `decrypt_message_spec`. -/
private def newPost (root : anyhow.Error → ErrRoot) (self : ec_crypto.ECDHPrivateKey)
    (sender salt iv ciphertext tag : Slice Std.U8)
    (result : core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) : Prop :=
  match result with
  | .Ok p =>
    ((∃ rpk key ks,
        public_key self = ok (.Ok rpk) ∧
        agree_key self salt sender sender (alloc.vec.Vec.deref rpk)
          keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) ∧
        zvecDeref key = ok ks ∧
        keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = ok (.Ok p)) ∨
      (∃ rpk key ks e1 key2 ks2,
        public_key self = ok (.Ok rpk) ∧
        agree_key self salt sender sender (alloc.vec.Vec.deref rpk)
          keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) ∧
        zvecDeref key = ok ks ∧
        keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = ok (.Err e1) ∧
        agree_key self salt sender sender (alloc.vec.Vec.deref rpk)
          keystore2_crypto.EcdhComputeKeyVersion.LegacyTruncated = ok (.Ok key2) ∧
        zvecDeref key2 = ok ks2 ∧
        keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks2 = ok (.Ok p))) ∧
    ∃ s, zvecDeref p = ok s ∧ s.length = ciphertext.length
  | .Err e' =>
    public_key self = ok (.Err e') ∨
    (∃ rpk e, public_key self = ok (.Ok rpk) ∧
      agree_key self salt sender sender (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Err e) ∧
      root e' = root e) ∨
    (∃ rpk key ks e1 e, public_key self = ok (.Ok rpk) ∧
      agree_key self salt sender sender (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) ∧
      zvecDeref key = ok ks ∧
      keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = ok (.Err e1) ∧
      agree_key self salt sender sender (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.LegacyTruncated = ok (.Err e) ∧
      root e' = root e) ∨
    (∃ rpk key ks e1 key2 ks2 ce, public_key self = ok (.Ok rpk) ∧
      agree_key self salt sender sender (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) ∧
      zvecDeref key = ok ks ∧
      keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = ok (.Err e1) ∧
      agree_key self salt sender sender (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.LegacyTruncated = ok (.Ok key2) ∧
      zvecDeref key2 = ok ks2 ∧
      keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks2 = ok (.Err ce) ∧
      root e' = ErrRoot.crypto ce)

/-- Against the old specification: even when `aes_gcm_decrypt` rejects an invalid IV
for every key, `oldPost` accepts an `Ok` plaintext matching `ciphertext.length`. -/
theorem old_post_accepts_ok_on_invalid_iv (root : anyhow.Error → ErrRoot)
    (self : ec_crypto.ECDHPrivateKey) (sender salt iv ciphertext tag : Slice Std.U8)
    (fakePlain : keystore2_crypto.zvec.ZVec) (s : Slice Std.U8)
    (hd : zvecDeref fakePlain = ok s) (hl : s.length = ciphertext.length) :
    oldPost root self sender salt iv ciphertext tag (.Ok fakePlain) :=
  ⟨s, hd, hl⟩

/-- Against the new specification: when `aes_gcm_decrypt` returns `InvalidIvLength`
for every key slice, `newPost` rejects every `Ok` result. -/
theorem new_post_rejects_ok_on_invalid_iv (root : anyhow.Error → ErrRoot)
    (self : ec_crypto.ECDHPrivateKey) (sender salt iv ciphertext tag : Slice Std.U8)
    (fakePlain : keystore2_crypto.zvec.ZVec)
    (hinv : ∀ ks, keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks =
      ok (.Err keystore2_crypto.error.Error.InvalidIvLength)) :
    ¬ newPost root self sender salt iv ciphertext tag (.Ok fakePlain) := by
  rintro ⟨⟨_, _, ks, _, _, _, hdec⟩ | ⟨_, _, _, _, _, ks2, _, _, _, _, _, _, hdec⟩, _⟩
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

/-- Against the new specification: when `Current` decryption succeeds with `pGood`,
`newPost` rejects any `pBad ≠ pGood`. -/
theorem new_post_rejects_wrong_plaintext (root : anyhow.Error → ErrRoot)
    (self : ec_crypto.ECDHPrivateKey) (sender salt iv ciphertext tag : Slice Std.U8)
    (rpk : alloc.vec.Vec Std.U8) (key pGood pBad : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8)
    (hpk : public_key self = ok (.Ok rpk))
    (ha : agree_key self salt sender sender (alloc.vec.Vec.deref rpk)
      keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key))
    (hks : zvecDeref key = ok ks)
    (hdec : keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = ok (.Ok pGood))
    (hne : pGood ≠ pBad) :
    ¬ newPost root self sender salt iv ciphertext tag (.Ok pBad) := by
  rintro ⟨⟨rpk', key', ks', hpk', ha', hks', hdec'⟩ |
    ⟨rpk', key', ks', _, _, _, hpk', ha', hks', hdec', _⟩, _⟩
  · rw [hpk] at hpk'; cases Result.ok_injective hpk'
    rw [ha] at ha'; cases Result.ok_injective ha'
    rw [hks] at hks'; have := Result.ok_injective hks'; subst this
    rw [hdec] at hdec'; exact hne (by cases Result.ok_injective hdec'; rfl)
  · rw [hpk] at hpk'; cases Result.ok_injective hpk'
    rw [ha] at ha'; cases Result.ok_injective ha'
    rw [hks] at hks'; have := Result.ok_injective hks'; subst this
    rw [hdec] at hdec'; cases Result.ok_injective hdec'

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

/-- Against the new specification: when `public_key` returns `Err`, the
reachability-guarded `aes_gcm_decrypt` hypothesis holds vacuously. -/
theorem new_pre_accepts_early_pk_err (self : ec_crypto.ECDHPrivateKey)
    (sender salt iv ciphertext tag : Slice Std.U8) (ePk : anyhow.Error)
    (hpk : public_key self = ok (.Err ePk)) :
    ∀ rpk key, public_key self = ok (.Ok rpk) →
      agree_key self salt sender sender (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) →
      ∃ ks r, zvecDeref key = ok ks ∧
        keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = ok r := by
  intro rpk _ hp
  rw [hpk] at hp
  cases Result.ok_injective hp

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
