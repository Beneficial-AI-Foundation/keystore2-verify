/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.LegacyBlob.LoadSuperKey

/-!
# Regression test for `load_super_key_spec` encrypted decryption path

Verifies that generalizing `LegacySuperKeyLoadContract` and `EncryptedLegacySuperKeyOutcome`
covers normal encrypted super-key decryption (both `Ok (some plain)` and `Err e'` outcomes)
directly through `load_super_key_spec` on a well-formed salted version-3 type-7 super-key blob,
where the previous derive-error-only contract was vacuous.
-/

namespace Keystore2Verify.Tests.LoadSuperKeyEncryptedPath
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.LegacyBlob

/-- Well-formed 72-byte version-3 type-7 (`SUPER_KEY`) encrypted blob with `ENCRYPTED` flag set,
16-byte IV, 16-byte AEAD tag, 16-byte ciphertext payload, and 16-byte PBKDF2 salt (`info_len = 16`).
Layout: `[ver=3, type=7, flags=1, info_len=16] ++ iv(16) ++ tag(16) ++ len_be32(16) ++ ct(16) ++
salt(16)`. -/
private def encryptedSuperKeyBytes : List Std.U8 :=
  [3#u8, 7#u8, 1#u8, 16#u8] ++
  List.replicate 16 1#u8 ++
  List.replicate 16 2#u8 ++
  [0#u8, 0#u8, 0#u8, 16#u8] ++
  List.replicate 16 3#u8 ++
  List.replicate 16 4#u8

private def fixtureIv : alloc.vec.Vec Std.U8 :=
  alloc.vec.Vec.from (List.replicate 16 1#u8) (by simp only [List.length_replicate]; scalar_tac)

private def fixtureTag : alloc.vec.Vec Std.U8 :=
  alloc.vec.Vec.from (List.replicate 16 2#u8) (by simp only [List.length_replicate]; scalar_tac)

private def fixtureData : alloc.vec.Vec Std.U8 :=
  alloc.vec.Vec.from (List.replicate 16 3#u8) (by simp only [List.length_replicate]; scalar_tac)

private def fixtureSalt : alloc.vec.Vec Std.U8 :=
  alloc.vec.Vec.from (List.replicate 16 4#u8) (by simp only [List.length_replicate]; scalar_tac)

/-- The salted super-key fixture satisfies `BlobHeaderOk`, parses as `PwEncrypted` with key length
32 and non-empty salt, has the `ENCRYPTED` flag bit set, and is not `BlobCorrupted`. -/
theorem fixture_valid :
    BlobHeaderOk encryptedSuperKeyBytes ∧
    BlobValueOf encryptedSuperKeyBytes
      (.PwEncrypted fixtureIv fixtureTag fixtureData fixtureSalt 32#usize) ∧
    Nat.testBit (blobByte encryptedSuperKeyBytes 2) 0 = true ∧
    ¬ BlobCorrupted encryptedSuperKeyBytes := by
  have hlen : encryptedSuperKeyBytes.length = 72 := by decide +kernel
  have hb0 : blobByte encryptedSuperKeyBytes 0 = 3 := by decide +kernel
  have hb1 : blobByte encryptedSuperKeyBytes 1 = 7 := by decide +kernel
  have hb2 : Nat.testBit (blobByte encryptedSuperKeyBytes 2) 0 = true := by decide +kernel
  have hblen : blobLength encryptedSuperKeyBytes = 16 := by decide +kernel
  have hsalt : blobSalt encryptedSuperKeyBytes = some (List.replicate 16 4#u8) := by decide +kernel
  have hiv : blobIv encryptedSuperKeyBytes = List.replicate 16 1#u8 := by decide +kernel
  have htag : blobTag encryptedSuperKeyBytes = List.replicate 16 2#u8 := by decide +kernel
  have hpay : blobPayload encryptedSuperKeyBytes = List.replicate 16 3#u8 := by decide +kernel
  refine ⟨⟨by omega, hb0, by omega⟩, ?_, hb2, ?_⟩
  · refine ⟨Or.inr ⟨hb1, by scalar_tac⟩, ?_, ?_, ?_, ?_⟩
    · simp only [fixtureSalt, alloc.vec.Vec.from_val, hsalt]
    · simp only [fixtureIv, alloc.vec.Vec.from_val, hiv]
    · simp only [fixtureTag, alloc.vec.Vec.from_val, htag]
    · simp only [fixtureData, alloc.vec.Vec.from_val, hpay]
  · rintro (⟨_, hne⟩ | ⟨_, ⟨_, hnone⟩ | hnot⟩)
    · exact hne hb0
    · rw [hsalt] at hnone; cases hnone
    · exact hnot (by simp [hb1])

/-- Previous derive-Err-only contract shape for an encrypted legacy super key. -/
private def OldLoadContract (root : anyhow.Error → ErrRoot)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8) (pw : keystore2_crypto.Password)
    (salt : alloc.vec.Vec Std.U8) (n : Std.Usize) (bs : List Std.U8) : Prop :=
  Nat.testBit (blobByte bs 2) 0 = true →
    CryptoCtxSpec root keystore2_crypto.zvec.ZVec ∧ DeriveKeyPbkdf2Spec kdf ∧
      ∃ e, keystore2_crypto.Password.derive_key_pbkdf2 pw
        (Aeneas.Std.alloc.vec.Vec.deref salt) n = ok (.Err e)

/-- The previous contract is vacuous whenever `derive_key_pbkdf2` succeeds (`Ok key`) on the
salted encrypted super-key fixture. -/
theorem old_hyps_vacuous (root : anyhow.Error → ErrRoot)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8) (pw : keystore2_crypto.Password)
    (key : keystore2_crypto.zvec.ZVec)
    (hder : keystore2_crypto.Password.derive_key_pbkdf2 pw
      (alloc.vec.Vec.deref fixtureSalt) 32#usize = ok (.Ok key)) :
    OldLoadContract root kdf pw fixtureSalt 32#usize encryptedSuperKeyBytes → False := by
  intro hold
  obtain ⟨_, _, e, he⟩ := hold fixture_valid.2.2.1
  rw [hder] at he
  cases Result.ok_injective he

/-- Direct application of `load_super_key_spec` on the salted encrypted fixture: when PBKDF2
derivation and AES-GCM decryption both succeed, `load_super_key` returns `Ok (some plain)`. -/
theorem load_super_key_encrypted_ok_from_spec
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password) (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64)
    (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (hfile : file (superKeyFileBytes (view self.path) user) = some (.bytes encryptedSuperKeyBytes))
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8)
    (key plain : keystore2_crypto.zvec.ZVec) (ks : Slice Std.U8)
    (hcc : CryptoCtxSpec root keystore2_crypto.zvec.ZVec) (hdl : DeriveKeyPbkdf2Spec kdf)
    (hder : keystore2_crypto.Password.derive_key_pbkdf2 pw
      (alloc.vec.Vec.deref fixtureSalt) 32#usize = ok (.Ok key))
    (hks : zvecSlice key = ok ks)
    (hdec : keystore2_crypto.aes_gcm_decrypt (alloc.vec.Vec.deref fixtureData)
      (alloc.vec.Vec.deref fixtureIv) (alloc.vec.Vec.deref fixtureTag) ks = ok (.Ok plain)) :
    legacy_blob.LegacyBlobLoader.load_super_key self user pw ⦃ fun res =>
      res = .Ok (some plain) ⦄ := by
  have ⟨hhdr, hval, hbit, hncorr⟩ := fixture_valid
  have hspec := legacy_blob.LegacyBlobLoader.load_super_key_spec self user pw root hmsg walks hctx
    pview view hps file zconv h64 hrgb (.bytes encryptedSuperKeyBytes) hfile kdf
    fixtureIv fixtureTag fixtureData fixtureSalt 32#usize
    (fun bs hbs _ _ => by cases hbs; exact hval)
    (fun bs hbs hbad => by
      cases hbs
      rcases hbad with hcorr | ⟨_, hwrong⟩
      · exact (hncorr hcorr).elim
      · exfalso
        rcases hwrong with ⟨v, hv, hidx⟩ | ⟨hkm, _⟩
        · have hb1 : blobByte encryptedSuperKeyBytes 1 = 7 := by decide +kernel
          cases v with
          | Generic _ => exact absurd hv.1 (by omega)
          | EncryptedGeneric _ _ _ => exact absurd hv.1 (by omega)
          | Characteristics _ => exact absurd hv.1 (by omega)
          | EncryptedCharacteristics _ _ _ => exact absurd hv.1 (by omega)
          | CharacteristicsCache _ => exact absurd hv.1 (by omega)
          | PwEncrypted _ _ _ _ _ => exact hidx rfl
          | Encrypted _ _ _ => exact absurd hv.1 (by omega)
          | Decrypted _ => exact hv
        · have hb1 : blobByte encryptedSuperKeyBytes 1 = 7 := by decide +kernel
          exact absurd hkm.2.1 (by omega))
    (fun bs hbs _ hwrong => by
      cases hbs
      exfalso
      rcases hwrong with ⟨v, hv, hidx⟩ | ⟨hkm, _⟩
      · have hb1 : blobByte encryptedSuperKeyBytes 1 = 7 := by decide +kernel
        cases v with
        | Generic _ => exact absurd hv.1 (by omega)
        | EncryptedGeneric _ _ _ => exact absurd hv.1 (by omega)
        | Characteristics _ => exact absurd hv.1 (by omega)
        | EncryptedCharacteristics _ _ _ => exact absurd hv.1 (by omega)
        | CharacteristicsCache _ => exact absurd hv.1 (by omega)
        | PwEncrypted _ _ _ _ _ => exact hidx rfl
        | Encrypted _ _ _ => exact absurd hv.1 (by omega)
        | Decrypted _ => exact hv
      · have hb1 : blobByte encryptedSuperKeyBytes 1 = 7 := by decide +kernel
        exact absurd hkm.2.1 (by omega))
    (fun bs hbs _ _ => by
      cases hbs
      refine ⟨fun _ => ⟨hcc, hdl, .Ok key, hder, fun k hk ks' hks' => ?_⟩,
        fun hf => by rw [hbit] at hf; cases hf⟩
      cases hk
      rw [hks] at hks'
      cases Result.ok_injective hks'
      exact ⟨.Ok plain, hdec⟩)
  refine WP.spec_mono hspec ?_
  intro res hpost
  have henc := (hpost.2.2.2.2 encryptedSuperKeyBytes rfl hhdr hval).1 hbit
  exact (henc.2 key ks hder hks).1 plain hdec

/-- Direct application of `load_super_key_spec` on the salted encrypted fixture: when PBKDF2
derivation succeeds and AES-GCM decryption returns `Err ce`, `load_super_key` returns an `Err`
with root cause `ErrRoot.crypto ce`. -/
theorem load_super_key_encrypted_err_from_spec
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password) (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64)
    (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (hfile : file (superKeyFileBytes (view self.path) user) = some (.bytes encryptedSuperKeyBytes))
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8)
    (key : keystore2_crypto.zvec.ZVec) (ks : Slice Std.U8)
    (ce : keystore2_crypto.error.Error)
    (hcc : CryptoCtxSpec root keystore2_crypto.zvec.ZVec) (hdl : DeriveKeyPbkdf2Spec kdf)
    (hder : keystore2_crypto.Password.derive_key_pbkdf2 pw
      (alloc.vec.Vec.deref fixtureSalt) 32#usize = ok (.Ok key))
    (hks : zvecSlice key = ok ks)
    (hdec : keystore2_crypto.aes_gcm_decrypt (alloc.vec.Vec.deref fixtureData)
      (alloc.vec.Vec.deref fixtureIv) (alloc.vec.Vec.deref fixtureTag) ks = ok (.Err ce)) :
    legacy_blob.LegacyBlobLoader.load_super_key self user pw ⦃ fun res =>
      ∃ e', res = .Err e' ∧ root e' = ErrRoot.crypto ce ⦄ := by
  have ⟨hhdr, hval, hbit, hncorr⟩ := fixture_valid
  have hspec := legacy_blob.LegacyBlobLoader.load_super_key_spec self user pw root hmsg walks hctx
    pview view hps file zconv h64 hrgb (.bytes encryptedSuperKeyBytes) hfile kdf
    fixtureIv fixtureTag fixtureData fixtureSalt 32#usize
    (fun bs hbs _ _ => by cases hbs; exact hval)
    (fun bs hbs hbad => by
      cases hbs
      rcases hbad with hcorr | ⟨_, hwrong⟩
      · exact (hncorr hcorr).elim
      · exfalso
        rcases hwrong with ⟨v, hv, hidx⟩ | ⟨hkm, _⟩
        · have hb1 : blobByte encryptedSuperKeyBytes 1 = 7 := by decide +kernel
          cases v with
          | Generic _ => exact absurd hv.1 (by omega)
          | EncryptedGeneric _ _ _ => exact absurd hv.1 (by omega)
          | Characteristics _ => exact absurd hv.1 (by omega)
          | EncryptedCharacteristics _ _ _ => exact absurd hv.1 (by omega)
          | CharacteristicsCache _ => exact absurd hv.1 (by omega)
          | PwEncrypted _ _ _ _ _ => exact hidx rfl
          | Encrypted _ _ _ => exact absurd hv.1 (by omega)
          | Decrypted _ => exact hv
        · have hb1 : blobByte encryptedSuperKeyBytes 1 = 7 := by decide +kernel
          exact absurd hkm.2.1 (by omega))
    (fun bs hbs _ hwrong => by
      cases hbs
      exfalso
      rcases hwrong with ⟨v, hv, hidx⟩ | ⟨hkm, _⟩
      · have hb1 : blobByte encryptedSuperKeyBytes 1 = 7 := by decide +kernel
        cases v with
        | Generic _ => exact absurd hv.1 (by omega)
        | EncryptedGeneric _ _ _ => exact absurd hv.1 (by omega)
        | Characteristics _ => exact absurd hv.1 (by omega)
        | EncryptedCharacteristics _ _ _ => exact absurd hv.1 (by omega)
        | CharacteristicsCache _ => exact absurd hv.1 (by omega)
        | PwEncrypted _ _ _ _ _ => exact hidx rfl
        | Encrypted _ _ _ => exact absurd hv.1 (by omega)
        | Decrypted _ => exact hv
      · have hb1 : blobByte encryptedSuperKeyBytes 1 = 7 := by decide +kernel
        exact absurd hkm.2.1 (by omega))
    (fun bs hbs _ _ => by
      cases hbs
      refine ⟨fun _ => ⟨hcc, hdl, .Ok key, hder, fun k hk ks' hks' => ?_⟩,
        fun hf => by rw [hbit] at hf; cases hf⟩
      cases hk
      rw [hks] at hks'
      cases Result.ok_injective hks'
      exact ⟨.Err ce, hdec⟩)
  refine WP.spec_mono hspec ?_
  intro res hpost
  have henc := (hpost.2.2.2.2 encryptedSuperKeyBytes rfl hhdr hval).1 hbit
  exact (henc.2 key ks hder hks).2 ce hdec

/-- Parametric witness showing `DeriveKeyPbkdf2Assumption` and `AesGcmOpenAssumption` are jointly
satisfiable with both an `Ok` decryption and a `DecryptionFailed` error on the 16-byte fixture. -/
theorem premises_satisfiable :
    ∃ (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8)
      (gcmOpen : List Std.U8 → List Std.U8 → List Std.U8 → List Std.U8 → Option (List Std.U8))
      (derive : keystore2_crypto.Password → Slice Std.U8 → Std.Usize →
        Result (core.result.Result (Slice Std.U8) keystore2_crypto.error.Error))
      (decrypt : Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
        Result (core.result.Result (Slice Std.U8) keystore2_crypto.error.Error)),
      DeriveKeyPbkdf2Assumption ok PasswordBytes kdf derive ∧
      AesGcmOpenAssumption ok gcmOpen decrypt ∧
      (∃ pw key plain,
        derive pw (alloc.vec.Vec.deref fixtureSalt) 32#usize = ok (.Ok key) ∧
        decrypt (alloc.vec.Vec.deref fixtureData) (alloc.vec.Vec.deref fixtureIv)
          (alloc.vec.Vec.deref fixtureTag) key = ok (.Ok plain)) ∧
      (∃ pw key badTag,
        derive pw (alloc.vec.Vec.deref fixtureSalt) 32#usize = ok (.Ok key) ∧
        decrypt (alloc.vec.Vec.deref fixtureData) (alloc.vec.Vec.deref fixtureIv)
          badTag key = ok (.Err .DecryptionFailed)) := by
  let kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8 := fun _ _ n => List.replicate n 9#u8
  let gcmOpen : List Std.U8 → List Std.U8 → List Std.U8 → List Std.U8 → Option (List Std.U8) :=
    fun _ _ data tag => if tag = List.replicate 16 2#u8 then some data else none
  let derive : keystore2_crypto.Password → Slice Std.U8 → Std.Usize →
      Result (core.result.Result (Slice Std.U8) keystore2_crypto.error.Error) :=
    fun _ salt n =>
      if salt.length ≠ 16 then ok (.Err .InvalidSaltLength)
      else if n.val ≠ 16 ∧ n.val ≠ 32 then ok (.Err .InvalidKeyLength)
      else ok (.Ok (Slice.from (List.replicate n.val 9#u8)
        (by simp only [List.length_replicate]; scalar_tac)))
  let decrypt : Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result (Slice Std.U8) keystore2_crypto.error.Error) :=
    fun data _ tag _ =>
      if tag.val = List.replicate 16 2#u8 then ok (.Ok data) else ok (.Err .DecryptionFailed)
  let pw0 : keystore2_crypto.Password :=
    .Ref (Slice.from [1#u8]
      (by simp only [List.length_cons, List.length_nil, zero_add]; scalar_tac))
  let badTag : Slice Std.U8 :=
    Slice.from (List.replicate 16 0#u8) (by simp only [List.length_replicate]; scalar_tac)
  refine ⟨kdf, gcmOpen, derive, decrypt, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro pw salt n z h
      dsimp only [derive] at h
      split at h
      · simp at h
      · split at h
        · simp at h
        · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
          subst h
          refine ⟨_, rfl, ?_, fun _ _ => ?_⟩
          · simp only [Slice.from_val, List.length_replicate]
          · simp only [kdf, Slice.from_val]
    · intro pw salt n e h1 h2 h
      dsimp only [derive] at h
      have h2' : ¬ (n.val ≠ 16 ∧ n.val ≠ 32) := by rcases h2 with h | h <;> simp [h]
      rw [ite_eq_right (not_not.mpr h1), ite_eq_right h2'] at h
      simp at h
    · intro pw salt n h
      dsimp only [derive]; rw [ite_eq_left h]
    · intro pw salt n h1 h2 h3
      dsimp only [derive]
      rw [ite_eq_right (not_not.mpr h1), ite_eq_left ⟨h2, h3⟩]
  · intro data iv tag key _ _ _
    refine ⟨fun z h => ?_, fun e he _ => ?_⟩
    · dsimp only [decrypt] at h
      split at h
      · rename_i ht
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
        subst h
        exact ⟨data, rfl, by simp [gcmOpen, ht]⟩
      · simp at h
    · dsimp only [decrypt] at he
      by_cases ht : tag.val = List.replicate 16 2#u8
      · rw [ite_eq_left ht] at he; cases Result.ok_injective he
      · rw [ite_eq_right ht] at he
        cases Result.ok_injective he
        exact Or.inl ⟨rfl, by dsimp only [gcmOpen]; rw [ite_eq_right ht]⟩
  · refine ⟨pw0, Slice.from (List.replicate 32 9#u8)
      (by simp only [List.length_replicate]; scalar_tac), alloc.vec.Vec.deref fixtureData, ?_, ?_⟩
    · have hs : (alloc.vec.Vec.deref fixtureSalt).length = 16 := by
        simp [fixtureSalt, alloc.vec.Vec.deref, Slice.length, alloc.vec.Vec.from_val]
      have hn : ¬ ((32#usize).val ≠ 16 ∧ (32#usize).val ≠ 32) := by
        intro h; exact h.2 (by scalar_tac)
      dsimp only [derive]
      rw [ite_eq_right (not_not.mpr hs), ite_eq_right hn]
      rfl
    · have ht : (alloc.vec.Vec.deref fixtureTag).val = List.replicate 16 2#u8 := by
        simp [fixtureTag, alloc.vec.Vec.deref, alloc.vec.Vec.from_val]
      dsimp only [decrypt]; rw [ite_eq_left ht]
  · refine ⟨pw0, Slice.from (List.replicate 32 9#u8)
      (by simp only [List.length_replicate]; scalar_tac), badTag, ?_, ?_⟩
    · have hs : (alloc.vec.Vec.deref fixtureSalt).length = 16 := by
        simp [fixtureSalt, alloc.vec.Vec.deref, Slice.length, alloc.vec.Vec.from_val]
      have hn : ¬ ((32#usize).val ≠ 16 ∧ (32#usize).val ≠ 32) := by
        intro h; exact h.2 (by scalar_tac)
      dsimp only [derive]
      rw [ite_eq_right (not_not.mpr hs), ite_eq_right hn]
      rfl
    · have ht : badTag.val ≠ List.replicate 16 2#u8 := by
        simp only [badTag, Slice.from_val]; decide
      dsimp only [decrypt]; rw [ite_eq_right ht]

end Keystore2Verify.Tests.LoadSuperKeyEncryptedPath
