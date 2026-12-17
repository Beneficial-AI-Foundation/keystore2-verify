/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Specs.Defs.EcCrypto
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Database.BlobMetaData
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `SuperKeyManager::encrypt_with_password`

`encrypt_with_password` encrypts a super key with a key that it derives from the password of the
user, and returns the ciphertext with the metadata that the database needs to decrypt it again:
the salt, the IV, the AEAD tag and the `EncryptedBy(Password)` entry. The statement gives the
success path and the error of each of the three calls that can fail.

Source: "keystore2/src/super_key.rs"
-/

namespace keystore2.super_key.SuperKeyManager
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey
open alloc.vec
open keystore2_crypto.zvec.ZVec.Insts

private theorem blob_meta_add_step (ents : MetaEntries) (hins : MetaInsertSpec ents)
    (m : database.BlobMetaData) (entry : database.BlobMetaEntry) :
    database.BlobMetaData.add m entry ⦃ (res : database.BlobMetaData) =>
      ∃ t : Std.I64, t.val = Keystore2Verify.Database.blobMetaEntryRank entry ∧
        MapUpdate ents m.data res.data t entry ⦄ := by
  have hins' : ∀ hm k v,
      std.collections.hash.map.HashMap.insert core.cmp.EqI64 I64.Insts.CoreHashHash
        std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher hm k v
        ⦃ p => MapUpdate ents hm p.2 k v ⦄ := fun hm k v => by
    obtain ⟨old, hm', heq, hupd, -⟩ := hins.2 hm k v
    exact Keystore2Verify.SpecStyle.spec_of_ok heq hupd
  unfold database.BlobMetaData.add
  step as ⟨i, hi⟩
  step as ⟨_, hm, hupd⟩
  exact ⟨i, hi, hupd⟩

/-! The metadata of the result is `BlobMetaData::new()` (an empty map, `BlobMetaDataNewSpec`) with
four entries added: `EncryptedBy` (tag 0), `Salt` (tag 1), `Iv` (tag 2) and `AeadTag` (tag 3). The
salt and the IV are random in the Rust, so the statement quantifies over them; their lengths are
those of the assumptions about `generate_salt` (16 bytes) and `aes_gcm_encrypt` (an IV of 12
bytes, a tag of 16 bytes and a ciphertext as long as the plaintext). The derived key and the
ciphertext are related to the password, the salt and the super key through the functions `hkdf`
(`DeriveKeyHkdfSpec`) and `gcmOpen` (`AesGcmSealSpec`). The context texts of the Rust
source are `In encrypt_with_password: Failed to generate salt.`,
`keystore2/src/super_key.rs:596: Failed to derive key from password.` and
`keystore2/src/super_key.rs:601: Failed to encrypt new super key.`. The root cause of each error is
a `keystore2_crypto` error. The empty `super_key` slice is not checked here. -/

/-- **Spec theorem for
`keystore2::super_key::{keystore2::super_key::SuperKeyManager}::encrypt_with_password`**

boundary(generate_salt, Password::derive_key_hkdf, aes_gcm_encrypt): the statement pins the
outcomes of the three calls (one call each, idealisation I3); the random number generator that
makes the salt and the IV is not stated, and the model does not compute HKDF or AES-GCM, which
stand as the functions `hkdf` and `gcmOpen` of the assumptions about the two calls.
dropped effect: the derived key `dk` (a `ZVec`) drops at the end of the call: its destructor wipes
the bytes and attempts `munlock`, and logs an error if `munlock` fails (crypto/zvec.rs:74-87); the
model does not represent the drop (idealisation I1).
conditional: if `generate_salt` returns the salt, `derive_key_hkdf` returns the key `dk`, and
`aes_gcm_encrypt` returns `(ct, iv, tag)`, the function returns `Ok((ct, m))`: the ciphertext is as
long as `super_key`, and the metadata `m` has exactly four entries, `EncryptedBy(Password)`
(tag 0), `Salt(salt)` (tag 1) with a salt of 16 bytes, `Iv(iv)` (tag 2) with an IV of 12 bytes and
`AeadTag(tag)` (tag 3) with a tag of 16 bytes. The view `s` of `dk` as a slice has 32 bytes, the
HKDF key `hkdf b salt 32` of the bytes `b` of the password and the salt, and `gcmOpen` of that key,
the IV, the ciphertext and the tag gives the bytes of `super_key`: the stored blob decrypts to the
super key under the key that the password and the stored salt give. If `generate_salt` returns a
`keystore2_crypto` error, the function returns an error whose root cause is that error; in the
Rust source this path returns before the key is derived. This branch is counterfactual on
Android 17: `generate_salt` returns an error only when `randomBytes` returns false
(crypto/lib.rs:73-80), and `randomBytes` returns the result of BoringSSL's `RAND_bytes`
(crypto/crypto.cpp:79-81), which returns 1 on normal completion and aborts the process, instead of
returning 0, when it cannot obtain enough randomness. The branch is kept only because
`generate_salt` is opaque in the extraction; the abort does not return, so the premise that
`generate_salt` returns excludes it. If the salt is made and `derive_key_hkdf` returns a
`keystore2_crypto` error, the function returns an error whose root cause is that error; in the Rust
source this path returns before the metadata is built. If the salt and the key `dk` are made and
`aes_gcm_encrypt` returns a `keystore2_crypto` error, the function returns an error whose root
cause is that error, the exact error that the opaque call returns. In the Rust source that error is
not the key-length error: by `DeriveKeyHkdfSpec hkdf` the view `s` of `dk` has 32 bytes, a key
length that `aes_gcm_encrypt` accepts (crypto/lib.rs:154-157). Its failed-random-IV branch
(crypto/lib.rs:150-153) is counterfactual on Android 17 for the same reason as the salt error
(`RAND_bytes` aborts instead of returning 0), so the error left in the Rust source is a failed
encryption. This classification is source reasoning only: the branches are kept because
`aes_gcm_encrypt` is opaque in the extraction, and the premise that it returns excludes the
abort.
Hypotheses: `generate_salt` returns (a panic in it is not stated) and the assumption about
`Result::context` at the first call. Only when `generate_salt` returns the salt: the assumptions
about `format`, `from_str_nonconst` and `Result::context` at the second call, and
`derive_key_hkdf` returns. Only when `derive_key_hkdf` also returns the key `dk`: the hasher seed
is available; the assumptions about `BlobMetaData::new` and `HashMap::insert` on the metadata map
(read through `ents`), about `Result::context` at the third call and about the bytes of the output
of `derive_key_hkdf` (`DeriveKeyHkdfSpec hkdf`); the view of `dk` as a slice returns, and
`aes_gcm_encrypt` returns. Only when `aes_gcm_encrypt` also returns `(ct, iv, tag)`: the
assumptions about the lengths of the outputs of `generate_salt` and `aes_gcm_encrypt` and about
the bytes of the output of `aes_gcm_encrypt` (`AesGcmSealSpec gcmOpen`).
Intent: doc comment super_key.rs:586-588 (the super key is encrypted with a key derived from the
password before it is stored in the database with this metadata), `extract_super_key_from_key_entry`
(super_key.rs:540-552), which decrypts a stored key only when its metadata has
`EncryptedBy(Password)`, a salt, an IV and a tag, and with the HKDF key of the password and that
salt, and the test `test_store_super_key` (database/tests.rs:2294-2325: the stored key, extracted
with the same password, decrypts a secret encrypted with the original key).
Intent: the `?` at super_key.rs:593 (a failed salt generation is passed on with a context).
Intent: the `?` at super_key.rs:594-596 (a failed key derivation is passed on with a context).
Intent: the context message super_key.rs:601 (a failed encryption is reported to the caller). -/
@[step]
theorem encrypt_with_password_spec (root : anyhow.Error → ErrRoot)
    (hc1 : CryptoStrCtxSpec root (alloc.vec.Vec Std.U8))
    (ents : MetaEntries) (hkdf : KdfFn) (gcmOpen : GcmOpenFn)
    (super_key : Slice Std.U8) (pw : keystore2_crypto.Password)
    (hcalls : PasswordEncryptionContract root ents hkdf super_key pw)
    (hsealed : ∀ salt dk s ct iv tag, keystore2_crypto.generate_salt = ok (.Ok salt) →
      derivePasswordKey pw salt = ok (.Ok dk) → CoreOpsDerefDerefSliceU8.deref dk = ok s →
      keystore2_crypto.aes_gcm_encrypt super_key s = ok (.Ok (ct, iv, tag)) →
      KeystoreCryptoGenerateSaltSpec ∧ EcCrypto.AesGcmEncryptSpec ∧ AesGcmSealSpec gcmOpen) :
    encrypt_with_password super_key pw ⦃ (result :
        core.result.Result (alloc.vec.Vec Std.U8 × database.BlobMetaData) anyhow.Error) =>
      match result with
      | .Ok (ct, m) => PasswordEncryptionOf ents hkdf gcmOpen super_key pw ct m
      | .Err e =>
          PasswordSaltFailed root e ∨ PasswordDerivationFailed root pw e ∨
          PasswordGcmEncryptionFailed root super_key pw e ⦄ := by
  obtain ⟨hsalt_spec, hdrv_spec, hgcm_spec⟩ := hcalls
  unfold encrypt_with_password
  step with Keystore2Verify.StepAdapters.spec_with_eq hsalt_spec as ⟨rsalt, hsalt_eq⟩
  cases rsalt with
  | Err x =>
    have := fun c => (hc1.2 x c).elim fun e h =>
      Keystore2Verify.SpecStyle.spec_of_ok
        (p := fun r => ∃ e', r = core.result.Result.Err e' ∧ root e' = ErrRoot.crypto x)
        h.1 ⟨e, rfl, h.2⟩
    step as ⟨r1, e', hr1, hroot1⟩
    subst hr1
    step*
    subst result_post
    left
    exact ⟨x, hsalt_eq, by simp_all⟩
  | Ok salt =>
    have := fun c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hc1.1 salt c)
    step as ⟨r1, hr1⟩
    subst hr1
    step as ⟨cf, hcf⟩
    subst hcf
    dsimp only
    obtain ⟨hc2, hfmt, hstr, hdrv_t⟩ := hdrv_spec salt hsalt_eq
    unfold derivePasswordKey at hdrv_t
    step with Keystore2Verify.StepAdapters.spec_with_eq hdrv_t as ⟨rdrv, hdrv_eq⟩
    cases rdrv with
    | Err x =>
      have := fun c => (hc2.2 x c).elim fun e h =>
        Keystore2Verify.SpecStyle.spec_of_ok
          (p := fun r => ∃ e', r = core.result.Result.Err e' ∧ root e' = ErrRoot.crypto x)
          h.1 ⟨e, rfl, h.2⟩
      step; step; step; step as ⟨r3, e', hr3, hroot3⟩
      subst hr3
      step*
      subst result_post
      right; left
      exact ⟨salt, x, hsalt_eq, hdrv_eq, by simp_all⟩
    | Ok dk =>
      have := fun c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hc2.1 dk c)
      step; step; step; step as ⟨r3, hr3⟩
      subst hr3
      step as ⟨cf1, hcf1⟩
      subst hcf1
      dsimp only
      obtain ⟨hc3, hins, hseed, hnew, hhkdf, s, hs_eq, hgcm_t⟩ :=
        hgcm_spec salt dk hsalt_eq hdrv_eq
      have hnew' : database.BlobMetaData.new ⦃ (m0 : database.BlobMetaData) =>
          ents m0.data = [] ⦄ := Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hnew hseed)
      step with hnew' as ⟨m0, hm0_emp⟩
      step with blob_meta_add_step ents hins m0 _ as ⟨m1, t0, ht0, hupd1⟩
      step with blob_meta_add_step ents hins m1 _ as ⟨m2, t1, ht1, hupd2⟩
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hs_eq as ⟨s3, hs3⟩
      subst s3
      step with Keystore2Verify.StepAdapters.spec_with_eq hgcm_t as ⟨rgcm, hgcm_eq⟩
      cases rgcm with
      | Err x =>
        have := fun c => (hc3.2 x c).elim fun e h =>
          Keystore2Verify.SpecStyle.spec_of_ok
            (p := fun r => ∃ e', r = core.result.Result.Err e' ∧ root e' = ErrRoot.crypto x)
            h.1 ⟨e, rfl, h.2⟩
        step; step; step; step as ⟨r5, e', hr5, hroot5⟩
        subst hr5
        step*
        subst result_post
        right; right
        exact ⟨salt, dk, s, x, hsalt_eq, hdrv_eq, hs_eq, hgcm_eq, by simp_all⟩
      | Ok triple =>
        obtain ⟨ct, iv, tag⟩ := triple
        have := fun c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hc3.1 (ct, iv, tag) c)
        step; step; step; step as ⟨r5, hr5⟩
        subst hr5
        step as ⟨cf2, hcf2⟩
        subst hcf2
        dsimp only
        step with blob_meta_add_step ents hins m2 _ as ⟨m3, t2, ht2, hupd3⟩
        step with blob_meta_add_step ents hins m3 _ as ⟨m4, t3, ht3, hupd4⟩
        have h0 : t0 = 0#i64 := IScalar.val_eq_imp t0 0#i64
          (by simpa [Keystore2Verify.Database.blobMetaEntryRank] using ht0)
        have h1 : t1 = 1#i64 := IScalar.val_eq_imp t1 1#i64
          (by simpa [Keystore2Verify.Database.blobMetaEntryRank] using ht1)
        have h2 : t2 = 2#i64 := IScalar.val_eq_imp t2 2#i64
          (by simpa [Keystore2Verify.Database.blobMetaEntryRank] using ht2)
        have h3 : t3 = 3#i64 := IScalar.val_eq_imp t3 3#i64
          (by simpa [Keystore2Verify.Database.blobMetaEntryRank] using ht3)
        subst h0; subst h1; subst h2; subst h3
        obtain ⟨hsalt_len_spec, hgcm_len_spec, hseal⟩ :=
          hsealed salt dk s ct iv tag hsalt_eq hdrv_eq hs_eq hgcm_eq
        obtain ⟨s0, hs0_eq, hs0_len, hs0_hkdf⟩ :=
          hhkdf pw (alloc.vec.Vec.deref salt) keystore2_crypto.AES_256_KEY_LENGTH dk hdrv_eq
        dsimp only [LegacyBlob.zvecSlice] at hs0_eq
        rw [hs_eq] at hs0_eq
        obtain rfl := Result.ok_injective hs0_eq
        have h32 : keystore2_crypto.AES_256_KEY_LENGTH.val = 32 := by
          unfold keystore2_crypto.AES_256_KEY_LENGTH; decide
        have hs_len : s.length = 32 := by simpa [h32] using hs0_len
        have hs_hkdf : ∀ b, LegacyBlob.PasswordBytes pw b → s.val = hkdf b salt.val 32 := by
          intro b hb
          simpa [h32, alloc.vec.Vec.deref] using hs0_hkdf b hb
        have hsalt_len : salt.val.length = 16 := hsalt_len_spec salt hsalt_eq
        obtain ⟨hct_len, hiv_len, htag_len⟩ := hgcm_len_spec super_key s ct iv tag hgcm_eq
        have hopen : gcmOpen s.val iv.val ct.val tag.val = some super_key.val :=
          hseal super_key s ct iv tag hgcm_eq
        have hperm : (ents m4.data).Perm
            [(0#i64, database.BlobMetaEntry.EncryptedBy database.EncryptedBy.Password),
             (1#i64, database.BlobMetaEntry.Salt salt),
             (2#i64, database.BlobMetaEntry.Iv iv),
             (3#i64, database.BlobMetaEntry.AeadTag tag)] := by
          have hnd4 : (ents m4.data).Nodup := List.Nodup.of_map Prod.fst (hins.1 m4.data)
          have hnd_tgt :
              ([(0#i64, database.BlobMetaEntry.EncryptedBy database.EncryptedBy.Password),
                (1#i64, database.BlobMetaEntry.Salt salt),
                (2#i64, database.BlobMetaEntry.Iv iv),
                (3#i64, database.BlobMetaEntry.AeadTag tag)]).Nodup := by
            apply List.Nodup.of_map Prod.fst
            simp only [List.map_cons, List.map_nil]
            decide
          refine (List.perm_ext_iff_of_nodup hnd4 hnd_tgt).mpr fun e => ?_
          have h4 := hupd4.1 e
          have h3' := hupd3.1 e
          have h2' := hupd2.1 e
          have h1' := hupd1.1 e
          simp only [hm0_emp, List.not_mem_nil, false_and, or_false] at h1'
          constructor
          · intro he
            rcases h4.mp he with rfl | ⟨he3, _⟩
            · simp
            · rcases h3'.mp he3 with rfl | ⟨he2, _⟩
              · simp
              · rcases h2'.mp he2 with rfl | ⟨he1, _⟩
                · simp
                · rcases h1'.mp he1 with rfl
                  simp
          · intro he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl
            · exact h4.mpr (Or.inr ⟨h3'.mpr (Or.inr
                ⟨h2'.mpr (Or.inr ⟨h1'.mpr rfl, by dsimp; decide⟩), by dsimp; decide⟩),
                by dsimp; decide⟩)
            · exact h4.mpr (Or.inr ⟨h3'.mpr (Or.inr ⟨h2'.mpr (Or.inl rfl), by dsimp; decide⟩),
                by dsimp; decide⟩)
            · exact h4.mpr (Or.inr ⟨h3'.mpr (Or.inl rfl), by dsimp; decide⟩)
            · exact h4.mpr (Or.inl rfl)
        exact ⟨salt, dk, s, iv, tag, hsalt_eq, hdrv_eq, hs_eq, hgcm_eq, hperm,
          hsalt_len, hiv_len, htag_len, hct_len, hs_len, hs_hkdf, hopen⟩

end keystore2.super_key.SuperKeyManager
