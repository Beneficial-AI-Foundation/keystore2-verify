import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Specs.Defs.EcCrypto
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Database.BlobMetaData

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

/-- **Spec theorem for `keystore2::super_key::{keystore2::super_key::SuperKeyManager}::encrypt_with_password`**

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
  obtain ⟨rsalt, hsalt_eq, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hsalt_spec
  cases rsalt with
  | Err x =>
    choose fe hfe hroot using hc1.2 x
    apply Keystore2Verify.SpecStyle.spec_of_ok
    · unfold encrypt_with_password
      simp [hsalt_eq, hfe, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      rfl
    · exact Or.inl ⟨x, hsalt_eq, hroot _⟩
  | Ok salt =>
    have hc1_ok := hc1.1 salt
    obtain ⟨hc2, hfmt, hstr, hdrv_t⟩ := hdrv_spec salt hsalt_eq
    choose fstr hfstr using hstr
    choose ffmt hffmt using hfmt
    obtain ⟨rdrv, hdrv_eq, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hdrv_t
    have hdrv_eq' : keystore2_crypto.Password.derive_key_hkdf pw (alloc.vec.Vec.deref salt)
        keystore2_crypto.AES_256_KEY_LENGTH = ok rdrv := hdrv_eq
    cases rdrv with
    | Err x =>
      choose fe hfe hroot using hc2.2 x
      apply Keystore2Verify.SpecStyle.spec_of_ok
      · unfold encrypt_with_password
        simp [hsalt_eq, hc1_ok, core.result.Result.Insts.CoreOpsTry.branch,
          hdrv_eq', hfstr, hffmt, core.hint.must_use, hfe,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        rfl
      · exact Or.inr (Or.inl ⟨salt, x, hsalt_eq, hdrv_eq, hroot _⟩)
    | Ok dk =>
      have hc2_ok := hc2.1 dk
      obtain ⟨hc3, hins, hseed, hnew, hhkdf, s, hs_eq, hgcm_t⟩ := hgcm_spec salt dk hsalt_eq hdrv_eq
      obtain ⟨m0, hm0_eq, hm0_emp⟩ := hnew hseed
      have hadd : ∀ (a b : Std.I64), a.val + 1 = b.val → a + 1#i64 = ok b := by
        intro a b hab
        have hspec := IScalar.add_spec (x := a) (y := 1#i64) (by scalar_tac) (by scalar_tac)
        obtain ⟨z, hz, hzv⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hspec
        have : z = b := IScalar.val_eq_imp z b (by scalar_tac)
        rwa [this] at hz
      have h1_eq : 0#i64 + 1#i64 = ok 1#i64 := hadd 0#i64 1#i64 (by decide)
      have htag0 : database.BlobMetaEntry.db_tag
          (database.BlobMetaEntry.EncryptedBy database.EncryptedBy.Password) = ok 0#i64 := by
        unfold database.BlobMetaEntry.db_tag database.BlobMetaData.EncryptedBy; rfl
      have htag1 : database.BlobMetaEntry.db_tag (database.BlobMetaEntry.Salt salt) = ok 1#i64 := by
        unfold database.BlobMetaEntry.db_tag database.BlobMetaData.Salt database.BlobMetaData.EncryptedBy
        exact h1_eq
      obtain ⟨_, hm1, hins1, hupd1, -⟩ := hins.2 m0.data 0#i64
        (database.BlobMetaEntry.EncryptedBy database.EncryptedBy.Password)
      obtain ⟨_, hm2, hins2, hupd2, -⟩ := hins.2 hm1 1#i64 (database.BlobMetaEntry.Salt salt)
      obtain ⟨rgcm, hgcm_eq, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hgcm_t
      cases rgcm with
      | Err x =>
        choose fe hfe hroot using hc3.2 x
        apply Keystore2Verify.SpecStyle.spec_of_ok
        · unfold encrypt_with_password
          simp [hsalt_eq, hc1_ok, core.result.Result.Insts.CoreOpsTry.branch,
            hdrv_eq', hfstr, hffmt, core.hint.must_use, hc2_ok, hm0_eq,
            database.BlobMetaData.add, htag0, hins1, htag1, hins2,
            hs_eq, hgcm_eq, hfe,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          rfl
        · exact Or.inr (Or.inr ⟨salt, dk, s, x, hsalt_eq, hdrv_eq, hs_eq, hgcm_eq, hroot _⟩)
      | Ok triple =>
        obtain ⟨ct, iv, tag⟩ := triple
        have hc3_ok := hc3.1 (ct, iv, tag)
        have h2_eq : 1#i64 + 1#i64 = ok 2#i64 := hadd 1#i64 2#i64 (by decide)
        have h3_eq : 2#i64 + 1#i64 = ok 3#i64 := hadd 2#i64 3#i64 (by decide)
        have htag2 : database.BlobMetaEntry.db_tag (database.BlobMetaEntry.Iv iv) = ok 2#i64 := by
          unfold database.BlobMetaEntry.db_tag database.BlobMetaData.Iv
            database.BlobMetaData.Salt database.BlobMetaData.EncryptedBy
          simp [h1_eq, h2_eq]
        have htag3 : database.BlobMetaEntry.db_tag (database.BlobMetaEntry.AeadTag tag) = ok 3#i64 := by
          unfold database.BlobMetaEntry.db_tag database.BlobMetaData.AeadTag
            database.BlobMetaData.Iv database.BlobMetaData.Salt database.BlobMetaData.EncryptedBy
          simp [h1_eq, h2_eq, h3_eq]
        obtain ⟨_, hm3, hins3, hupd3, -⟩ := hins.2 hm2 2#i64 (database.BlobMetaEntry.Iv iv)
        obtain ⟨_, hm4, hins4, hupd4, -⟩ := hins.2 hm3 3#i64 (database.BlobMetaEntry.AeadTag tag)
        obtain ⟨hsalt_len_spec, hgcm_len_spec, hseal⟩ :=
          hsealed salt dk s ct iv tag hsalt_eq hdrv_eq hs_eq hgcm_eq
        obtain ⟨s0, hs0_eq, hs0_len, hs0_hkdf⟩ :=
          hhkdf pw (alloc.vec.Vec.deref salt) keystore2_crypto.AES_256_KEY_LENGTH dk hdrv_eq'
        dsimp only [LegacyBlob.zvecSlice] at hs0_eq
        rw [hs_eq] at hs0_eq
        obtain rfl := Result.ok_injective hs0_eq
        have h32 : keystore2_crypto.AES_256_KEY_LENGTH.val = 32 := by
          unfold keystore2_crypto.AES_256_KEY_LENGTH; decide
        have hs_len : s.length = 32 := by
          simpa [h32] using hs0_len
        have hs_hkdf : ∀ b, LegacyBlob.PasswordBytes pw b → s.val = hkdf b salt.val 32 := by
          intro b hb
          simpa [h32, alloc.vec.Vec.deref] using hs0_hkdf b hb
        have hsalt_len : salt.val.length = 16 := hsalt_len_spec salt hsalt_eq
        obtain ⟨hct_len, hiv_len, htag_len⟩ := hgcm_len_spec super_key s ct iv tag hgcm_eq
        have hopen : gcmOpen s.val iv.val ct.val tag.val = some super_key.val :=
          hseal super_key s ct iv tag hgcm_eq
        have hperm : (ents hm4).Perm
            [(0#i64, database.BlobMetaEntry.EncryptedBy database.EncryptedBy.Password),
             (1#i64, database.BlobMetaEntry.Salt salt),
             (2#i64, database.BlobMetaEntry.Iv iv),
             (3#i64, database.BlobMetaEntry.AeadTag tag)] := by
          have hnd4 : (ents hm4).Nodup := List.Nodup.of_map Prod.fst (hins.1 hm4)
          have hnd_tgt : ([(0#i64, database.BlobMetaEntry.EncryptedBy database.EncryptedBy.Password),
              (1#i64, database.BlobMetaEntry.Salt salt),
              (2#i64, database.BlobMetaEntry.Iv iv),
              (3#i64, database.BlobMetaEntry.AeadTag tag)]).Nodup := by
            apply List.Nodup.of_map Prod.fst
            simp only [List.map_cons, List.map_nil]
            decide
          refine (List.perm_ext_iff_of_nodup hnd4 hnd_tgt).mpr fun e => ?_
          unfold MapUpdate at hupd1 hupd2 hupd3 hupd4
          have h4 := hupd4.1 e
          have h3 := hupd3.1 e
          have h2 := hupd2.1 e
          have h1 := hupd1.1 e
          simp only [hm0_emp, List.not_mem_nil, false_and, or_false] at h1
          constructor
          · intro he
            rcases h4.mp he with rfl | ⟨he3, _⟩
            · simp
            · rcases h3.mp he3 with rfl | ⟨he2, _⟩
              · simp
              · rcases h2.mp he2 with rfl | ⟨he1, _⟩
                · simp
                · rcases h1.mp he1 with rfl
                  simp
          · intro he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl
            · exact h4.mpr (Or.inr ⟨h3.mpr (Or.inr ⟨h2.mpr (Or.inr ⟨h1.mpr rfl, by dsimp; decide⟩), by dsimp; decide⟩), by dsimp; decide⟩)
            · exact h4.mpr (Or.inr ⟨h3.mpr (Or.inr ⟨h2.mpr (Or.inl rfl), by dsimp; decide⟩), by dsimp; decide⟩)
            · exact h4.mpr (Or.inr ⟨h3.mpr (Or.inl rfl), by dsimp; decide⟩)
            · exact h4.mpr (Or.inl rfl)
        apply Keystore2Verify.SpecStyle.spec_of_ok
        · unfold encrypt_with_password
          simp [hsalt_eq, hc1_ok, core.result.Result.Insts.CoreOpsTry.branch,
            hdrv_eq', hfstr, hffmt, core.hint.must_use, hc2_ok, hm0_eq,
            database.BlobMetaData.add, htag0, hins1, htag1, hins2,
            hs_eq, hgcm_eq, hc3_ok, htag2, hins3, htag3, hins4]
          rfl
        · exact ⟨salt, dk, s, iv, tag, hsalt_eq, hdrv_eq, hs_eq, hgcm_eq, hperm,
            hsalt_len, hiv_len, htag_len, hct_len, hs_len, hs_hkdf, hopen⟩

end keystore2.super_key.SuperKeyManager
