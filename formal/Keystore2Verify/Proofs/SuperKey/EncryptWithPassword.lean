import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Specs.Defs.EcCrypto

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
    (hsalt : keystore2_crypto.generate_salt ⦃ fun _ => True ⦄)
    (hderive : ∀ salt, keystore2_crypto.generate_salt = ok (.Ok salt) →
      CryptoCtxLaw root keystore2_crypto.zvec.ZVec ∧ AllocFmtFormatSpec ∧
      CoreFmtArgumentsFromStrNonconstSpec ∧
      keystore2_crypto.Password.derive_key_hkdf pw (Vec.deref salt)
        keystore2_crypto.AES_256_KEY_LENGTH ⦃ fun _ => True ⦄)
    (hencrypt : ∀ salt dk, keystore2_crypto.generate_salt = ok (.Ok salt) →
      keystore2_crypto.Password.derive_key_hkdf pw (Vec.deref salt)
        keystore2_crypto.AES_256_KEY_LENGTH = ok (.Ok dk) →
      CryptoCtxLaw root ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) ×
        (alloc.vec.Vec Std.U8)) ∧
      MetaInsertSpec ents ∧ ExternalsMore.HasherSeeded ∧ BlobMetaDataNewSpec ents ∧
      DeriveKeyHkdfSpec hkdf ∧
      ∃ s, CoreOpsDerefDerefSliceU8.deref dk = ok s ∧
        keystore2_crypto.aes_gcm_encrypt super_key s ⦃ fun _ => True ⦄)
    (hsealed : ∀ salt dk s ct iv tag, keystore2_crypto.generate_salt = ok (.Ok salt) →
      keystore2_crypto.Password.derive_key_hkdf pw (Vec.deref salt)
        keystore2_crypto.AES_256_KEY_LENGTH = ok (.Ok dk) →
      CoreOpsDerefDerefSliceU8.deref dk = ok s →
      keystore2_crypto.aes_gcm_encrypt super_key s = ok (.Ok (ct, iv, tag)) →
      KeystoreCryptoGenerateSaltSpec ∧ EcCrypto.AesGcmEncryptSpec ∧ AesGcmSealSpec gcmOpen) :
    encrypt_with_password super_key pw ⦃ (result :
        core.result.Result (alloc.vec.Vec Std.U8 × database.BlobMetaData) anyhow.Error) =>
      match result with
      | .Ok (ct, m) => ∃ salt dk s iv tag,
          keystore2_crypto.generate_salt = ok (.Ok salt) ∧
          keystore2_crypto.Password.derive_key_hkdf pw (Vec.deref salt)
            keystore2_crypto.AES_256_KEY_LENGTH = ok (.Ok dk) ∧
          CoreOpsDerefDerefSliceU8.deref dk = ok s ∧
          keystore2_crypto.aes_gcm_encrypt super_key s = ok (.Ok (ct, iv, tag)) ∧
          (ents m.data).Perm
            [(0#i64, database.BlobMetaEntry.EncryptedBy database.EncryptedBy.Password),
             (1#i64, database.BlobMetaEntry.Salt salt), (2#i64, database.BlobMetaEntry.Iv iv),
             (3#i64, database.BlobMetaEntry.AeadTag tag)] ∧
          salt.val.length = 16 ∧ iv.val.length = 12 ∧ tag.val.length = 16 ∧
          ct.val.length = super_key.length ∧ s.length = 32 ∧
          (∀ b, LegacyBlob.PasswordBytes pw b → s.val = hkdf b salt.val 32) ∧
          gcmOpen s.val iv.val ct.val tag.val = some super_key.val
      | .Err e =>
          (∃ x, keystore2_crypto.generate_salt = ok (.Err x) ∧ root e = ErrRoot.crypto x) ∨
          (∃ salt x, keystore2_crypto.generate_salt = ok (.Ok salt) ∧
            keystore2_crypto.Password.derive_key_hkdf pw (Vec.deref salt)
              keystore2_crypto.AES_256_KEY_LENGTH = ok (.Err x) ∧
            root e = ErrRoot.crypto x) ∨
          (∃ salt dk s x, keystore2_crypto.generate_salt = ok (.Ok salt) ∧
            keystore2_crypto.Password.derive_key_hkdf pw (Vec.deref salt)
              keystore2_crypto.AES_256_KEY_LENGTH = ok (.Ok dk) ∧
            CoreOpsDerefDerefSliceU8.deref dk = ok s ∧
            keystore2_crypto.aes_gcm_encrypt super_key s = ok (.Err x) ∧
            root e = ErrRoot.crypto x) ⦄ := by
  sorry

end keystore2.super_key.SuperKeyManager
