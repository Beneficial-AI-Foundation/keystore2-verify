import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Specs.Defs.EcCrypto

namespace Keystore2Verify.SuperKey
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.Globals
open alloc.vec
open keystore2_crypto.zvec.ZVec.Insts

/-! The metadata of the result is `BlobMetaData::new()` (an empty map, `BlobMetaDataNewSpec`) with
four entries added: `EncryptedBy` (tag 0), `Salt` (tag 1), `Iv` (tag 2) and `AeadTag` (tag 3). The
salt and the IV are random in the Rust, so the statements quantify over them; their lengths are
those of the assumptions about `generate_salt` (16 bytes) and `aes_gcm_encrypt` (an IV of 12
bytes, a tag of 16 bytes and a ciphertext as long as the plaintext). The context texts of the Rust
source are `In encrypt_with_password: Failed to generate salt.`,
`keystore2/src/super_key.rs:596: Failed to derive key from password.` and
`keystore2/src/super_key.rs:601: Failed to encrypt new super key.`. The root cause of each error is
a `keystore2_crypto` error. The empty `super_key` slice is not checked here. -/

/-- boundary(generate_salt, Password::derive_key_hkdf, aes_gcm_encrypt): the statement pins the
outcomes of the three calls (one call each, idealisation I3); the random number generator that
makes the salt and the IV, and the relation between the password, the salt, the derived key and
the ciphertext, are not stated.
dropped effect: the derived key `dk` (a `ZVec`) is zeroed and unlocked (`munlock`) when it
drops at the end of the call; the model does not represent the drop (idealisation I1).
conditional: if `generate_salt` returns the salt, `derive_key_hkdf` returns the key `dk`, and
`aes_gcm_encrypt` returns `(ct, iv, tag)`, the function returns `Ok((ct, m))`: the ciphertext is as
long as the super key `sk`, and the metadata `m` has exactly four entries, `EncryptedBy(Password)`
(tag 0), `Salt(salt)` (tag 1) with a salt of 16 bytes, `Iv(iv)` (tag 2) with an IV of 12 bytes and
`AeadTag(tag)` (tag 3) with a tag of 16 bytes. The view of `dk` as a slice is `s`. Hypotheses: the
outcomes of the calls; the hasher seed is available; the assumptions about `BlobMetaData::new` and
`HashMap::insert` on the metadata map (read through `ents`), about the lengths of the outputs of
`generate_salt` and `aes_gcm_encrypt`, and about `format`, `from_str_nonconst` and `Result::context`
at the three calls.
Intent: doc comment super_key.rs:586-588 (the encrypted super key is stored in the database with
this metadata) and `extract_super_key_from_key_entry` (super_key.rs:540-552), which decrypts a
stored key only when its metadata has `EncryptedBy(Password)`, a salt, an IV and a tag. -/
theorem SuperKeyManager_encrypt_with_password_ok (root : anyhow.Error → ErrRoot)
    (hc1 : CryptoStrCtxSpec root (alloc.vec.Vec Std.U8))
    (hc2 : CryptoCtxLaw root keystore2_crypto.zvec.ZVec)
    (hc3 : CryptoCtxLaw root ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) ×
      (alloc.vec.Vec Std.U8)))
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (ents : MetaEntries) (hins : MetaInsertSpec ents) (hseed : ExternalsMore.HasherSeeded)
    (hbnew : BlobMetaDataNewSpec ents) (hsl : KeystoreCryptoGenerateSaltSpec)
    (haesl : EcCrypto.AesGcmEncryptSpec)
    (sk : Slice Std.U8) (pw : keystore2_crypto.Password)
    (salt ct iv tag : alloc.vec.Vec Std.U8) (dk : keystore2_crypto.zvec.ZVec) (s : Slice Std.U8)
    (hsalt : keystore2_crypto.generate_salt = ok (.Ok salt))
    (hdk : keystore2_crypto.Password.derive_key_hkdf pw (Vec.deref salt)
      keystore2_crypto.AES_256_KEY_LENGTH = ok (.Ok dk))
    (hview : CoreOpsDerefDerefSliceU8.deref dk = ok s)
    (haes : keystore2_crypto.aes_gcm_encrypt sk s = ok (.Ok (ct, iv, tag))) :
    ∃ m, super_key.SuperKeyManager.encrypt_with_password sk pw = ok (.Ok (ct, m)) ∧
      (ents m.data).Perm
        [(0#i64, database.BlobMetaEntry.EncryptedBy database.EncryptedBy.Password),
         (1#i64, database.BlobMetaEntry.Salt salt), (2#i64, database.BlobMetaEntry.Iv iv),
         (3#i64, database.BlobMetaEntry.AeadTag tag)] ∧
      salt.val.length = 16 ∧ iv.val.length = 12 ∧ tag.val.length = 16 ∧
      ct.val.length = sk.length := by
  sorry

/-- boundary(keystore2_crypto::generate_salt): the statement pins the outcome of the call; the
random number generator is not stated.
conditional: if `generate_salt` returns a `keystore2_crypto` error `e`, the function returns
an error whose root cause is `e`. In the Rust source this path returns before the key is derived.
Hypotheses: the outcome of `generate_salt` and the assumption about `Result::context` at the
first call.
Intent: the `?` at super_key.rs:593 (a failed salt generation is passed on with a context). -/
theorem SuperKeyManager_encrypt_with_password_salt_error (root : anyhow.Error → ErrRoot)
    (hc1 : CryptoStrCtxSpec root (alloc.vec.Vec Std.U8))
    (sk : Slice Std.U8) (pw : keystore2_crypto.Password)
    (e : keystore2_crypto.error.Error)
    (hsalt : keystore2_crypto.generate_salt = ok (.Err e)) :
    ∃ e', super_key.SuperKeyManager.encrypt_with_password sk pw = ok (.Err e') ∧
      root e' = ErrRoot.crypto e := by
  sorry

/-- boundary(keystore2_crypto::generate_salt, Password::derive_key_hkdf): the statement pins the
outcomes of the two calls; the random number generator and the key derivation are not stated.
conditional: if `generate_salt` returns the salt and `derive_key_hkdf` returns a
`keystore2_crypto` error `e`, the function returns an error whose root cause is `e`. In the Rust
source this path returns before the metadata is built. Hypotheses: the outcomes of the two calls,
the assumptions about `format`, `from_str_nonconst` and `Result::context` at the first two
calls.
Intent: the `?` at super_key.rs:594-596 (a failed key derivation is passed on with a context). -/
theorem SuperKeyManager_encrypt_with_password_derive_error (root : anyhow.Error → ErrRoot)
    (hc1 : CryptoStrCtxSpec root (alloc.vec.Vec Std.U8))
    (hc2 : CryptoCtxLaw root keystore2_crypto.zvec.ZVec)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (sk : Slice Std.U8) (pw : keystore2_crypto.Password) (salt : alloc.vec.Vec Std.U8)
    (e : keystore2_crypto.error.Error)
    (hsalt : keystore2_crypto.generate_salt = ok (.Ok salt))
    (hdk : keystore2_crypto.Password.derive_key_hkdf pw (Vec.deref salt)
      keystore2_crypto.AES_256_KEY_LENGTH = ok (.Err e)) :
    ∃ e', super_key.SuperKeyManager.encrypt_with_password sk pw = ok (.Err e') ∧
      root e' = ErrRoot.crypto e := by
  sorry

/-- boundary(generate_salt, Password::derive_key_hkdf, aes_gcm_encrypt): the statement pins the
outcomes of the three calls (one call each, idealisation I3); the random number generator and the
cryptographic relation are not stated.
dropped effect: the derived key `dk` (a `ZVec`) is zeroed and unlocked (`munlock`) when it
drops; the model does not represent the drop (idealisation I1).
conditional: if the salt and the key `dk` are made and `aes_gcm_encrypt` returns a
`keystore2_crypto` error `e`, the function returns an error whose root cause is `e`. Hypotheses:
the outcomes of the calls (including the view `s` of `dk`); the assumption about
`derive_key_hkdf` (`DeriveKeyHkdfSpec`), by which `s` has 32 bytes, a key length that
`aes_gcm_encrypt` accepts (crypto/lib.rs:154-157), so `e` is not its key-length error but a failed
random IV or encryption; the hasher seed is available; the assumptions about `BlobMetaData::new`
and `HashMap::insert` on the metadata map, `format`, `from_str_nonconst` and `Result::context` at
the three calls.
Intent: the context message super_key.rs:601 (a failed encryption is reported to the caller). -/
theorem SuperKeyManager_encrypt_with_password_aes_error (root : anyhow.Error → ErrRoot)
    (hc1 : CryptoStrCtxSpec root (alloc.vec.Vec Std.U8))
    (hc2 : CryptoCtxLaw root keystore2_crypto.zvec.ZVec)
    (hc3 : CryptoCtxLaw root ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) ×
      (alloc.vec.Vec Std.U8)))
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (ents : MetaEntries) (hins : MetaInsertSpec ents) (hseed : ExternalsMore.HasherSeeded)
    (hbnew : BlobMetaDataNewSpec ents) (hdkl : DeriveKeyHkdfSpec)
    (sk : Slice Std.U8) (pw : keystore2_crypto.Password) (salt : alloc.vec.Vec Std.U8)
    (dk : keystore2_crypto.zvec.ZVec) (s : Slice Std.U8)
    (e : keystore2_crypto.error.Error)
    (hsalt : keystore2_crypto.generate_salt = ok (.Ok salt))
    (hdk : keystore2_crypto.Password.derive_key_hkdf pw (Vec.deref salt)
      keystore2_crypto.AES_256_KEY_LENGTH = ok (.Ok dk))
    (hview : CoreOpsDerefDerefSliceU8.deref dk = ok s)
    (haes : keystore2_crypto.aes_gcm_encrypt sk s = ok (.Err e)) :
    ∃ e', super_key.SuperKeyManager.encrypt_with_password sk pw = ok (.Err e') ∧
      root e' = ErrRoot.crypto e := by
  sorry

end Keystore2Verify.SuperKey
