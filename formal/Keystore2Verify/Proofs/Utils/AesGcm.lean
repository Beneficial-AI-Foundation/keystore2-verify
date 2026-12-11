import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Specs.Defs.Utils
import Keystore2Verify.Specs.Defs.EcCrypto

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open utils.AesGcm renaming Blanket.decrypt → aesGcmDecrypt, Blanket.encrypt → aesGcmEncrypt
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr

/-- boundary(keystore2_crypto::aes_gcm_decrypt): the statement pins the ciphertext, the IV, the tag
and the key, and the outcome of the call; the model does not compute the decryption (one call per
statement, idealisation I3).
conditional: let `k` be the key of `self` and let `aes_gcm_decrypt data iv tag k` return
`Ok z`. Then `decrypt` returns `Ok z`. Hypotheses: the key call returns `k` (`hk`) and the
decryption call returns `ok (Ok z)` (`hdec`); the shared assumptions about `from_str_nonconst`
and `format` (the message is built before the call to `context`), and `CryptoCtxLaw` for the
`context` call, which keeps an `Ok`.
Intent: the doc comment of `AesGcm::decrypt` (utils.rs:686-688: it deciphers `data` with the IV
and the AEAD tag, the key material coming from the implementation) and the blanket implementation
utils.rs:703-706, which returns the plaintext of `aes_gcm_decrypt` under the key of `self`. -/
theorem AesGcm_decrypt_ok {T : Type} (inst : utils.AesGcmKey T) (self : T)
    (data iv tag k : Slice Std.U8) (z : keystore2_crypto.zvec.ZVec)
    (root : anyhow.Error → ErrRoot) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : CryptoCtxLaw root keystore2_crypto.zvec.ZVec)
    (hk : inst.key self = ok k)
    (hdec : keystore2_crypto.aes_gcm_decrypt data iv tag k = ok (ROk z)) :
    aesGcmDecrypt inst self data iv tag = ok (ROk z) := by
  sorry

/-- boundary(keystore2_crypto::aes_gcm_decrypt): the statement pins the ciphertext, the IV, the tag
and the key, and the outcome of the call (one call per statement, idealisation I3).
conditional: let `aes_gcm_decrypt data iv tag k` return `Err x`, for the key `k` of `self`.
Then `decrypt` returns an `Err` whose root cause is `x`, a `keystore2_crypto::error::Error`.
Hypotheses: as for `AesGcm_decrypt_ok`, with `hdec` returning `ok (Err x)`.
Intent: the blanket implementation utils.rs:703-706 (the error of `aes_gcm_decrypt` is returned
with the context "Decryption failed", so its root cause is kept). -/
theorem AesGcm_decrypt_err {T : Type} (inst : utils.AesGcmKey T) (self : T)
    (data iv tag k : Slice Std.U8) (x : keystore2_crypto.error.Error)
    (root : anyhow.Error → ErrRoot) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : CryptoCtxLaw root keystore2_crypto.zvec.ZVec)
    (hk : inst.key self = ok k)
    (hdec : keystore2_crypto.aes_gcm_decrypt data iv tag k = ok (RErr x)) :
    ∃ e, aesGcmDecrypt inst self data iv tag = ok (RErr e) ∧ root e = ErrRoot.crypto x := by
  sorry

/-- conditional: failure of the key accessor propagates before IV generation or encryption.
Intent: the blanket implementation evaluates `self.key()` at utils.rs:709. -/
theorem AesGcm_encrypt_key_fails {T : Type} (inst : utils.AesGcmKey T) (self : T)
    (plaintext : Slice Std.U8) (e : Error) (hk : inst.key self = fail e) :
    aesGcmEncrypt inst self plaintext = fail e := by
  simp [aesGcmEncrypt, hk]

/-- boundary(keystore2_crypto::aes_gcm_encrypt): the statement pins the plaintext and the key, and
the outcome of the call; the IV comes from the random number generator, whose state the model does
not represent (one call per statement, idealisation I3).
conditional: let `aes_gcm_encrypt plaintext k` return `Ok (ciphertext, iv, tag)`, for the key `k`
of `self`. The returned IV, ciphertext and tag authenticate and open to the input plaintext under
`k` by `AesGcmSealSpec`. The ciphertext is as long as the plaintext, the IV
has 12 bytes, the tag 16, and the key has 16 or 32 bytes (AES-128 or AES-256). Hypotheses: the key
call returns `k` (`hk`) and the encryption call returns `ok (Ok r)` (`henc`); the assumptions about
the lengths of the result of `aes_gcm_encrypt` and about its key-size cases, with the observation
`ivGen` of the IV generation; the shared assumptions about `from_str_nonconst` and `format`, and
`CryptoCtxLaw` for the `context` call.
Intent: the doc comment of `AesGcm::encrypt` (utils.rs:691-693: the ciphertext, the IV and the
AEAD tag, with AES128 or AES256) and of `aes_gcm_encrypt` (keystore2/src/crypto/lib.rs:143-146:
128- and 256-bit keys, AES-GCM with a generated IV), whose callers store the IV and the tag as
blob metadata. -/
theorem AesGcm_encrypt_ok {T : Type} (inst : utils.AesGcmKey T) (self : T)
    (plaintext k : Slice Std.U8)
    (r : alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8)
    (root : anyhow.Error → ErrRoot) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : CryptoCtxLaw root
      (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8))
    (hlen : EcCrypto.AesGcmEncryptSpec)
    (gcmOpen : SuperKey.GcmOpenFn) (hseal : SuperKey.AesGcmSealSpec gcmOpen)
    (ivGen : Slice Std.U8 → Slice Std.U8 → Bool) (hkey : AesGcmEncryptKeySpec ivGen)
    (hk : inst.key self = ok k)
    (henc : keystore2_crypto.aes_gcm_encrypt plaintext k = ok (ROk r)) :
    aesGcmEncrypt inst self plaintext = ok (ROk r) ∧ r.1.val.length = plaintext.length ∧
      r.2.1.val.length = 12 ∧ r.2.2.val.length = 16 ∧ (k.length = 16 ∨ k.length = 32) ∧
      gcmOpen k.val r.2.1.val r.1.val r.2.2.val = some plaintext.val := by
  sorry

/-- boundary(keystore2_crypto::aes_gcm_encrypt): the statement pins the plaintext and the key, the
observation `ivGen` of the IV generation and the call's return (one call per statement,
idealisation I3).
conditional: if the IV could not be generated in the call `aes_gcm_encrypt plaintext k`, for the
key `k` of `self`, and the call returns, `encrypt` returns an `Err` whose root cause is
`RandomNumberGenerationFailed`, whatever the length of the key: the IV is generated before the key
is checked. Hypotheses: as for `AesGcm_encrypt_ok`, without the length assumption, with
`ivGen plaintext k = false` and the call returning `r`.
Intent: keystore2/src/crypto/lib.rs:147-152 (the IV is generated first and its failure returned at
once) and the blanket implementation utils.rs:708-710 (the root cause is kept). -/
theorem AesGcm_encrypt_iv_failed {T : Type} (inst : utils.AesGcmKey T) (self : T)
    (plaintext k : Slice Std.U8)
    (root : anyhow.Error → ErrRoot) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : CryptoCtxLaw root
      (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8))
    (ivGen : Slice Std.U8 → Slice Std.U8 → Bool) (hkey : AesGcmEncryptKeySpec ivGen)
    (hk : inst.key self = ok k) (hiv : ivGen plaintext k = false)
    (r : core.result.Result (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8)
      keystore2_crypto.error.Error)
    (henc : keystore2_crypto.aes_gcm_encrypt plaintext k = ok r) :
    ∃ e, aesGcmEncrypt inst self plaintext = ok (RErr e) ∧
      root e = ErrRoot.crypto .RandomNumberGenerationFailed := by
  sorry

/-- boundary(keystore2_crypto::aes_gcm_encrypt): the statement pins the plaintext and the key, the
observation `ivGen` of the IV generation and the call's return (one call per statement,
idealisation I3).
conditional: if the IV was generated in the call `aes_gcm_encrypt plaintext k`, the key `k` of
`self` has neither 16 nor 32 bytes, and the call returns, `encrypt` returns an `Err` whose root
cause is `InvalidKeyLength`. Hypotheses: as for `AesGcm_encrypt_iv_failed`, with
`ivGen plaintext k = true` and the two length conditions.
Intent: the doc comment keystore2/src/crypto/lib.rs:143-146 (128- and 256-bit keys only) and the
check crypto/lib.rs:154-157; the blanket implementation utils.rs:708-710 (the root cause is
kept). -/
theorem AesGcm_encrypt_invalid_key {T : Type} (inst : utils.AesGcmKey T) (self : T)
    (plaintext k : Slice Std.U8)
    (root : anyhow.Error → ErrRoot) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : CryptoCtxLaw root
      (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8))
    (ivGen : Slice Std.U8 → Slice Std.U8 → Bool) (hkey : AesGcmEncryptKeySpec ivGen)
    (hk : inst.key self = ok k) (hiv : ivGen plaintext k = true)
    (h16 : k.length ≠ 16) (h32 : k.length ≠ 32)
    (r : core.result.Result (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8)
      keystore2_crypto.error.Error)
    (henc : keystore2_crypto.aes_gcm_encrypt plaintext k = ok r) :
    ∃ e, aesGcmEncrypt inst self plaintext = ok (RErr e) ∧
      root e = ErrRoot.crypto .InvalidKeyLength := by
  sorry

/-- boundary(keystore2_crypto::aes_gcm_encrypt): the statement pins the plaintext and the key, and
the outcome of the call (one call per statement, idealisation I3).
conditional: let `aes_gcm_encrypt plaintext k` return `Err x`, for the key `k` of `self`.
Then `encrypt` returns an `Err` whose root cause is `x`, a `keystore2_crypto::error::Error`.
Hypotheses: as for `AesGcm_encrypt_ok`, with `henc` returning `ok (Err x)`.
Intent: the blanket implementation utils.rs:708-710 (the error of `aes_gcm_encrypt` is returned
with the context "Encryption failed.", so its root cause is kept). -/
theorem AesGcm_encrypt_err {T : Type} (inst : utils.AesGcmKey T) (self : T)
    (plaintext k : Slice Std.U8) (x : keystore2_crypto.error.Error)
    (root : anyhow.Error → ErrRoot) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : CryptoCtxLaw root
      (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8))
    (hk : inst.key self = ok k)
    (henc : keystore2_crypto.aes_gcm_encrypt plaintext k = ok (RErr x)) :
    ∃ e, aesGcmEncrypt inst self plaintext = ok (RErr e) ∧ root e = ErrRoot.crypto x := by
  sorry

end Keystore2Verify.Utils
