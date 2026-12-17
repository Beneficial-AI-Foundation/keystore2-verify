/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Specs.Defs.Utils
import Keystore2Verify.Specs.Defs.EcCrypto
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::utils::AesGcm`

The blanket implementation of the trait `AesGcm` for every type `T` that has an AES key
(`AesGcmKey`): `decrypt` and `encrypt` take the key from `self` and call `aes_gcm_decrypt` and
`aes_gcm_encrypt` of `keystore2_crypto`. They return the result of that call, and keep the root
cause of its error when they add a context to it.

Source: "keystore2/src/utils.rs"
-/

namespace keystore2.utils.AesGcm.Blanket
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Utils

@[local step]
private theorem crypto_ctx_spec {T : Type} {root : anyhow.Error → ErrRoot}
    (hctx : CryptoCtxSpec root T)
    (r : core.result.Result T keystore2_crypto.error.Error) (s : String) :
    core.result.Result.Insts.AnyhowContext.context
      (anyhow.context.ext.StdError.Blanket keystore2_crypto.error.Error.Insts.CoreErrorError)
      alloc.string.String.Insts.CoreFmtDisplay r s
      ⦃ result => match result with
        | .Ok z => r = .Ok z
        | .Err e => ∃ x, r = .Err x ∧ root e = ErrRoot.crypto x ⦄ := by
  cases r with
  | Ok c => exact Keystore2Verify.SpecStyle.spec_of_ok (hctx.1 c s) rfl
  | Err x =>
    obtain ⟨e, he, hroot⟩ := hctx.2 x s
    exact Keystore2Verify.SpecStyle.spec_of_ok he ⟨x, rfl, hroot⟩

/-- **Spec theorem for `keystore2::utils::{impl keystore2::utils::AesGcm for T}::decrypt`**

boundary(keystore2_crypto::aes_gcm_decrypt): the statement pins the ciphertext, the IV, the tag
and the key, and the outcome `r` of the call; the model does not compute the decryption (one call
per statement, idealisation I3).
conditional: let `k` be the key of `self` and let `aes_gcm_decrypt data iv tag k` return `r`. Then
`decrypt` returns `Ok z` when `r` is `Ok z`, and an `Err` whose root cause is `x`, a
`keystore2_crypto::error::Error`, when `r` is `Err x`. Hypotheses: the key call returns `k` (`hk`)
and the decryption call returns `r` (`hdec`); the shared assumptions about `from_str_nonconst` and
`format` (the message is built before the call to `context`), and `CryptoCtxSpec` for the `context`
call, which keeps an `Ok` and the root cause of an `Err`.
Intent: the doc comment of `AesGcm::decrypt` (utils.rs:686-688: it deciphers `data` with the IV
and the AEAD tag, the key material coming from the implementation) and the blanket implementation
utils.rs:703-706, which returns the plaintext of `aes_gcm_decrypt` under the key of `self`, and its
error with the context "Decryption failed", so its root cause is kept. -/
@[step]
theorem decrypt_spec {T : Type} (inst : utils.AesGcmKey T) (self : T)
    (data iv tag k : Slice Std.U8)
    (r : core.result.Result keystore2_crypto.zvec.ZVec keystore2_crypto.error.Error)
    (root : anyhow.Error → ErrRoot) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (hk : inst.key self = ok k)
    (hdec : keystore2_crypto.aes_gcm_decrypt data iv tag k = ok r) :
    decrypt inst self data iv tag
      ⦃ (result : core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) =>
      match result with
      | .Ok z => r = .Ok z
      | .Err e => ∃ x, r = .Err x ∧ root e = ErrRoot.crypto x ⦄ := by
  unfold decrypt
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hk as ⟨s, hs⟩
  subst hs
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hdec as ⟨r', hr'⟩
  subst hr'
  step*
  cases result <;> exact result_post

/-- **Spec theorem for `keystore2::utils::{impl keystore2::utils::AesGcm for T}::encrypt`**

boundary(keystore2_crypto::aes_gcm_encrypt): `keystore2_crypto::aes_gcm_encrypt` is left opaque
by extraction, so on the `Ok` path the ciphertext/IV/tag lengths, key-size constraint, and
authenticated opening postconditions come directly from its contracts (`EcCrypto.AesGcmEncryptSpec`,
`AesGcmEncryptKeySpec`, and `SuperKey.AesGcmSealSpec`), while the extracted `AesGcm::encrypt`
proves key retrieval (`AesGcmKey::key`), delegation to `aes_gcm_encrypt`, and `.context` error
wrapping (`CryptoCtxSpec`). The statement pins the plaintext and the key, and
the outcome `r` of the call on both outcomes (`henc`); the IV comes from the random number
generator, whose state the model does not represent (one call per statement, idealisation I3).
The observation `ivGen` of the IV generation is tied to the call only when `r` is `Ok` (`hkey`);
when `r` is `Err`, this statement leaves `ivGen` unconstrained.
conditional: let `aes_gcm_encrypt plaintext k` return `r`, for the key `k` of `self`. When `r` is
`Ok (ciphertext, iv, tag)`, `encrypt` returns it; the returned IV, ciphertext and tag authenticate
and open to the input plaintext under `k` by `AesGcmSealSpec`, the ciphertext is as long as the
plaintext, the IV has 12 bytes, the tag 16, and the key has 16 or 32 bytes (AES-128 or AES-256).
When `r` is `Err x`, `encrypt` returns an `Err` whose root cause is `x`, a
`keystore2_crypto::error::Error`. Deriving which of the two named causes `x` is from `ivGen`
additionally requires `AesGcmEncryptKeySpec ivGen`, which this statement does not assume on an
error: with it, `x` is `RandomNumberGenerationFailed` when the IV could not be generated, whatever
the length of the key (the IV is generated before the key is checked), and `InvalidKeyLength` when
it was generated and the key has neither 16 nor 32 bytes. Hypotheses: the key call returns `k`
(`hk`) and the encryption call returns `r` (`henc`); the shared assumptions about
`from_str_nonconst` and `format`, and `CryptoCtxSpec` for the `context` call; only when `r` is
`Ok`: the assumptions about the lengths of the result of `aes_gcm_encrypt`
(`EcCrypto.AesGcmEncryptSpec`), about the opening of its result (`SuperKey.AesGcmSealSpec`) and
about its key-size cases (`AesGcmEncryptKeySpec`, with the observation `ivGen` of the IV
generation).
Intent: the doc comment of `AesGcm::encrypt` (utils.rs:691-693: the ciphertext, the IV and the
AEAD tag, with AES128 or AES256) and of `aes_gcm_encrypt` (keystore2/src/crypto/lib.rs:143-146:
128- and 256-bit keys only, AES-GCM with a generated IV), whose callers store the IV and the tag as
blob metadata; crypto/lib.rs:147-152 (the IV is generated first and its failure returned at once)
and the check crypto/lib.rs:154-157; the blanket implementation utils.rs:708-710 (the error of
`aes_gcm_encrypt` is returned with the context "Encryption failed.", so its root cause is
kept). -/
@[step]
theorem encrypt_spec {T : Type} (inst : utils.AesGcmKey T) (self : T)
    (plaintext k : Slice Std.U8)
    (r : core.result.Result
      (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8)
      keystore2_crypto.error.Error)
    (root : anyhow.Error → ErrRoot) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : CryptoCtxSpec root
      (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8))
    (gcmOpen : Keystore2Verify.SuperKey.GcmOpenFn) (ivGen : Slice Std.U8 → Slice Std.U8 → Bool)
    (hlen : ∀ c, r = .Ok c → Keystore2Verify.EcCrypto.AesGcmEncryptSpec)
    (hseal : ∀ c, r = .Ok c → Keystore2Verify.SuperKey.AesGcmSealSpec gcmOpen)
    (hkey : ∀ c, r = .Ok c → AesGcmEncryptKeySpec ivGen)
    (hk : inst.key self = ok k)
    (henc : keystore2_crypto.aes_gcm_encrypt plaintext k = ok r) :
    encrypt inst self plaintext
      ⦃ (result : core.result.Result
          (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8) anyhow.Error) =>
      match result with
      | .Ok c => r = .Ok c ∧ c.1.val.length = plaintext.length ∧
          c.2.1.val.length = 12 ∧ c.2.2.val.length = 16 ∧ (k.length = 16 ∨ k.length = 32) ∧
          gcmOpen k.val c.2.1.val c.1.val c.2.2.val = some plaintext.val
      | .Err e => ∃ x, r = .Err x ∧ root e = ErrRoot.crypto x ⦄ := by
  unfold encrypt
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hk as ⟨s, hs⟩
  subst hs
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr henc as ⟨r', hr'⟩
  subst hr'
  step*
  cases result with
  | Ok c =>
    rcases c with ⟨ct, iv, tag⟩
    dsimp only at result_post
    subst r'
    obtain ⟨hct, hiv, htag⟩ := hlen _ rfl plaintext s ct iv tag henc
    have hopen := hseal _ rfl plaintext s ct iv tag henc
    have hkSpec := hkey _ rfl plaintext s _ henc
    have hsize : s.length = 16 ∨ s.length = 32 := by
      by_contra hn
      push Not at hn
      cases hgen : ivGen plaintext s
      · cases hkSpec.1 hgen
      · cases hkSpec.2 hgen hn.1 hn.2
    exact ⟨rfl, hct, hiv, htag, hsize, hopen⟩
  | Err e => exact result_post

end keystore2.utils.AesGcm.Blanket

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open utils.AesGcm renaming Blanket.decrypt → aesGcmDecrypt, Blanket.encrypt → aesGcmEncrypt

/-- conditional: failure of the key accessor propagates before IV generation or encryption.
Intent: the blanket implementation evaluates `self.key()` at utils.rs:709. -/
theorem AesGcm_encrypt_key_fails {T : Type} (inst : utils.AesGcmKey T) (self : T)
    (plaintext : Slice Std.U8) (e : Error) (hk : inst.key self = fail e) :
    aesGcmEncrypt inst self plaintext = fail e := by
  simp [aesGcmEncrypt, hk]

end Keystore2Verify.Utils
