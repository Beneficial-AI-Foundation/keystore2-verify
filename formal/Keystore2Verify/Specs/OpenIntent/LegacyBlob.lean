/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Specs.Defs.EcCrypto

/-!
# Open intent statements for `LegacyBlob`

Each `def` here states an intended behaviour as a `Prop`. None has a proof, and no theorem assumes
any of them. The proved statements about the same functions are in `Proofs/`.
-/

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open legacy_blob.LegacyBlobLoader
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
open Aeneas.Std.alloc.vec.Vec renaming deref → vecDeref
open keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error renaming try_from → tryFromVec

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::load_super_key`**

boundary(keystore2_crypto::Password::derive_key_pbkdf2, keystore2_crypto::aes_gcm_decrypt): the
statement pins the password, the salt, the key size, the encrypted key, the IV, the tag and the
outcomes of the two calls (one call each, idealisation I3); the model computes neither PBKDF2 nor
AES-GCM, which stand as the functions `kdf` and `gcmOpen`.
dropped effect: when the derived key `key` (a `ZVec`) drops with a nonempty buffer, it wipes the
buffer and attempts to unlock the memory while the error is returned; the model runs no destructor
(idealisation I1).
conditional: if the super key file holds a `PwEncrypted` value with the bit `ENCRYPTED` set, the
key derivation returns `key` with the bytes `ks`, and `aes_gcm_decrypt` returns an error `e`,
`load_super_key` returns an error whose root cause is `e` (class `crypto`); `ks` is PBKDF2 (`kdf`)
of the bytes of the password, the salt and the key size; and either the tag does not authenticate
the encrypted key under `ks` with the first 12 bytes of the IV (`gcmOpen` gives `none`: for example
a wrong password) and `e` is `DecryptionFailed`, or `e` is a `ZVec` error (the `mlock` of the
plaintext buffer fails). Hypotheses: those of `load_super_key_decrypted` without the length of the
plaintext, with the outcome `Err e` of the decryption.
open: verification of this intended behaviour is incomplete
The assumption about `aes_gcm_decrypt` (`AesGcmOpenSpec`) states its error for an encrypted key of
fewer than 2^31 bytes only.
Intent: the code legacy_blob.rs:1325-1326 ("while trying to decrypt legacy super key blob.") and
crypto/lib.rs:105-139 (`DecryptionFailed` when `AES_gcm_decrypt` returns false, after
`ZVec::new(data.len())?`). -/
def load_super_key_decrypt_err_intent : Prop :=
  ∀ (root : anyhow.Error → ErrRoot) (_hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (_hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (_hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64)
    (_hrgb : ReadGenericBlobForwardContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (_hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (_hcc : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8)
    (gcmOpen : List Std.U8 → List Std.U8 → List Std.U8 → List Std.U8 → Option (List Std.U8))
    (_hdl : DeriveKeyPbkdf2Spec kdf) (_hgcm : AesGcmOpenSpec gcmOpen) (pwb : List Std.U8)
    (_hpw : PasswordBytes pw pwb)
    (bs : List Std.U8) (_hfile : file (superKeyFileBytes (view self.path) user) = some (.bytes bs))
    (_hhdr : BlobHeaderOk bs)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (_hv : BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (_hfl : Nat.testBit (blobByte bs 2) 0 = true) (key : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8) (e : keystore2_crypto.error.Error)
    (_hder : keystore2_crypto.Password.derive_key_pbkdf2 pw (vecDeref salt) n = ok (.Ok key))
    (_hk : zvecSlice key = ok ks)
    (_hdec : keystore2_crypto.aes_gcm_decrypt (vecDeref data) (vecDeref iv) (vecDeref tag) ks =
      ok (.Err e)),
    load_super_key self user pw
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = ErrRoot.crypto e ∧
        ks.val = kdf pwb salt.val n.val ∧
        ((e = .DecryptionFailed ∧ gcmOpen ks.val (iv.val.take 12) data.val tag.val = none) ∨
          ∃ ze, e = .ZVec ze) ⦄

end Keystore2Verify.LegacyBlob
