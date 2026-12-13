import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Specs.Defs.EcCrypto

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::load_super_key`

`load_super_key` reads the legacy super key file of a user. It returns `None` for a user without
a super key, decrypts the key with a key derived from the password when the file is encrypted,
and returns the key as it is for the unencrypted super keys of 2019.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open Aeneas.Std.alloc.vec.Vec renaming deref → vecDeref
open keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error renaming try_from → tryFromVec

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::load_super_key`**

boundary(keystore2_crypto::Password::derive_key_pbkdf2, ZVec::try_from): `load_super_key` reads
the file `<root>/user_<user>/.masterkey` (`superKeyFileBytes`) with `read_generic_blob`, whose
contract relates its outcome to the partial observation `file` of those bytes: the statement pins
the exact outcome `fr` at that path (`some fr`). It also pins the outcome of the key derivation
(one call, idealisation I3; the model does not compute it) and of the conversion of the value into
a `ZVec` (one call), which locks its memory with `mlock` (ambient state; ledger row BD-094).
dropped effect: for an unencrypted Keymaster blob, the `ZVec` `z` of its `Decrypted` value is
dropped when the function returns the error. Discarding a nonempty plaintext `ZVec` runs
`ZVec::drop`, which wipes its bytes and attempts to unlock them (`munlock`), and logs with `error!`
when `munlock` fails (crypto/zvec.rs:74-89); an enabled logger that panics could unwind there, so
the typed error would not be returned. Idealisation I1 erases `Drop::drop`, which excludes that
run; S1 had no premise about `ZVec::drop`, and none is added here, so that the S1 statements
follow from this one.
conditional: where the file is read, `bs` are its bytes; a super key file holds a `PwEncrypted`
value: the IV, the tag and the encrypted key of the file, its salt, and the key size of its type
(16 bytes for type 2, 32 for type 7). Bit 0 of the flags (`ENCRYPTED`) says whether the key is
encrypted with a key derived from the password. Then:
if the file is absent, `load_super_key` returns `Ok None`;
if the file cannot be opened or read, or is shorter than its header or its value, or is an
unencrypted Keymaster blob (`BlobKmPlain`) whose value cannot be converted into a `ZVec` (`zconv`
gives an error: its `mlock` fails), it returns an error of class `other` (an `io::Error`,
`Error::BadLen` or a `ZVec` error);
if the file has another version than 3, or is a super key without a salt, or has an unknown type,
it returns an error whose root cause is `Rc VALUE_CORRUPTED`, the number 8 (class `ks`);
if the file holds a blob value other than `PwEncrypted` (a file of another type), or is an
unencrypted Keymaster blob whose value the conversion into a `ZVec` turns into `z`, it returns an
error whose root cause is `Rc VALUE_CORRUPTED` (class `ks`);
if it holds a `PwEncrypted` value with the bit `ENCRYPTED` set and the key derivation returns an
error `e`, it returns an error whose root cause is `e` (class `crypto`), and `e` is a `ZVec` error:
the salt of the file has 16 bytes and the key size is 16 or 32, so only the `mlock` of the new key
can fail; in the Rust source this path returns before `aes_gcm_decrypt` is called;
if it holds a `PwEncrypted` value with the bit `ENCRYPTED` clear (an unencrypted super key, from
b/141955555) and `ZVec::try_from` returns `z` for the encrypted-key field, it returns
`Ok (Some z)`, and the slice view of `z` holds exactly the value of the file; if `try_from` returns
an error, it returns an error whose root cause is a `ZVec` error (class `other`). In the Rust source
this path does not derive a key.
The path where the key derivation returns a key is not covered here: it is the subject of the open
statements `load_super_key_decrypted` and `load_super_key_decrypt_err`, and this statement assumes
that on that path the derivation returns an error (`henc`).
Hypotheses: the contract for `read_generic_blob` (`ReadGenericBlobContract`, on the 64-bit AArch64
extraction target `h64`, EXTRACTION.md:49-52) and the outcome `fr` of `file`; when the file holds a
`PwEncrypted` value, its fields are `iv`, `tag`, `data`, `salt` and `n` (`hv`); the `context`
assumption for an `anyhow::Error` (`AnyWalkedCtxSpec`), which keeps the root cause of an error of
`read_generic_blob`, whose cause chain the contract says can be walked (`walks`); the message
assumptions; the path is built by the external functions of `PathSpecs`, and twice its bytes are
at most `isize::MAX` bytes (idealisation I5). Only for a corrupted file or a file of a wrong type:
the value 8 of the constant `VALUE_CORRUPTED` (`ValueCorruptedSpec`), and for a wrong type the
`context` assumption for a `keystore2::error::Error`. Only for a `PwEncrypted` value with the bit
`ENCRYPTED` set: the `context` assumption for a crypto error, the assumption about
`derive_key_pbkdf2` and its outcome (`henc`). Only for a `PwEncrypted` value with the bit
`ENCRYPTED` clear: the `context` assumption for a `ZVec` error, that `try_from` returns, and the
assumption about `try_from` when it returns `Ok` (`hplain`).
Intent: the result type of `load_super_key` (legacy_blob.rs:1313-1314: `Option<ZVec>`) and the
caller legacy_importer.rs:719-742 (`None` gives `KEY_NOT_FOUND`: no legacy super key to import).
Intent: the code legacy_blob.rs:1316 (the error of the read is returned with the context "While
loading super key."), the code of `new_from_stream` (457-460: the error of the conversion is
returned with a context) and the test `read_golden_key_blob_too_short_test`
(legacy_blob/tests.rs:138-145).
Intent: the code of `new_from_stream` (legacy_blob.rs:384-387, 462-470: "Super key without salt
for key derivation.").
Intent: the code legacy_blob.rs:1322-1324 ("Failed to derive key from password.") and
crypto/lib.rs:209-219 (the checks of the salt and the key size, then `ZVec::new(out_len)?`).
Intent: the comment legacy_blob.rs:1329 ("In 2019 we had some unencrypted super keys due to
b/141955555") and the caller legacy_importer.rs:719-735, which stores the returned key.
Intent: the code legacy_blob.rs:1330 ("Trying to convert key into ZVec").
Intent: the code legacy_blob.rs:1333-1336 ("Found wrong blob type in legacy super key blob
file."), with `new_from_stream` (457-460: an unencrypted Keymaster blob is read as `Decrypted`). -/
@[step]
theorem load_super_key_spec (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password) (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64)
    (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (fr : FileRead) (hfile : file (superKeyFileBytes (view self.path) user) = some fr)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hv : ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      (∃ iv' tag' data' salt' n', BlobValueOf bs (.PwEncrypted iv' tag' data' salt' n')) →
      BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (hvc : ∀ bs, fr = .bytes bs → (BlobCorrupted bs ∨ BlobHeaderOk bs ∧
      ((∃ v, BlobValueOf bs v ∧ blobValueIndex v ≠ 4) ∨
        (BlobKmPlain bs ∧ ∃ z, zconv (blobPayload bs) = .Ok z))) → ValueCorruptedSpec)
    (hks : ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      ((∃ v, BlobValueOf bs v ∧ blobValueIndex v ≠ 4) ∨
        (BlobKmPlain bs ∧ ∃ z, zconv (blobPayload bs) = .Ok z)) →
      KsErrCtxSpec root (Option keystore2_crypto.zvec.ZVec))
    (henc : ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      BlobValueOf bs (.PwEncrypted iv tag data salt n) → Nat.testBit (blobByte bs 2) 0 = true →
      CryptoCtxLaw root keystore2_crypto.zvec.ZVec ∧ DeriveKeyPbkdf2Spec kdf ∧
        ∃ e, keystore2_crypto.Password.derive_key_pbkdf2 pw (vecDeref salt) n = ok (.Err e))
    (hplain : ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      BlobValueOf bs (.PwEncrypted iv tag data salt n) → Nat.testBit (blobByte bs 2) 0 = false →
      ZVecErrCtxSpec root keystore2_crypto.zvec.ZVec ∧
        ∃ r, tryFromVec data = ok r ∧ ∀ z, r = .Ok z → ZVecTryFromVecSpec) :
    load_super_key self user pw
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) =>
      (fr = .absent → result = .Ok none) ∧
      ((fr = .failed ∨ ∃ bs, fr = .bytes bs ∧
          (BlobBadLen bs ∨ BlobKmPlain bs ∧ ∃ x, zconv (blobPayload bs) = .Err x)) →
        ∃ e', result = .Err e' ∧ root e' = ErrRoot.other) ∧
      (∀ bs, fr = .bytes bs → BlobCorrupted bs →
        ∃ e', result = .Err e' ∧ root e' = ErrRoot.ks (error.Error.Rc 8#i32)) ∧
      (∀ bs, fr = .bytes bs → BlobHeaderOk bs →
        ((∃ v, BlobValueOf bs v ∧ blobValueIndex v ≠ 4) ∨
          (BlobKmPlain bs ∧ ∃ z, zconv (blobPayload bs) = .Ok z)) →
        ∃ e', result = .Err e' ∧ root e' = ErrRoot.ks (error.Error.Rc 8#i32)) ∧
      (∀ bs, fr = .bytes bs → BlobHeaderOk bs →
        BlobValueOf bs (.PwEncrypted iv tag data salt n) →
        (Nat.testBit (blobByte bs 2) 0 = true → ∀ e,
          keystore2_crypto.Password.derive_key_pbkdf2 pw (vecDeref salt) n = ok (.Err e) →
          ∃ e', result = .Err e' ∧ root e' = ErrRoot.crypto e ∧ ∃ ze, e = .ZVec ze) ∧
        (Nat.testBit (blobByte bs 2) 0 = false →
          (∀ z, tryFromVec data = ok (.Ok z) →
            result = .Ok (some z) ∧ ∃ s, zvecSlice z = ok s ∧ s.val = blobPayload bs) ∧
          (∀ e, tryFromVec data = ok (.Err e) →
            ∃ e', result = .Err e' ∧ root e' = ErrRoot.other))) ⦄ := by
  sorry

end keystore2.legacy_blob.LegacyBlobLoader

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open legacy_blob.LegacyBlobLoader
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
open Aeneas.Std.alloc.vec.Vec renaming deref → vecDeref
open keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error renaming try_from → tryFromVec

/-! In each theorem `load_super_key` reads the file `<root>/user_<user>/.masterkey`
(`superKeyFileBytes`) with `read_generic_blob`, whose contract relates its outcome to the partial
observation `file` of those bytes: each theorem requires the exact outcome at that path (`some`).
The `context` assumption for an `anyhow::Error` (`AnyWalkedCtxSpec`) keeps the root cause of an
error of `read_generic_blob`, whose cause chain the contract says can be walked (`walks`). The
path is built by the external functions of `PathSpecs`, and twice its bytes are at most
`isize::MAX` bytes (idealisation I5). Where the file is read, `bs` are its bytes and its header is
good; a super key file holds a `PwEncrypted` value: the IV, the tag and the encrypted key
of the file, its salt, and the key size of its type (16 bytes for type 2, 32 for type 7). Bit 0 of
the flags (`ENCRYPTED`) says whether the key is encrypted with a key derived from the password. The reader contracts and their callers require the 64-bit AArch64 extraction target
(`h64`, EXTRACTION.md:49-52). -/

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::load_super_key`**

boundary(keystore2_crypto::Password::derive_key_pbkdf2, keystore2_crypto::aes_gcm_decrypt): the
statement pins the password, the salt, the key size, the encrypted key, the IV, the tag and the
outcomes of the two calls (one call each, idealisation I3); the model computes neither PBKDF2 nor
AES-GCM, which stand as the functions `kdf` and `gcmOpen` of the assumptions about the two
external functions.
dropped effect: when the derived key `key` (a `ZVec`) drops with a nonempty buffer, it wipes the buffer and attempts to unlock the memory
at the end of the branch; the model runs no destructor (idealisation I1).
conditional: if the super key file holds a `PwEncrypted` value with the bit `ENCRYPTED` set,
`derive_key_pbkdf2` returns the key `key` for the salt and the key size of the file, and
`aes_gcm_decrypt` (called with the encrypted key, the IV, the tag and the bytes `ks` of `key`, in
that order) returns `plain`, then `load_super_key` returns `Ok (Some plain)`; the derived key has
the key size of the header (16 or 32 bytes) and is PBKDF2 (`kdf`) of the bytes `pwb` of the
password, the salt and the key size; and the bytes of `plain` are the authenticated AES-GCM
decryption (`gcmOpen`) of the encrypted key under the derived key, with the first 12 bytes of the
IV and the tag, as long as the encrypted key. The bit `SUPER_ENCRYPTED` is not tested.
Hypotheses: the outcomes of the read, of the key derivation, of the view of `key` as a slice and of
the decryption; the bytes of the password; the assumptions about `derive_key_pbkdf2` and
`aes_gcm_decrypt` (`DeriveKeyPbkdf2Spec`, `AesGcmOpenSpec`, and the length of the plaintext,
`EcCrypto.AesGcmDecryptSpec`); the `context` assumptions for an `anyhow::Error` and for a crypto
error; and the message assumptions.
open: verification of this intended behaviour is incomplete
Intent: the code legacy_blob.rs:1318-1328, the doc comments crypto/lib.rs:98-104 (the plaintext of
`aes_gcm_decrypt`) and 203-208 (`derive_key_pbkdf2` derives the key from the password and the salt
with PBKDF2), and the caller legacy_importer.rs:719-735, which re-encrypts the returned key as the
user's super key; the test vectors `SUPERKEY` (version 3, type
7, flag `ENCRYPTED`, a salt of 16 bytes), `PASSWORD` and `SUPERKEY_PAYLOAD`
(legacy_blob/test_utils/legacy_blob_test_vectors.rs:269-306), which `test_legacy_blobs`
(legacy_blob/tests.rs:177-297) writes as `user_0/.masterkey`. -/
theorem load_super_key_decrypted (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64)
    (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hcc : CryptoCtxLaw root keystore2_crypto.zvec.ZVec)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8)
    (gcmOpen : List Std.U8 → List Std.U8 → List Std.U8 → List Std.U8 → Option (List Std.U8))
    (hdl : DeriveKeyPbkdf2Spec kdf) (hgcm : AesGcmOpenSpec gcmOpen)
    (hglen : EcCrypto.AesGcmDecryptSpec) (pwb : List Std.U8) (hpw : PasswordBytes pw pwb)
    (bs : List Std.U8) (hfile : file (superKeyFileBytes (view self.path) user) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hv : BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (hfl : Nat.testBit (blobByte bs 2) 0 = true) (key plain : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8)
    (hder : keystore2_crypto.Password.derive_key_pbkdf2 pw (vecDeref salt) n = ok (.Ok key))
    (hk : zvecSlice key = ok ks)
    (hdec : keystore2_crypto.aes_gcm_decrypt (vecDeref data) (vecDeref iv) (vecDeref tag) ks =
      ok (.Ok plain)) :
    load_super_key self user pw
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) =>
      result = .Ok (some plain) ∧ ks.val.length = n.val ∧
      ks.val = kdf pwb salt.val n.val ∧
      ∃ s, zvecSlice plain = ok s ∧
        gcmOpen ks.val (iv.val.take 12) data.val tag.val = some s.val ∧
        s.val.length = data.val.length ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::load_super_key`**

boundary(keystore2_crypto::Password::derive_key_pbkdf2, keystore2_crypto::aes_gcm_decrypt): the
statement pins the password, the salt, the key size, the encrypted key, the IV, the tag and the
outcomes of the two calls (one call each, idealisation I3); the model computes neither PBKDF2 nor
AES-GCM, which stand as the functions `kdf` and `gcmOpen`.
dropped effect: when the derived key `key` (a `ZVec`) drops with a nonempty buffer, it wipes the buffer and attempts to unlock the memory
while the error is returned; the model runs no destructor (idealisation I1).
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
theorem load_super_key_decrypt_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64)
    (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hcc : CryptoCtxLaw root keystore2_crypto.zvec.ZVec)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8)
    (gcmOpen : List Std.U8 → List Std.U8 → List Std.U8 → List Std.U8 → Option (List Std.U8))
    (hdl : DeriveKeyPbkdf2Spec kdf) (hgcm : AesGcmOpenSpec gcmOpen) (pwb : List Std.U8)
    (hpw : PasswordBytes pw pwb)
    (bs : List Std.U8) (hfile : file (superKeyFileBytes (view self.path) user) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hv : BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (hfl : Nat.testBit (blobByte bs 2) 0 = true) (key : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8) (e : keystore2_crypto.error.Error)
    (hder : keystore2_crypto.Password.derive_key_pbkdf2 pw (vecDeref salt) n = ok (.Ok key))
    (hk : zvecSlice key = ok ks)
    (hdec : keystore2_crypto.aes_gcm_decrypt (vecDeref data) (vecDeref iv) (vecDeref tag) ks =
      ok (.Err e)) :
    load_super_key self user pw
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = ErrRoot.crypto e ∧
        ks.val = kdf pwb salt.val n.val ∧
        ((e = .DecryptionFailed ∧ gcmOpen ks.val (iv.val.take 12) data.val tag.val = none) ∨
          ∃ ze, e = .ZVec ze) ⦄ := by
  sorry

end Keystore2Verify.LegacyBlob
