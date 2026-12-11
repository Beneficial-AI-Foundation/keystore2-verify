import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Specs.Defs.EcCrypto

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

/-- conditional: if the super key file is absent, `load_super_key` returns `Ok None`. Hypotheses:
the outcome of `file`; the `context` assumption for an `anyhow::Error`; and the message
assumptions.
Intent: the result type of `load_super_key` (legacy_blob.rs:1313-1314: `Option<ZVec>`) and the
caller legacy_importer.rs:719-742 (`None` gives `KEY_NOT_FOUND`: no legacy super key to import). -/
theorem load_super_key_absent (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hfile : file (superKeyFileBytes (view self.path) user) = some .absent) :
    load_super_key self user pw = ok (.Ok none) := by
  sorry

/-- conditional: if the super key file cannot be opened or read, or is shorter than its header or
its value, or is an unencrypted Keymaster blob (`BlobKmPlain`) whose value cannot be converted into
a `ZVec` (`zconv` gives an error: its `mlock` fails), `load_super_key` returns an error of class
`other` (an `io::Error`, `Error::BadLen` or a `ZVec` error). Hypotheses: those of
`load_super_key_absent`, with that outcome of `file` (and of `zconv`).
Intent: the code legacy_blob.rs:1316 (the error of the read is returned with the context "While
loading super key."), the code of `new_from_stream` (457-460: the error of the conversion is
returned with a context) and the test `read_golden_key_blob_too_short_test`
(legacy_blob/tests.rs:138-145). -/
theorem load_super_key_read_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hbad : file (superKeyFileBytes (view self.path) user) = some .failed ∨
      ∃ bs, file (superKeyFileBytes (view self.path) user) = some (.bytes bs) ∧
        (BlobBadLen bs ∨ BlobKmPlain bs ∧ ∃ x, zconv (blobPayload bs) = .Err x)) :
    ∃ e', load_super_key self user pw = ok (.Err e') ∧ root e' = ErrRoot.other := by
  sorry

/-- conditional: if the super key file has another version than 3, or is a super key without a
salt, or has an unknown type, `load_super_key` returns an error whose root cause is
`Rc VALUE_CORRUPTED`, the number 8 (class `ks`). Hypotheses: those of `load_super_key_absent`, with
the bytes `bs` of the file, and the value 8 of the constant `VALUE_CORRUPTED` (`ValueCorruptedSpec`).
Intent: the code of `new_from_stream` (legacy_blob.rs:384-387, 462-470: "Super key without salt
for key derivation."). -/
theorem load_super_key_corrupted (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (bs : List Std.U8) (hfile : file (superKeyFileBytes (view self.path) user) = some (.bytes bs))
    (hbad : BlobCorrupted bs) (hvc : ValueCorruptedSpec) :
    ∃ e', load_super_key self user pw = ok (.Err e') ∧
      root e' = ErrRoot.ks (error.Error.Rc 8#i32) := by
  sorry

/-- boundary(keystore2_crypto::Password::derive_key_pbkdf2, keystore2_crypto::aes_gcm_decrypt): the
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
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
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
    load_super_key self user pw = ok (.Ok (some plain)) ∧ ks.val.length = n.val ∧
      ks.val = kdf pwb salt.val n.val ∧
      ∃ s, zvecSlice plain = ok s ∧
        gcmOpen ks.val (iv.val.take 12) data.val tag.val = some s.val ∧
        s.val.length = data.val.length := by
  sorry

/-- boundary(keystore2_crypto::Password::derive_key_pbkdf2): the statement pins the password, the
salt and the key size, and the outcome of the call; the model does not compute the key derivation
(one call per statement, idealisation I3).
conditional: if the super key file holds a `PwEncrypted` value with the bit `ENCRYPTED` set and
the key derivation returns an error `e`, `load_super_key` returns an error whose root cause is `e`
(class `crypto`), and `e` is a `ZVec` error: the salt of the file has 16 bytes and the key size is
16 or 32, so only the `mlock` of the new key can fail. In the Rust source this path returns before
`aes_gcm_decrypt` is called. Hypotheses: the outcomes of the read and of the key derivation; the
assumption about `derive_key_pbkdf2`; the `context` assumptions for an `anyhow::Error` and for a
crypto error; and the message assumptions.
Intent: the code legacy_blob.rs:1322-1324 ("Failed to derive key from password.") and
crypto/lib.rs:209-219 (the checks of the salt and the key size, then `ZVec::new(out_len)?`). -/
theorem load_super_key_derive_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hcc : CryptoCtxLaw root keystore2_crypto.zvec.ZVec)
    (bs : List Std.U8) (hfile : file (superKeyFileBytes (view self.path) user) = some (.bytes bs))
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8) (hdl : DeriveKeyPbkdf2Spec kdf)
    (hhdr : BlobHeaderOk bs)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hv : BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (hfl : Nat.testBit (blobByte bs 2) 0 = true) (e : keystore2_crypto.error.Error)
    (hder : keystore2_crypto.Password.derive_key_pbkdf2 pw (vecDeref salt) n = ok (.Err e)) :
    ∃ e', load_super_key self user pw = ok (.Err e') ∧ root e' = ErrRoot.crypto e ∧
      ∃ ze, e = .ZVec ze := by
  sorry

/-- boundary(keystore2_crypto::Password::derive_key_pbkdf2, keystore2_crypto::aes_gcm_decrypt): the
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
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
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
    ∃ e', load_super_key self user pw = ok (.Err e') ∧ root e' = ErrRoot.crypto e ∧
      ks.val = kdf pwb salt.val n.val ∧
      ((e = .DecryptionFailed ∧ gcmOpen ks.val (iv.val.take 12) data.val tag.val = none) ∨
        ∃ ze, e = .ZVec ze) := by
  sorry

/-- boundary(ZVec::try_from): the statement pins the outcome of the conversion of the value into a
`ZVec` (one call), which locks its memory with `mlock` (ambient state; ledger row BD-094).
conditional: if the super key file holds a `PwEncrypted` value with the bit `ENCRYPTED` clear
(an unencrypted super key, from b/141955555) and `ZVec::try_from` returns `z` for the encrypted-key
field, `load_super_key` returns `Ok (Some z)`, and the slice view of `z` holds exactly the value of
the file. In the Rust source this path does not derive a key. Hypotheses: the outcomes of the read
and of `try_from`; the assumption about `try_from`; the `context` assumptions for an
`anyhow::Error` and for a `ZVec` error; and the message assumptions.
Intent: the comment legacy_blob.rs:1329 ("In 2019 we had some unencrypted super keys due to
b/141955555") and the caller legacy_importer.rs:719-735, which stores the returned key. -/
theorem load_super_key_unencrypted (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hz : ZVecErrCtxSpec root keystore2_crypto.zvec.ZVec) (hzt : ZVecTryFromVecSpec)
    (bs : List Std.U8) (hfile : file (superKeyFileBytes (view self.path) user) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hv : BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (hfl : Nat.testBit (blobByte bs 2) 0 = false) (z : keystore2_crypto.zvec.ZVec)
    (ht : tryFromVec data = ok (.Ok z)) :
    load_super_key self user pw = ok (.Ok (some z)) ∧
      ∃ s, zvecSlice z = ok s ∧ s.val = blobPayload bs := by
  sorry

/-- boundary(ZVec::try_from): the statement pins the outcome of the conversion of the value into a
`ZVec` (one call), which locks its memory with `mlock` (ambient state; ledger row BD-094).
conditional: if the super key file holds a `PwEncrypted` value with the bit `ENCRYPTED` clear
and `ZVec::try_from` returns an error `e`, `load_super_key` returns an error whose root cause is a
`ZVec` error (class `other`). Hypotheses: those of `load_super_key_unencrypted`, with the outcome
`Err e` of `try_from`.
Intent: the code legacy_blob.rs:1330 ("Trying to convert key into ZVec"). -/
theorem load_super_key_try_from_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hz : ZVecErrCtxSpec root keystore2_crypto.zvec.ZVec)
    (bs : List Std.U8) (hfile : file (superKeyFileBytes (view self.path) user) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hv : BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (hfl : Nat.testBit (blobByte bs 2) 0 = false) (e : keystore2_crypto.zvec.Error)
    (ht : tryFromVec data = ok (.Err e)) :
    ∃ e', load_super_key self user pw = ok (.Err e') ∧ root e' = ErrRoot.other := by
  sorry

/-- dropped effect: for an unencrypted Keymaster blob, the `ZVec` `z` of its `Decrypted` value is
dropped when the function returns the error, which wipes its nonempty buffer and attempts to unlock it (`munlock`,
crypto/zvec.rs:74-89); the model runs no destructor (idealisation I1).
conditional: if the super key file holds a blob value other than `PwEncrypted` (a file of another
type), or is an unencrypted Keymaster blob (`BlobKmPlain`) whose value the conversion into a `ZVec`
turns into `z`, `load_super_key` returns an error whose root cause is `Rc VALUE_CORRUPTED`, the
number 8 (class `ks`). Hypotheses: the outcome of the read, with the value of the file (or the
outcome of `zconv`); the value 8 of the constant `VALUE_CORRUPTED` (`ValueCorruptedSpec`); the
`context` assumptions for an `anyhow::Error` and for a `keystore2::error::Error`; and the message
assumptions.
Intent: the code legacy_blob.rs:1333-1336 ("Found wrong blob type in legacy super key blob
file."), with `new_from_stream` (457-460: an unencrypted Keymaster blob is read as `Decrypted`). -/
theorem load_super_key_wrong_type (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hks : KsErrCtxSpec root (Option keystore2_crypto.zvec.ZVec))
    (bs : List Std.U8) (hfile : file (superKeyFileBytes (view self.path) user) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs)
    (hwt : (∃ v, BlobValueOf bs v ∧ blobValueIndex v ≠ 4) ∨
      (BlobKmPlain bs ∧ ∃ z, zconv (blobPayload bs) = .Ok z))
    (hvc : ValueCorruptedSpec) :
    ∃ e', load_super_key self user pw = ok (.Err e') ∧
      root e' = ErrRoot.ks (error.Error.Rc 8#i32) := by
  sorry

end Keystore2Verify.LegacyBlob
