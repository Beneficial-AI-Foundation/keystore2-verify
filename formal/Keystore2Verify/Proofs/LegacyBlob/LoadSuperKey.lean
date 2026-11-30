import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open legacy_blob.LegacyBlobLoader
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
open Aeneas.Std.alloc.vec.Vec renaming deref → vecDeref
open keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error renaming try_from → tryFromVec

/-! In each theorem `load_super_key` reads the file `<root>/user_<user>/.masterkey`
(`superKeyFileBytes`) with `read_generic_blob`, whose contract relates its outcome to `file` of
those bytes. The path is built by the external functions of `PathSpecs`, and twice its bytes are
at most `isize::MAX` bytes (idealisation I5). Where the file is read, `bs` are its bytes and its
header is good; a super key file holds a `PwEncrypted` value: the IV, the tag and the encrypted key
of the file, its salt, and the key size of its type (16 bytes for type 2, 32 for type 7). Bit 0 of
the flags (`ENCRYPTED`) says whether the key is encrypted with a key derived from the password. -/

/-- conditional: if the super key file is absent, `load_super_key` returns `Ok None`. Hypotheses:
the outcome of `file`; the `context` assumption for an `anyhow::Error`; and the message
assumptions.
Intent: the result type of `load_super_key` (legacy_blob.rs:1313-1314: `Option<ZVec>`) and the
caller legacy_importer.rs:719-742 (`None` gives `KEY_NOT_FOUND`: no legacy super key to import). -/
theorem load_super_key_absent (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hfile : file (superKeyFileBytes (view self.path) user) = .absent) :
    load_super_key self user pw = ok (.Ok none) := by
  sorry

/-- conditional: if the super key file cannot be opened or read, or is shorter than its header or
its value, `load_super_key` returns an error of class `other` (an `io::Error` or `Error::BadLen`).
Hypotheses: those of `load_super_key_absent`, with that outcome of `file`.
Intent: the code legacy_blob.rs:1316 (the error of the read is returned with the context "While
loading super key.") and the test `read_golden_key_blob_too_short_test`
(legacy_blob/tests.rs:138-145). -/
theorem load_super_key_read_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hbad : file (superKeyFileBytes (view self.path) user) = .failed ∨
      ∃ bs, file (superKeyFileBytes (view self.path) user) = .bytes bs ∧ BlobBadLen bs) :
    ∃ e', load_super_key self user pw = ok (.Err e') ∧ root e' = ErrRoot.other := by
  sorry

/-- conditional: if the super key file has another version than 3, or is a super key without a
salt, or has an unknown type, `load_super_key` returns an error whose root cause is
`Rc VALUE_CORRUPTED`, the number 8 (class `ks`). Hypotheses: those of `load_super_key_absent`, with
the bytes `bs` of the file, and the value 8 of the constant `VALUE_CORRUPTED` (`ValueCorruptedSpec`).
Intent: the code of `new_from_stream` (legacy_blob.rs:384-387, 462-470: "Super key without salt
for key derivation."). -/
theorem load_super_key_corrupted (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (bs : List Std.U8) (hfile : file (superKeyFileBytes (view self.path) user) = .bytes bs)
    (hbad : BlobCorrupted bs) (hvc : ValueCorruptedSpec) :
    ∃ e', load_super_key self user pw = ok (.Err e') ∧
      root e' = ErrRoot.ks (error.Error.Rc 8#i32) := by
  sorry

/-- boundary(keystore2_crypto::aes_gcm_decrypt): the statement pins the encrypted key, the IV, the
tag and the derived key, and the outcome of the call; the model does not compute the decryption
(one call per statement, idealisation I3).
conditional: if the super key file holds a `PwEncrypted` value with the bit `ENCRYPTED` set,
`derive_key_pbkdf2` returns the key `key` for the salt and the key size of the file, and
`aes_gcm_decrypt` (called with the encrypted key, the IV, the tag and the bytes `ks` of `key`, in
that order) returns `plain`, then `load_super_key` returns `Ok (Some plain)`, and the derived key
has the key size of the header (16 or 32 bytes). The bit `SUPER_ENCRYPTED` is not tested.
Hypotheses: the outcomes of the read, of the key derivation, of the view of `key` as a slice and of
the decryption; the assumption about the length of a derived key; the `context` assumptions for an
`anyhow::Error` and for a crypto error; and the message assumptions.
Intent: the code legacy_blob.rs:1318-1328 and the caller legacy_importer.rs:719-735, which
re-encrypts the returned key as the user's super key; the test vectors `SUPERKEY` (version 3, type
7, flag `ENCRYPTED`, a salt of 16 bytes), `PASSWORD` and `SUPERKEY_PAYLOAD`
(legacy_blob/test_utils/legacy_blob_test_vectors.rs:269-306), which `test_legacy_blobs`
(legacy_blob/tests.rs:177-297) writes as `user_0/.masterkey`. -/
theorem load_super_key_decrypted (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hcc : CryptoCtxLaw root keystore2_crypto.zvec.ZVec) (hdl : DeriveKeyPbkdf2Spec)
    (bs : List Std.U8) (hfile : file (superKeyFileBytes (view self.path) user) = .bytes bs)
    (hhdr : BlobHeaderOk bs)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hv : BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (hfl : Nat.testBit (blobByte bs 2) 0 = true) (key plain : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8)
    (hder : keystore2_crypto.Password.derive_key_pbkdf2 pw (vecDeref salt) n = ok (.Ok key))
    (hk : zvecSlice key = ok ks)
    (hdec : keystore2_crypto.aes_gcm_decrypt (vecDeref data) (vecDeref iv) (vecDeref tag) ks =
      ok (.Ok plain)) :
    load_super_key self user pw = ok (.Ok (some plain)) ∧ ks.val.length = n.val := by
  sorry

/-- boundary(keystore2_crypto::Password::derive_key_pbkdf2): the statement pins the password, the
salt and the key size, and the outcome of the call; the model does not compute the key derivation
(one call per statement, idealisation I3).
conditional: if the super key file holds a `PwEncrypted` value with the bit `ENCRYPTED` set and
the key derivation returns an error `e`, `load_super_key` returns an error whose root cause is `e`
(class `crypto`). In the Rust source this path returns before `aes_gcm_decrypt` is called.
Hypotheses: the outcomes of the read and of the key derivation; the `context` assumptions for an
`anyhow::Error` and for a crypto error; and the message assumptions.
Intent: the code legacy_blob.rs:1322-1324 ("Failed to derive key from password."). -/
theorem load_super_key_derive_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hcc : CryptoCtxLaw root keystore2_crypto.zvec.ZVec)
    (bs : List Std.U8) (hfile : file (superKeyFileBytes (view self.path) user) = .bytes bs)
    (hhdr : BlobHeaderOk bs)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hv : BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (hfl : Nat.testBit (blobByte bs 2) 0 = true) (e : keystore2_crypto.error.Error)
    (hder : keystore2_crypto.Password.derive_key_pbkdf2 pw (vecDeref salt) n = ok (.Err e)) :
    ∃ e', load_super_key self user pw = ok (.Err e') ∧ root e' = ErrRoot.crypto e := by
  sorry

/-- boundary(keystore2_crypto::aes_gcm_decrypt): the statement pins the encrypted key, the IV, the
tag and the derived key, and the outcome of the call (one call per statement, idealisation I3).
conditional: if the super key file holds a `PwEncrypted` value with the bit `ENCRYPTED` set, the
key derivation returns `key`, and `aes_gcm_decrypt` returns an error `e` (for example a wrong
password, which fails the authentication of the tag), `load_super_key` returns an error whose root
cause is `e` (class `crypto`). Hypotheses: those of `load_super_key_decrypted`, with the outcome
`Err e` of the decryption.
Intent: the code legacy_blob.rs:1325-1326 ("while trying to decrypt legacy super key blob."). -/
theorem load_super_key_decrypt_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hcc : CryptoCtxLaw root keystore2_crypto.zvec.ZVec)
    (bs : List Std.U8) (hfile : file (superKeyFileBytes (view self.path) user) = .bytes bs)
    (hhdr : BlobHeaderOk bs)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hv : BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (hfl : Nat.testBit (blobByte bs 2) 0 = true) (key : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8) (e : keystore2_crypto.error.Error)
    (hder : keystore2_crypto.Password.derive_key_pbkdf2 pw (vecDeref salt) n = ok (.Ok key))
    (hk : zvecSlice key = ok ks)
    (hdec : keystore2_crypto.aes_gcm_decrypt (vecDeref data) (vecDeref iv) (vecDeref tag) ks =
      ok (.Err e)) :
    ∃ e', load_super_key self user pw = ok (.Err e') ∧ root e' = ErrRoot.crypto e := by
  sorry

/-- conditional: if the super key file holds a `PwEncrypted` value with the bit `ENCRYPTED` clear
(an unencrypted super key, from b/141955555) and `ZVec::try_from` returns `z` for the encrypted-key
field, `load_super_key` returns `Ok (Some z)`, and the slice view of `z` holds exactly the value of
the file. In the Rust source this path does not derive a key. Hypotheses: the outcomes of the read
and of `try_from`; the assumption about `try_from`; the `context` assumptions for an
`anyhow::Error` and for a `ZVec` error; and the message assumptions.
Intent: the comment legacy_blob.rs:1329 ("In 2019 we had some unencrypted super keys due to
b/141955555") and the caller legacy_importer.rs:719-735, which stores the returned key. -/
theorem load_super_key_unencrypted (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hz : ZVecErrCtxLaw root keystore2_crypto.zvec.ZVec) (hzt : ZVecTryFromVecSpec)
    (bs : List Std.U8) (hfile : file (superKeyFileBytes (view self.path) user) = .bytes bs)
    (hhdr : BlobHeaderOk bs)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hv : BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (hfl : Nat.testBit (blobByte bs 2) 0 = false) (z : keystore2_crypto.zvec.ZVec)
    (ht : tryFromVec data = ok (.Ok z)) :
    load_super_key self user pw = ok (.Ok (some z)) ∧
      ∃ s, zvecSlice z = ok s ∧ s.val = blobPayload bs := by
  sorry

/-- conditional: if the super key file holds a `PwEncrypted` value with the bit `ENCRYPTED` clear
and `ZVec::try_from` returns an error `e`, `load_super_key` returns an error whose root cause is a
`ZVec` error (class `other`). Hypotheses: those of `load_super_key_unencrypted`, with the outcome
`Err e` of `try_from`.
Intent: the code legacy_blob.rs:1330 ("Trying to convert key into ZVec"). -/
theorem load_super_key_try_from_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hz : ZVecErrCtxLaw root keystore2_crypto.zvec.ZVec)
    (bs : List Std.U8) (hfile : file (superKeyFileBytes (view self.path) user) = .bytes bs)
    (hhdr : BlobHeaderOk bs)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hv : BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (hfl : Nat.testBit (blobByte bs 2) 0 = false) (e : keystore2_crypto.zvec.Error)
    (ht : tryFromVec data = ok (.Err e)) :
    ∃ e', load_super_key self user pw = ok (.Err e') ∧ root e' = ErrRoot.other := by
  sorry

/-- conditional: if the super key file holds a blob value other than `PwEncrypted` (a file of
another type), `load_super_key` returns an error whose root cause is `Rc VALUE_CORRUPTED`, the
number 8 (class `ks`). Hypotheses: the outcome of the read, with the value `v` of the file; the value
8 of the constant `VALUE_CORRUPTED` (`ValueCorruptedSpec`); the `context` assumptions for an `anyhow::Error` and for a
`keystore2::error::Error`; and the message assumptions.
Intent: the code legacy_blob.rs:1333-1336 ("Found wrong blob type in legacy super key blob
file."). -/
theorem load_super_key_wrong_type (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hks : KsErrCtxLaw root (Option keystore2_crypto.zvec.ZVec))
    (bs : List Std.U8) (hfile : file (superKeyFileBytes (view self.path) user) = .bytes bs)
    (hhdr : BlobHeaderOk bs)
    (v : legacy_blob.BlobValue) (hv : BlobValueOf bs v) (hnpw : blobValueIndex v ≠ 4)
    (hvc : ValueCorruptedSpec) :
    ∃ e', load_super_key self user pw = ok (.Err e') ∧
      root e' = ErrRoot.ks (error.Error.Rc 8#i32) := by
  sorry

end Keystore2Verify.LegacyBlob
