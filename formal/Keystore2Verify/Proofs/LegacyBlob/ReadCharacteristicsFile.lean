import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open legacy_blob.LegacyBlobLoader
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
open android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel

/-- The optional super key that `read_characteristics_file` passes to `decrypt_if_required`. Both
borrow it (`&Option<Arc<dyn AesGcm>>`, legacy_blob.rs:633, 696), so neither drops the `Arc`. -/
abbrev SuperKey : Type := Option (alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn)))

/-! In each theorem `owning_user` returns `user` for `uid`, the prefix and the alias hold the texts
`tp` and `ta`, and `read_characteristics_file` reads the file
`<root>/user_<user>/.<uid>_chr_<encoded prefix_alias>` (`chrFileBytes`) with `read_generic_blob`,
whose contract relates its outcome to the partial observation `file` of those bytes: each theorem
requires the exact outcome at that path (`some`), and nothing is said about other paths. The path
is built by the external functions of `PathSpecs` with the contract for `encode_alias`, and twice
its bytes are at most `isize::MAX` bytes (idealisation I5). The blob read is then passed to
`decrypt_if_required` and its value to `read_key_parameters`, each with its contract; `walks`
observes whether the cause chain of an error can be walked: the contracts give it for the errors
they return, and the `context` assumptions for an `anyhow::Error` (`AnyWalkedCtxSpec`,
`AnyDetailCtxSpec`) keep the root cause of such an error; a super key is keystore2's `SuperKey`
(`SuperKeyArc`). A list of `n` parameters is collected into a vector, which grows by doubling from
4 elements of `sz` bytes each; above `isize::MAX` bytes Rust panics with a capacity overflow, which
the model does not represent (idealisation I5). The reader contracts and their callers require the 64-bit AArch64 extraction target
(`h64`, EXTRACTION.md:49-52). -/

/-- conditional: if the characteristics file is absent, `read_characteristics_file` returns
`Ok (Cache v)` with `v` empty. The result is a `Cache` whatever the prefix. Hypotheses: the outcome
of `file`; the `context` assumption for an `anyhow::Error`; and the message assumptions.
Intent: the code legacy_blob.rs:701-704 and the caller `characteristics_file_to_cache`
(legacy_importer.rs:488-492), which keeps a `Cache` as it is: a key without a characteristics file
has no legacy parameters to add. -/
theorem read_characteristics_file_absent (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = some .absent) :
    ∃ v, read_characteristics_file self uid pre al hw sk = ok (.Ok (.Cache v)) ∧
      v.val = [] := by
  sorry

/-- conditional: if the characteristics file cannot be opened or read, or is shorter than its
header or its value, or is an unencrypted Keymaster blob (`BlobKmPlain`) whose value cannot be
converted into a `ZVec` (`zconv` gives an error: its `mlock` fails), `read_characteristics_file`
returns an error of class `other` (an `io::Error`, `Error::BadLen` or a `ZVec` error). Hypotheses:
those of `read_characteristics_file_absent`, with that outcome of `file` (and of `zconv`).
Intent: the code legacy_blob.rs:698-699 (the error of the read is returned with a context), the
code of `new_from_stream` (457-460: the error of the conversion is returned with a context) and
the test `read_golden_key_blob_too_short_test` (legacy_blob/tests.rs:138-145: a short blob is
`Error::BadLen`). -/
theorem read_characteristics_file_read_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (hbad : file (chrFileBytes (view self.path) user uid pre.val al.val) = some .failed ∨
      ∃ bs, file (chrFileBytes (view self.path) user uid pre.val al.val) = some (.bytes bs) ∧
        (BlobBadLen bs ∨ BlobKmPlain bs ∧ ∃ x, zconv (blobPayload bs) = .Err x)) :
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧
      root e' = ErrRoot.other := by
  sorry

/-- conditional: if the characteristics file has another version than 3, or is a super key without
a salt, or has an unknown type, `read_characteristics_file` returns an error whose root cause is
`Rc VALUE_CORRUPTED`, the number 8 (class `ks`). Hypotheses: those of
`read_characteristics_file_absent`, with the bytes `bs` of the file, and the value 8 of the
constant `VALUE_CORRUPTED` (`ValueCorruptedSpec`).
Intent: the code of `new_from_stream` (legacy_blob.rs:384-387, 462-470) and of
`read_characteristics_file` (698-699: the error is returned with a context). -/
theorem read_characteristics_file_corrupted (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = some (.bytes bs))
    (hbad : BlobCorrupted bs) (hvc : ValueCorruptedSpec) :
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧
      root e' = ErrRoot.ks (error.Error.Rc 8#i32) := by
  sorry

/-- conditional: if the characteristics file is encrypted and there is no super key, or it is a
password-encrypted blob, `read_characteristics_file` returns an error whose root cause is
`legacy_blob::Error::LockedComponent`: of class `other`, and `LockedComponent` through the finer
observation `detail`. Hypotheses: those of `read_characteristics_file_absent`, with the bytes `bs`
of the file, whose header is good and whose value `v` is `EncryptedCharacteristics`, `Encrypted` or
`EncryptedGeneric` with `sk = none`, or `PwEncrypted`; the contract for `decrypt_if_required`; and
the `context` assumptions for an `anyhow::Error` (with `root` and with `detail`, for an error whose
cause chain can be walked: the contract gives this for the `LockedComponent` error).
Intent: the test `test_with_encrypted_characteristics` (legacy_blob/tests.rs:314-400: without the
super key, the root cause downcasts to `Error::LockedComponent`) and the caller
legacy_importer.rs:606-624, which checks for that error. -/
theorem read_characteristics_file_locked (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (hdctx : AnyDetailCtxSpec walks detail legacy_blob.Blob)
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs) (v : legacy_blob.BlobValue) (hv : BlobValueOf bs v)
    (hlock : (sk = none ∧ (blobValueIndex v = 2 ∨ blobValueIndex v = 5 ∨ blobValueIndex v = 6)) ∨
      blobValueIndex v = 4) :
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧
      root e' = ErrRoot.other ∧ detail e' = .legacy legacy_blob.Error.LockedComponent := by
  sorry

/-- boundary(SuperKey::decrypt): the statement pins the outcome of `SuperKey::decrypt` on the
encrypted value (one call): the AES-GCM decryption under the super key is not modelled (ledger row
BD-111).
conditional: if the characteristics file is encrypted (`EncryptedCharacteristics`, `Encrypted`
or `EncryptedGeneric`), the super key is keystore2's `SuperKey` behind `k`, and its decryption of
the ciphertext with the IV and the tag of the file returns an error `x` whose cause chain can be
walked, `read_characteristics_file` returns an error with the root cause of `x`. Hypotheses: those
of `read_characteristics_file_absent`, with the bytes `bs` of the file, whose header is good and
whose value is one of the three encrypted values with the IV `iv`, the tag `tag` and the ciphertext
`d`; the contract for `decrypt_if_required`; the outcome of the decryption; and the `context`
assumptions for an `anyhow::Error`.
Intent: the code legacy_blob.rs:639-682 (for each of the three values the error of the decryption
is returned with a context) and 706-707, and the doc comment 625-632. -/
theorem read_characteristics_file_decrypt_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs) (iv tag d : alloc.vec.Vec Std.U8)
    (hv : BlobValueOf bs (.EncryptedCharacteristics iv tag d) ∨
      BlobValueOf bs (.Encrypted iv tag d) ∨ BlobValueOf bs (.EncryptedGeneric iv tag d))
    (k : alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn))) (hsk : sk = some k)
    (hk : SuperKeyArc k) (x : anyhow.Error)
    (hdec : superKeyDecrypt k (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref iv)
      (alloc.vec.Vec.deref tag) = ok (.Err x)) (hwx : walks x) :
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧
      root e' = root x := by
  sorry

/-- conditional: if the characteristics file is a `Generic` blob (type 1, not encrypted), which
holds no key characteristics, `read_characteristics_file` returns an error whose root cause is
`Rc VALUE_CORRUPTED`, the number 8 (class `ks`). Hypotheses: those of
`read_characteristics_file_absent`, with the bytes `bs` of the file, whose header is good and whose
value is `Generic d`; the contract for `decrypt_if_required` (a plaintext value is passed through);
the value 8 of the constant `VALUE_CORRUPTED` (`ValueCorruptedSpec`); and the `context` assumptions for an `anyhow::Error` and for a
`keystore2::error::Error`.
Intent: the code legacy_blob.rs:709-716 ("Characteristics file does not hold key
characteristics."). -/
theorem read_characteristics_file_wrong_type (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (hks : KsErrCtxSpec root legacy_blob.LegacyKeyCharacteristics)
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs) (d : alloc.vec.Vec Std.U8) (hv : BlobValueOf bs (.Generic d))
    (hvc : ValueCorruptedSpec) :
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧
      root e' = ErrRoot.ks (error.Error.Rc 8#i32) := by
  sorry

/-- dropped effect: the `ZVec` `z` of the `Decrypted` value is dropped when the function returns
the error, which wipes its nonempty buffer and attempts to unlock it (`munlock`, crypto/zvec.rs:74-89); the model runs
no destructor (idealisation I1).
conditional: if the characteristics file is an unencrypted Keymaster blob (`BlobKmPlain`: type 4,
neither encryption flag set), which holds no key characteristics, and the conversion of its value
into a `ZVec` gives `z` (`zconv`), `read_characteristics_file` returns an error whose root cause is
`Rc VALUE_CORRUPTED`, the number 8 (class `ks`): the value `Decrypted z` is passed through
`decrypt_if_required` and fails the test for key characteristics. Hypotheses: those of
`read_characteristics_file_wrong_type`, with an unencrypted Keymaster blob and the outcome of the
conversion.
Intent: the code legacy_blob.rs:457-460 (an unencrypted Keymaster blob is read as `Decrypted`),
633-638 (`Decrypted` is passed through) and 709-716 ("Characteristics file does not hold key
characteristics."); the test `test_legacy_blobs` (legacy_blob/tests.rs:255-262) reads such a blob
as `Decrypted` of its value. -/
theorem read_characteristics_file_km_plain (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (hks : KsErrCtxSpec root legacy_blob.LegacyKeyCharacteristics)
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = some (.bytes bs))
    (hkm : BlobKmPlain bs) (z : keystore2_crypto.zvec.ZVec) (hz : zconv (blobPayload bs) = .Ok z)
    (hvc : ValueCorruptedSpec) :
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧
      root e' = ErrRoot.ks (error.Error.Rc 8#i32) := by
  sorry

/-- boundary(SuperKey::decrypt): the statement pins the outcome of `SuperKey::decrypt` on the
encrypted value (one call): the AES-GCM decryption under the super key is not modelled (ledger row
BD-111).
dropped effect: the plaintext `ZVec` is dropped: for `EncryptedGeneric` after its bytes are
copied into a `Vec` (legacy_blob.rs:669-679), for `Encrypted` as the value `Decrypted` that the
function discards when it returns the error (709-716); the drop wipes the nonempty buffer and attempts to unlock it
(`munlock`, crypto/zvec.rs:74-89), and the model runs no destructor (idealisation I1).
conditional: if the characteristics file is an encrypted blob of type `Encrypted` or
`EncryptedGeneric`, which holds no key characteristics, the super key is keystore2's `SuperKey`
behind `k`, and its decryption of the ciphertext with the IV and the tag of the file returns the
plaintext `z` (with the slice view `s`), `read_characteristics_file` returns an error whose root
cause is `Rc VALUE_CORRUPTED`, the number 8 (class `ks`): the decrypted value is `Decrypted` or
`Generic`.
Hypotheses: those of `read_characteristics_file_wrong_type`, with the value `Encrypted iv tag d` or
`EncryptedGeneric iv tag d` and the outcome of the decryption.
Intent: the code legacy_blob.rs:654-682 (`Encrypted` decrypts to `Decrypted`, `EncryptedGeneric` to
`Generic`) and 709-716 ("Characteristics file does not hold key characteristics."). -/
theorem read_characteristics_file_decrypted_wrong_type (root : anyhow.Error → ErrRoot)
    (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (hks : KsErrCtxSpec root legacy_blob.LegacyKeyCharacteristics)
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs) (iv tag d : alloc.vec.Vec Std.U8)
    (hv : BlobValueOf bs (.Encrypted iv tag d) ∨ BlobValueOf bs (.EncryptedGeneric iv tag d))
    (k : alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn))) (hsk : sk = some k)
    (hk : SuperKeyArc k) (z : keystore2_crypto.zvec.ZVec)
    (hdec : superKeyDecrypt k (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref iv)
      (alloc.vec.Vec.deref tag) = ok (.Ok z))
    (s : Slice Std.U8) (hz : zvecSlice z = ok s)
    (hvc : ValueCorruptedSpec) :
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧
      root e' = ErrRoot.ks (error.Error.Rc 8#i32) := by
  sorry

/-- conditional: if the characteristics file holds a `Characteristics` value `d` (type 5, not
encrypted) whose key parameter list is complete (`frameParams` gives `f`) and whose elements give
the values `vals` (`decodeElems`), `read_characteristics_file` returns `Ok (File params)`, where
`params` has one key parameter for each value, in order, with the security level
`SecurityLevel::KEYSTORE`, the number 100. The bytes after the list are ignored. Hypotheses: those
of `read_characteristics_file_absent`, with the bytes `bs` of the file, whose header is good; the
contracts for `decrypt_if_required` (a plaintext value is passed through) and
`read_key_parameters`; the value 100 of the constant `KEYSTORE` (`KeystoreSecurityLevelSpec`); the
assumptions about the iterator adapters that build the result, with the views `viewSw`, `viewOpt`,
`viewHw`, `viewFlat` and `viewChain`; the `context` assumptions for an `anyhow::Error`; and the
bound on the vector.
Intent: the code legacy_blob.rs:730-740 (each value of the one list becomes a `KeyParameter` at
`SecurityLevel::KEYSTORE`, and a characteristics file gives `File`) and the doc comment 517-519 (a
characteristics file stores one list). No test reads an unencrypted characteristics file; the
encrypted file of `read_characteristics_file_encrypted` decrypts to this value. -/
theorem read_characteristics_file_file (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (hrkp : ReadKeyParametersContract root walks)
    (hctx'' : AnyWalkedCtxSpec walks root (alloc.vec.Vec key_parameter.KeyParameterValue))
    (viewSw : SwMap → List key_parameter.KeyParameter) (viewOpt : HwOpt → List HwMap)
    (viewHw : HwMap → List key_parameter.KeyParameter)
    (viewFlat : HwFlat → List key_parameter.KeyParameter)
    (viewChain : ParamChain → List key_parameter.KeyParameter)
    (hsw : MapSwSpec viewSw) (hopt : OptionIntoIterSpec viewOpt)
    (hflat : FlattenSpec viewOpt viewHw viewFlat) (hchain : ChainSpec viewFlat viewSw viewChain)
    (hnext : ChainNextSpec viewChain)
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs) (d : alloc.vec.Vec Std.U8) (hv : BlobValueOf bs (.Characteristics d))
    (f : ParamSections) (hfr : frameParams d.val = .ok f)
    (vals : List key_parameter.KeyParameterValue)
    (hdecode : decodeElems f.indirect f.count f.elements = .ok vals)
    (hks : KeystoreSecurityLevelSpec)
    (sz : Std.Usize) (hsz : core.mem.size_of key_parameter.KeyParameter = ok sz)
    (hpos : 0 < sz.val)
    (hcap : max 4 (2 * vals.length) * sz.val ≤ Std.Isize.max) :
    ∃ params, read_characteristics_file self uid pre al hw sk = ok (.Ok (.File params)) ∧
      params.val = vals.map fun v => mkKeyParameter v 100#i32 := by
  sorry

/-- boundary(SuperKey::decrypt): the statement pins the outcome of `SuperKey::decrypt` on the
encrypted value (one call): the AES-GCM decryption under the super key is not modelled (ledger row
BD-111).
dropped effect: the plaintext `ZVec` `z` is dropped after its bytes are copied into a `Vec`
(legacy_blob.rs:644-652), which wipes its nonempty buffer and attempts to unlock it (`munlock`, crypto/zvec.rs:74-89);
the model runs no destructor (idealisation I1).
conditional: if the characteristics file is encrypted, the super key is keystore2's `SuperKey`
behind `k`, its decryption of the ciphertext with the IV and the tag of the file returns the
plaintext `z` with the slice view `s`, and `s` holds a complete key parameter list whose elements
give `vals`, `read_characteristics_file` returns `Ok (File params)` as in
`read_characteristics_file_file`: the decrypted bytes are read as a `Characteristics` value.
Hypotheses: those of `read_characteristics_file_file`, with the value
`EncryptedCharacteristics iv tag d` and the outcome of the decryption.
Intent: the doc comment legacy_blob.rs:625-632 (`EncryptedCharacteristics` maps to
`Characteristics`) and the code 639-653, 730-740. The test `test_with_encrypted_characteristics`
(legacy_blob/tests.rs:314-400) asserts the parameters read from an encrypted file
(`structured_test_params()`), with a super key of the test type `TestKey`, which is not keystore2's
`SuperKey` and so is outside `SuperKeyArc`; the on-device test `keystore2_encrypted_characteristics`
(tests/legacy_blobs/keystore2_legacy_blob_tests.rs:128-340) runs the decryption with keystore2's
super key and compares the authorizations that keystore2 imports with `structured_test_params()`.
-/
theorem read_characteristics_file_encrypted (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (hrkp : ReadKeyParametersContract root walks)
    (hctx'' : AnyWalkedCtxSpec walks root (alloc.vec.Vec key_parameter.KeyParameterValue))
    (viewSw : SwMap → List key_parameter.KeyParameter) (viewOpt : HwOpt → List HwMap)
    (viewHw : HwMap → List key_parameter.KeyParameter)
    (viewFlat : HwFlat → List key_parameter.KeyParameter)
    (viewChain : ParamChain → List key_parameter.KeyParameter)
    (hsw : MapSwSpec viewSw) (hopt : OptionIntoIterSpec viewOpt)
    (hflat : FlattenSpec viewOpt viewHw viewFlat) (hchain : ChainSpec viewFlat viewSw viewChain)
    (hnext : ChainNextSpec viewChain)
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs) (iv tag d : alloc.vec.Vec Std.U8)
    (hv : BlobValueOf bs (.EncryptedCharacteristics iv tag d))
    (k : alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn))) (hsk : sk = some k)
    (hk : SuperKeyArc k) (z : keystore2_crypto.zvec.ZVec)
    (hdec : superKeyDecrypt k (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref iv)
      (alloc.vec.Vec.deref tag) = ok (.Ok z))
    (s : Slice Std.U8) (hz : zvecSlice z = ok s)
    (f : ParamSections) (hfr : frameParams s.val = .ok f)
    (vals : List key_parameter.KeyParameterValue)
    (hdecode : decodeElems f.indirect f.count f.elements = .ok vals)
    (hks : KeystoreSecurityLevelSpec)
    (sz : Std.Usize) (hsz : core.mem.size_of key_parameter.KeyParameter = ok sz)
    (hpos : 0 < sz.val)
    (hcap : max 4 (2 * vals.length) * sz.val ≤ Std.Isize.max) :
    ∃ params, read_characteristics_file self uid pre al hw sk = ok (.Ok (.File params)) ∧
      params.val = vals.map fun v => mkKeyParameter v 100#i32 := by
  sorry

/-- conditional: if the characteristics file holds a `CharacteristicsCache` value `d` (type 6) with
two complete key parameter lists, the elements of the first (`f1`) giving `hwl` and those of the
second, read from the bytes after the first (`f1.rest`), giving `swl` (`decodeElems`),
`read_characteristics_file` returns
`Ok (Cache params)`: the parameters of `hwl` with the security level `hw`, then those of `swl` with
the security level `SecurityLevel::KEYSTORE` (100). Hypotheses: those of
`read_characteristics_file_file`, with both lists, the assumption about the `map` adapter of the
hardware list, and the bound on the vector of both lists.
Intent: the code legacy_blob.rs:718-740 and its comment 719-720 ("the first is the hardware
enforced list"). The test `test_legacy_blobs` (legacy_blob/tests.rs:177-297) exercises this parse of
the cache files `USRPKEY_AUTHBOUND_CHR` and `USRPKEY_NON_AUTHBOUND_CHR` but does not assert the
lists (it binds them to `_params`); the on-device test `keystore2_encrypted_certificates`
(tests/legacy_blobs/keystore2_legacy_blob_tests.rs:371-552) compares the authorizations that
keystore2 imports from such a file with `structured_test_params_cache()`. -/
theorem read_characteristics_file_cache (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (hrkp : ReadKeyParametersContract root walks)
    (hctx'' : AnyWalkedCtxSpec walks root (alloc.vec.Vec key_parameter.KeyParameterValue))
    (viewHw : HwMap → List key_parameter.KeyParameter)
    (viewSw : SwMap → List key_parameter.KeyParameter) (viewOpt : HwOpt → List HwMap)
    (viewFlat : HwFlat → List key_parameter.KeyParameter)
    (viewChain : ParamChain → List key_parameter.KeyParameter)
    (hhw : MapHwSpec viewHw) (hsw : MapSwSpec viewSw) (hopt : OptionIntoIterSpec viewOpt)
    (hflat : FlattenSpec viewOpt viewHw viewFlat) (hchain : ChainSpec viewFlat viewSw viewChain)
    (hnext : ChainNextSpec viewChain)
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs) (d : alloc.vec.Vec Std.U8)
    (hv : BlobValueOf bs (.CharacteristicsCache d))
    (f1 f2 : ParamSections) (hfr1 : frameParams d.val = .ok f1)
    (hfr2 : frameParams f1.rest = .ok f2)
    (hwl swl : List key_parameter.KeyParameterValue)
    (hdec1 : decodeElems f1.indirect f1.count f1.elements = .ok hwl)
    (hdec2 : decodeElems f2.indirect f2.count f2.elements = .ok swl)
    (hks : KeystoreSecurityLevelSpec)
    (sz : Std.Usize) (hsz : core.mem.size_of key_parameter.KeyParameter = ok sz)
    (hpos : 0 < sz.val)
    (hcap : max 4 (2 * (hwl.length + swl.length)) * sz.val ≤ Std.Isize.max) :
    ∃ params, read_characteristics_file self uid pre al hw sk = ok (.Ok (.Cache params)) ∧
      params.val = (hwl.map fun v => mkKeyParameter v hw) ++
        (swl.map fun v => mkKeyParameter v 100#i32) := by
  sorry

/-- conditional: if the characteristics file holds a `CharacteristicsCache` value `d` and reading
its first key parameter list fails with the class `c` (`ParamsFail`: a field cut off, a section
too long, a range outside the indirect section or a bogus tag type), `read_characteristics_file`
returns an error of class `c`. In the Rust source this path returns before the second list is read.
Hypotheses: those of `read_characteristics_file_absent`, with the bytes `bs` of the file, whose
header is good; the contracts for `decrypt_if_required` and `read_key_parameters`; and the
`context` assumptions for an `anyhow::Error`.
Intent: the code legacy_blob.rs:720-723 (the error of the first list is returned with a context)
and the doc comment of `read_key_parameters` (legacy_blob.rs:517-546, the layout that a corrupted
list breaks). -/
theorem read_characteristics_file_hw_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (hrkp : ReadKeyParametersContract root walks)
    (hctx'' : AnyWalkedCtxSpec walks root (alloc.vec.Vec key_parameter.KeyParameterValue))
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs) (d : alloc.vec.Vec Std.U8)
    (hv : BlobValueOf bs (.CharacteristicsCache d)) (c : ErrRoot)
    (hfail : ParamsFail d.val c) :
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧ root e' = c := by
  sorry

/-- conditional: if the characteristics file holds a `Characteristics` value `d` and reading its key
parameter list fails with the class `c` (`ParamsFail`), `read_characteristics_file` returns an
error of class `c`. Hypotheses: as for `read_characteristics_file_hw_err`, for a `Characteristics`
value.
Intent: the code legacy_blob.rs:730-731 (the error of the list is returned with a context) and the
doc comment legacy_blob.rs:517-546. -/
theorem read_characteristics_file_sw_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (hrkp : ReadKeyParametersContract root walks)
    (hctx'' : AnyWalkedCtxSpec walks root (alloc.vec.Vec key_parameter.KeyParameterValue))
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs) (d : alloc.vec.Vec Std.U8) (hv : BlobValueOf bs (.Characteristics d))
    (c : ErrRoot) (hfail : ParamsFail d.val c) :
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧ root e' = c := by
  sorry

/-- boundary(SuperKey::decrypt): the statement pins the outcome of `SuperKey::decrypt` on the
encrypted value (one call): the AES-GCM decryption under the super key is not modelled (ledger row
BD-111).
dropped effect: the plaintext `ZVec` `z` is dropped after its bytes are copied into a `Vec`
(legacy_blob.rs:644-652), which wipes its nonempty buffer and attempts to unlock it (`munlock`, crypto/zvec.rs:74-89);
the model runs no destructor (idealisation I1).
conditional: if the characteristics file is encrypted (`EncryptedCharacteristics iv tag d`), the
super key is keystore2's `SuperKey` behind `k`, its decryption of the ciphertext with the IV and the
tag of the file returns the plaintext `z` with the slice view `s`, and reading the key parameter
list of `s` fails with the class `c` (`ParamsFail`), `read_characteristics_file` returns an error
of class `c`. Hypotheses: those of `read_characteristics_file_sw_err`, with the value
`EncryptedCharacteristics iv tag d` and the outcome of the decryption.
Intent: the code legacy_blob.rs:639-653 (`EncryptedCharacteristics` decrypts to `Characteristics`)
and 730-731 (the error of the list is returned with a context), and the doc comment
legacy_blob.rs:517-546. -/
theorem read_characteristics_file_encrypted_sw_err (root : anyhow.Error → ErrRoot)
    (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (hrkp : ReadKeyParametersContract root walks)
    (hctx'' : AnyWalkedCtxSpec walks root (alloc.vec.Vec key_parameter.KeyParameterValue))
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs) (iv tag d : alloc.vec.Vec Std.U8)
    (hv : BlobValueOf bs (.EncryptedCharacteristics iv tag d))
    (k : alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn))) (hsk : sk = some k)
    (hk : SuperKeyArc k) (z : keystore2_crypto.zvec.ZVec)
    (hdec : superKeyDecrypt k (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref iv)
      (alloc.vec.Vec.deref tag) = ok (.Ok z))
    (s : Slice Std.U8) (hz : zvecSlice z = ok s)
    (c : ErrRoot) (hfail : ParamsFail s.val c) :
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧ root e' = c := by
  sorry

/-- conditional: if the characteristics file holds a `CharacteristicsCache` value `d`, its first key
parameter list is complete (`f1`) and its elements give `hwl`, and reading the second list, from
the bytes after the first, fails with the class `c` (`ParamsFail`), `read_characteristics_file`
returns an error of class `c`. Hypotheses: as for `read_characteristics_file_hw_err`, with the
first list, and the assumption about the `map` adapter of the hardware list, which the translation
builds before the second read.
Intent: the code legacy_blob.rs:730-731 and the doc comment legacy_blob.rs:517-546. -/
theorem read_characteristics_file_cache_sw_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (hrkp : ReadKeyParametersContract root walks)
    (hctx'' : AnyWalkedCtxSpec walks root (alloc.vec.Vec key_parameter.KeyParameterValue))
    (viewHw : HwMap → List key_parameter.KeyParameter) (hhw : MapHwSpec viewHw)
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs) (d : alloc.vec.Vec Std.U8)
    (hv : BlobValueOf bs (.CharacteristicsCache d))
    (f1 : ParamSections) (hfr1 : frameParams d.val = .ok f1)
    (hwl : List key_parameter.KeyParameterValue)
    (hdec1 : decodeElems f1.indirect f1.count f1.elements = .ok hwl)
    (c : ErrRoot) (hfail : ParamsFail f1.rest c) :
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧ root e' = c := by
  sorry

/-- exact: the closure of the hardware list of `read_characteristics_file` (legacy_blob.rs:725),
whose state is the captured security level `sl`, maps a value `v` to the key parameter of `v` at
`sl` and keeps its state.
Intent: the code legacy_blob.rs:725 (`.map(|value| KeyParameter::new(value, hw_sec_level))`) and
the comment legacy_blob.rs:719-720: the parameters of the hardware-enforced list carry the security
level of the device. -/
theorem read_characteristics_file_hw_closure (sl : SecLevel) (v : key_parameter.KeyParameterValue) :
    read_characteristics_file.closure.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter.call_mut
      sl v = ok (mkKeyParameter v sl, sl) := by
  sorry

/-- conditional: the closure of the software list of `read_characteristics_file`
(legacy_blob.rs:733), which captures nothing (its state is `()`), maps a value `v` to the key
parameter of `v` at `SecurityLevel::KEYSTORE`, the number 100, and keeps its state `()`.
Hypothesis: the value 100 of the constant `KEYSTORE` (`KeystoreSecurityLevelSpec`).
Intent: the code legacy_blob.rs:733 (`.map(|value| KeyParameter::new(value,
SecurityLevel::KEYSTORE))`) and `test_with_encrypted_characteristics` (legacy_blob/tests.rs:357-373), which
compares the loaded parameters with `structured_test_params`; its expected software parameters
use `KEYSTORE` (legacy_blob/test_utils/legacy_blob_test_vectors.rs:35-44). -/
theorem read_characteristics_file_sw_closure (hks : KeystoreSecurityLevelSpec)
    (v : key_parameter.KeyParameterValue) :
    read_characteristics_file.closure_1.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter.call_mut
      () v = ok (mkKeyParameter v 100#i32, ()) := by
  sorry

end Keystore2Verify.LegacyBlob
