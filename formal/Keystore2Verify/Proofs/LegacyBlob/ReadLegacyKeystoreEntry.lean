import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open legacy_blob.LegacyBlobLoader
open core.ops.function
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
open read_legacy_keystore_entry.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleBlobOptionVecU8 → entryClosureInst

/-! In each theorem but the first, the alias does not start with one of the four prefixes of
Keystore 1.0, `owning_user` returns `user` for `uid`, and `read_legacy_keystore_entry` reads the
file `<root>/user_<user>/<uid>_<encoded alias>` (`entryFileBytes`) with
`read_generic_blob_decrypt_with`, whose contract relates its outcome to `file` of those bytes.
The path is built by the external functions of `PathSpecs` with the contracts for
`is_keystore_alias` and `encode_alias`, and twice its bytes are at most `isize::MAX` bytes
(idealisation I5). The decryption closure `decrypt` comes from a crate that the translation does
not extract: where the contract for `read_generic_blob_decrypt_with` is used, it is the closure of
`import_one_legacy_entry` (legacykeystore/lib.rs:516-525, `EntryDecryptClosure`), whose type is the
type `AppUid` of its capture; `walks` observes whether the cause chain of an error can be walked,
and `drops` whether dropping a closure value returns (keystore2's closure captures `&uid`, and its
drop does nothing). Where the closure is dropped unused, a theorem takes `drops decrypt`. In the
first theorem the closure is any closure whose drop returns, and in the two theorems about the
closure of `and_then` any closure. `file` is a partial observation: each theorem requires the exact
outcome at the path of the entry (`some`), and nothing is said about other paths. The `context`
assumptions for an `anyhow::Error` (`AnyWalkedCtxSpec`, `AnyDetailCtxSpec`) keep the root cause of
an error whose cause chain can be walked (`walks`); the contract gives `walks` for the errors it
returns. The reader contracts and their callers require the 64-bit AArch64 extraction target
(`h64`, EXTRACTION.md:49-52). -/

/-- conditional: if the alias starts with one of the four prefixes (`hasKnownPrefix`),
`read_legacy_keystore_entry` returns `Ok None`. In the Rust source this path logs a warning and
returns before any file is read; the closure is dropped unused. Hypotheses: the contract for
`is_keystore_alias`, the assumptions about the logging calls, and that the drop of the closure
returns (`drops decrypt`).
Intent: the doc comment of `make_legacy_keystore_entry_filename` (legacy_blob.rs:918-920: "Legacy
blob file names must not use known keystore prefixes"). -/
theorem read_legacy_keystore_entry_prefixed {F : Type} (inst : DecryptFn F)
    (drops : F → Prop) (hlog : LogSpecs) (hik : IsKeystoreAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : F)
    (hdrop : drops decrypt) (hpre : hasKnownPrefix al.val = true) :
    read_legacy_keystore_entry inst self uid al decrypt = ok (.Ok none) := by
  sorry

/-- conditional: if the file of the entry is absent, `read_legacy_keystore_entry` returns `Ok
None`; the closure is dropped unused. Hypotheses: the contract for
`read_generic_blob_decrypt_with` and `file` of the path; the drop of the closure returns
(`drops decrypt`); the assumption about `and_then`; the `context` assumption for an
`anyhow::Error`; and the message assumptions.
Intent: the doc comment legacy_blob.rs:805 ("Read a legacy keystore entry blob") and the caller
legacykeystore/lib.rs:526-536 (`None` means that there is no legacy entry to import). -/
theorem read_legacy_keystore_entry_absent (inst : DecryptFn utils.AppUid)
    (root : anyhow.Error → ErrRoot) (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (walks : anyhow.Error → Prop) (hinst : EntryDecryptClosure root detail walks inst)
    (hmsg : MessageSpecs)
    (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (hand : OptionAndThenSpec (entryClosureInst inst))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (drops : utils.AppUid → Prop)
    (zconv : ZVecConv) (called : DecryptFn utils.AppUid → std.path.Path → utils.AppUid → Bool)
    (h64 : System.Platform.numBits = 64) (hrd : ReadGenericBlobDecryptWithContract h64 pview file root detail walks drops zconv called)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : utils.AppUid)
    (hdrop : drops decrypt) (hpre : hasKnownPrefix al.val = false)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (hfile : file (entryFileBytes (view self.path) user uid al.val) = some .absent) :
    read_legacy_keystore_entry inst self uid al decrypt = ok (.Ok none) := by
  sorry

/-- conditional: if the file of the entry is a blob of type `Generic` (not encrypted) with the
value `d`, `read_legacy_keystore_entry` returns `Ok (Some d)`, the bytes of the file; the closure
is not called and is dropped. Hypotheses: those of `read_legacy_keystore_entry_absent`, with the
bytes `bs` of the file, whose header is good and whose value is `Generic d`.
Intent: the doc comment legacy_blob.rs:805 and the caller legacykeystore/lib.rs:528-530, which
stores the returned bytes as the entry; the doc comment of `new_from_stream_decrypt_with`
(legacy_blob.rs:483-484: "The callback is only called if the to-be-read blob is encrypted"). -/
theorem read_legacy_keystore_entry_generic (inst : DecryptFn utils.AppUid)
    (root : anyhow.Error → ErrRoot) (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (walks : anyhow.Error → Prop) (hinst : EntryDecryptClosure root detail walks inst)
    (hmsg : MessageSpecs)
    (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (hand : OptionAndThenSpec (entryClosureInst inst))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (drops : utils.AppUid → Prop)
    (zconv : ZVecConv) (called : DecryptFn utils.AppUid → std.path.Path → utils.AppUid → Bool)
    (h64 : System.Platform.numBits = 64) (hrd : ReadGenericBlobDecryptWithContract h64 pview file root detail walks drops zconv called)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : utils.AppUid)
    (hdrop : drops decrypt) (hpre : hasKnownPrefix al.val = false)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (bs : List Std.U8)
    (hfile : file (entryFileBytes (view self.path) user uid al.val) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs)
    (d : alloc.vec.Vec Std.U8) (hv : BlobValueOf bs (.Generic d)) :
    read_legacy_keystore_entry inst self uid al decrypt = ok (.Ok (some d)) := by
  sorry

/-- boundary(decryption callback): the statement pins the outcome of the decryption callback of
`import_one_legacy_entry` on the blob (one call): its read of the global super key and
`SuperKey::decrypt` are not modelled (ledger row BD-111).
dropped effect: the plaintext `ZVec` `z` is dropped after its bytes are copied into a `Vec`
(legacy_blob.rs:502-506), which wipes its nonempty buffer and attempts to unlock it (`munlock`, crypto/zvec.rs:74-89);
the model runs no destructor (idealisation I1).
conditional: if the file of the entry is a blob of type `Generic` that is encrypted, with the IV
`iv`, the tag `tag` and the ciphertext `d`, and the closure, called once with `d`, `iv`, `tag`, no
salt and no key size, returns the plaintext `z` whose slice view is `s`,
`read_legacy_keystore_entry` returns `Ok (Some v)` with the bytes of `s`. Hypotheses: those of
`read_legacy_keystore_entry_generic` except the drop of the closure (it is called), with the value
`EncryptedGeneric iv tag d` and the outcome of the closure.
Intent: the doc comment of `new_from_stream_decrypt_with` (legacy_blob.rs:473-484: the callback
deciphers the message with the IV and the AEAD tag) and the caller legacykeystore/lib.rs:516-531,
whose closure decrypts with the super key of the user and stores the plaintext. -/
theorem read_legacy_keystore_entry_encrypted (inst : DecryptFn utils.AppUid)
    (root : anyhow.Error → ErrRoot) (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (walks : anyhow.Error → Prop) (hinst : EntryDecryptClosure root detail walks inst)
    (hmsg : MessageSpecs)
    (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (hand : OptionAndThenSpec (entryClosureInst inst))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (drops : utils.AppUid → Prop)
    (zconv : ZVecConv) (called : DecryptFn utils.AppUid → std.path.Path → utils.AppUid → Bool)
    (h64 : System.Platform.numBits = 64) (hrd : ReadGenericBlobDecryptWithContract h64 pview file root detail walks drops zconv called)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : utils.AppUid)
    (hpre : hasKnownPrefix al.val = false)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (bs : List Std.U8)
    (hfile : file (entryFileBytes (view self.path) user uid al.val) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs)
    (iv tag d : alloc.vec.Vec Std.U8) (hv : BlobValueOf bs (.EncryptedGeneric iv tag d))
    (z : keystore2_crypto.zvec.ZVec)
    (hcall : inst.call_once decrypt (alloc.vec.Vec.deref d, alloc.vec.Vec.deref iv,
      alloc.vec.Vec.deref tag, none, none) = ok (.Ok z))
    (s : Slice Std.U8) (hz : zvecSlice z = ok s) :
    ∃ v, read_legacy_keystore_entry inst self uid al decrypt = ok (.Ok (some v)) ∧
      v.val = s.val := by
  sorry

/-- boundary(decryption callback): the statement pins the outcome of the decryption callback of
`import_one_legacy_entry` on the blob (one call): its read of the global super key and
`SuperKey::decrypt` are not modelled (ledger row BD-111).
dropped effect: the `ZVec` `z` of the value `Decrypted z` is dropped by the closure of
`and_then` (legacy_blob.rs:823-829), which wipes its nonempty buffer and attempts to unlock it (`munlock`,
crypto/zvec.rs:74-89); the model runs no destructor (idealisation I1).
conditional: if the file of the entry is a Keymaster blob `Encrypted`, or a password-encrypted
blob `PwEncrypted` (a super key file), and the closure, called once with the arguments of
`CallbackArgs` (for `PwEncrypted` the salt and the key size, 16 or 32, of the file), returns the
plaintext `z`, `read_legacy_keystore_entry` returns `Ok None`: the reader gives `Decrypted z`, which
is not a legacy keystore entry, and the Rust source logs a message. Hypotheses: those of
`read_legacy_keystore_entry_encrypted`, with that value and the arguments of the call, and the
assumptions about the logging calls.
Intent: the code legacy_blob.rs:491-501 (the callback is called for `Encrypted` and `PwEncrypted`,
and its result is kept as `Decrypted`) and 823-829 ("Unexpected legacy keystore entry blob type.
Ignoring"); the test `read_aes_gcm_encrypted_key_blob_test` (legacy_blob/tests.rs:105-135: an
`Encrypted` blob calls the callback without salt and key size and gives `Decrypted`). -/
theorem read_legacy_keystore_entry_decrypted (inst : DecryptFn utils.AppUid)
    (root : anyhow.Error → ErrRoot) (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (walks : anyhow.Error → Prop) (hinst : EntryDecryptClosure root detail walks inst)
    (hmsg : MessageSpecs)
    (hlog : LogSpecs) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (hand : OptionAndThenSpec (entryClosureInst inst))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (drops : utils.AppUid → Prop)
    (zconv : ZVecConv) (called : DecryptFn utils.AppUid → std.path.Path → utils.AppUid → Bool)
    (h64 : System.Platform.numBits = 64) (hrd : ReadGenericBlobDecryptWithContract h64 pview file root detail walks drops zconv called)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : utils.AppUid)
    (hpre : hasKnownPrefix al.val = false)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (bs : List Std.U8)
    (hfile : file (entryFileBytes (view self.path) user uid al.val) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs)
    (v : legacy_blob.BlobValue) (hv : BlobValueOf bs v) (a : DecryptArgs) (ha : CallbackArgs v a)
    (hkind : blobValueIndex v = 4 ∨ blobValueIndex v = 5) (z : keystore2_crypto.zvec.ZVec)
    (hcall : inst.call_once decrypt a = ok (.Ok z)) (s : Slice Std.U8) (hz : zvecSlice z = ok s) :
    read_legacy_keystore_entry inst self uid al decrypt = ok (.Ok none) := by
  sorry

/-- boundary(decryption callback): the statement pins the outcome of the decryption callback of
`import_one_legacy_entry` on the blob (one call): its read of the global super key and
`SuperKey::decrypt` are not modelled (ledger row BD-111).
conditional: if the file of the entry is an encrypted blob (`EncryptedGeneric`, `Encrypted` or
`PwEncrypted`), and the closure, called once with the arguments of `CallbackArgs`, returns an error
`x` whose cause chain can be walked, `read_legacy_keystore_entry` returns an error with the root
cause of `x`, seen through `root` and through `detail`: no bytes are returned. Hypotheses: those
of `read_legacy_keystore_entry_decrypted` without the logging and `and_then` assumptions, with the
outcome `Err x` of the closure, and the `context` assumption for an `anyhow::Error` seen through
`detail`.
Intent: the code legacy_blob.rs:491-506 (the error of the callback is returned with a context),
803 and 820-821, and the caller legacykeystore/lib.rs:516-527, whose closure returns an error when
the device is locked ("No key found for user. Device may be locked."), which the caller passes
on. -/
theorem read_legacy_keystore_entry_decrypt_err (inst : DecryptFn utils.AppUid)
    (root : anyhow.Error → ErrRoot) (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (walks : anyhow.Error → Prop) (hinst : EntryDecryptClosure root detail walks inst)
    (hmsg : MessageSpecs)
    (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (hdctx : AnyDetailCtxSpec walks detail (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (drops : utils.AppUid → Prop)
    (zconv : ZVecConv) (called : DecryptFn utils.AppUid → std.path.Path → utils.AppUid → Bool)
    (h64 : System.Platform.numBits = 64) (hrd : ReadGenericBlobDecryptWithContract h64 pview file root detail walks drops zconv called)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : utils.AppUid)
    (hpre : hasKnownPrefix al.val = false)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (bs : List Std.U8)
    (hfile : file (entryFileBytes (view self.path) user uid al.val) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs)
    (v : legacy_blob.BlobValue) (hv : BlobValueOf bs v) (a : DecryptArgs) (ha : CallbackArgs v a)
    (x : anyhow.Error) (hcall : inst.call_once decrypt a = ok (.Err x)) (hwx : walks x) :
    ∃ e', read_legacy_keystore_entry inst self uid al decrypt = ok (.Err e') ∧
      root e' = root x ∧ detail e' = detail x := by
  sorry

/-- boundary(decryption callback): the statement pins the outcome of the decryption callback of
`import_one_legacy_entry` on the blob (one call): its read of the global super key and
`SuperKey::decrypt` are not modelled (ledger row BD-111).
conditional: if the file of the entry is an encrypted blob (`EncryptedGeneric`, `Encrypted` or
`PwEncrypted`) and the closure is keystore2's closure for a user without a super key, which returns
the error of the legacy keystore crate (`NoSuperKeyError`: `legacykeystore::Error::Error(4)`,
`ERROR_SYSTEM_ERROR`, with a context), `read_legacy_keystore_entry` returns an error whose root
cause is that error: of class `other`, and `legacyKeystore (some 4)` through `detail`. It is not
keystore2's `Error::sys()` (the class `ks (Rc SYSTEM_ERROR)`), although the legacy keystore
service reports both as a system error. Hypotheses: those of
`read_legacy_keystore_entry_decrypt_err`, with that outcome of the closure.
Intent: the closure legacykeystore/lib.rs:516-525 ("No key found for user. Device may be locked."),
whose `Error` is the error type of its crate (legacykeystore/lib.rs:182-198), the code
legacy_blob.rs:491-506, 803, 820-821 (the error is returned with contexts), and the caller
legacykeystore/lib.rs:526-527, 220-227 (`into_logged_binder` downcasts the root cause to that
type). -/
theorem read_legacy_keystore_entry_no_super_key (inst : DecryptFn utils.AppUid)
    (root : anyhow.Error → ErrRoot) (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (walks : anyhow.Error → Prop) (hinst : EntryDecryptClosure root detail walks inst)
    (hmsg : MessageSpecs)
    (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (hdctx : AnyDetailCtxSpec walks detail (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (drops : utils.AppUid → Prop)
    (zconv : ZVecConv) (called : DecryptFn utils.AppUid → std.path.Path → utils.AppUid → Bool)
    (h64 : System.Platform.numBits = 64) (hrd : ReadGenericBlobDecryptWithContract h64 pview file root detail walks drops zconv called)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : utils.AppUid)
    (hpre : hasKnownPrefix al.val = false)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (bs : List Std.U8)
    (hfile : file (entryFileBytes (view self.path) user uid al.val) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs)
    (v : legacy_blob.BlobValue) (hv : BlobValueOf bs v) (a : DecryptArgs) (ha : CallbackArgs v a)
    (hnk : ∃ x, inst.call_once decrypt a = ok (.Err x) ∧ NoSuperKeyError root detail walks x) :
    ∃ e', read_legacy_keystore_entry inst self uid al decrypt = ok (.Err e') ∧
      root e' = ErrRoot.other ∧ detail e' = .legacyKeystore (some 4#i32) := by
  sorry

/-- boundary(decryption callback): the statement pins the outcome of the decryption callback of
`import_one_legacy_entry` on the blob (one call): its read of the global super key and
`SuperKey::decrypt` are not modelled (ledger row BD-111).
conditional: if the file of the entry is an encrypted blob (`EncryptedGeneric`, `Encrypted` or
`PwEncrypted`) and the closure, called once with the arguments of `CallbackArgs`, fails with `er` (a
panic: keystore2's closure panics when the lock of `SUPER_KEY` is poisoned),
`read_legacy_keystore_entry` fails with `er`: the panic is passed on. Hypotheses: those of
`read_legacy_keystore_entry_decrypt_err` without the `context` assumptions, with the failure of the
closure.
Intent: the caller legacykeystore/lib.rs:516-519 (`SUPER_KEY.read().unwrap()` in the closure) and
the code legacy_blob.rs:491-506, 820-821 (neither `read_generic_blob_decrypt_with` nor
`read_legacy_keystore_entry` catches a panic of the closure). -/
theorem read_legacy_keystore_entry_decrypt_fails (inst : DecryptFn utils.AppUid)
    (root : anyhow.Error → ErrRoot) (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (walks : anyhow.Error → Prop) (hinst : EntryDecryptClosure root detail walks inst)
    (hmsg : MessageSpecs)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (drops : utils.AppUid → Prop)
    (zconv : ZVecConv) (called : DecryptFn utils.AppUid → std.path.Path → utils.AppUid → Bool)
    (h64 : System.Platform.numBits = 64) (hrd : ReadGenericBlobDecryptWithContract h64 pview file root detail walks drops zconv called)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : utils.AppUid)
    (hpre : hasKnownPrefix al.val = false)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (bs : List Std.U8)
    (hfile : file (entryFileBytes (view self.path) user uid al.val) = some (.bytes bs))
    (hhdr : BlobHeaderOk bs)
    (v : legacy_blob.BlobValue) (hv : BlobValueOf bs v) (a : DecryptArgs) (ha : CallbackArgs v a)
    (er : Error) (hcall : inst.call_once decrypt a = fail er) :
    read_legacy_keystore_entry inst self uid al decrypt = fail er := by
  sorry

/-- conditional: a file holding key characteristics (`Characteristics`, `EncryptedCharacteristics`
or `CharacteristicsCache`) or a successfully converted plaintext Keymaster payload gives `Ok None`.
The reader drops the unused callback and logs that it ignored the blob type (legacy_blob.rs:457-460,
823-829). Hypotheses: those of `read_legacy_keystore_entry_generic`, the conversion outcome for the
Keymaster case, and the logging assumptions.
dropped effect: dropping the ignored Keymaster `ZVec` zeroes its buffer and attempts to unlock it
when nonempty (crypto/zvec.rs:74-89, idealisation I1).
Intent: the code legacy_blob.rs:823-829 ("Unexpected legacy keystore entry blob type. Ignoring"). -/
theorem read_legacy_keystore_entry_other (inst : DecryptFn utils.AppUid)
    (root : anyhow.Error → ErrRoot) (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (walks : anyhow.Error → Prop) (hinst : EntryDecryptClosure root detail walks inst)
    (hmsg : MessageSpecs)
    (hlog : LogSpecs) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (hand : OptionAndThenSpec (entryClosureInst inst))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (drops : utils.AppUid → Prop)
    (zconv : ZVecConv) (called : DecryptFn utils.AppUid → std.path.Path → utils.AppUid → Bool)
    (h64 : System.Platform.numBits = 64) (hrd : ReadGenericBlobDecryptWithContract h64 pview file root detail walks drops zconv called)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : utils.AppUid)
    (hdrop : drops decrypt) (hpre : hasKnownPrefix al.val = false)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (bs : List Std.U8)
    (hfile : file (entryFileBytes (view self.path) user uid al.val) = some (.bytes bs))
    (hkind : (BlobHeaderOk bs ∧ ∃ v, BlobValueOf bs v ∧
        (blobValueIndex v = 1 ∨ blobValueIndex v = 2 ∨ blobValueIndex v = 3)) ∨
      (BlobKmPlain bs ∧ ∃ z, zconv (blobPayload bs) = .Ok z)) :
    read_legacy_keystore_entry inst self uid al decrypt = ok (.Ok none) := by
  sorry

/-- conditional: if the file of the entry cannot be opened or read, or is shorter than its header
or its value, or converting its plaintext Keymaster payload fails (legacy_blob.rs:457-460),
`read_legacy_keystore_entry` returns an error of class `other`; the closure is
dropped unused. Hypotheses: those of `read_legacy_keystore_entry_absent`, with that outcome of
`file`.
Intent: the code legacy_blob.rs:820-821 (the error of the read is returned with the context
"Failed to read blob.") and the Binder conversion at error.rs:277-288: such an error reaches the
caller as `SYSTEM_ERROR`. -/
theorem read_legacy_keystore_entry_err (inst : DecryptFn utils.AppUid)
    (root : anyhow.Error → ErrRoot) (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (walks : anyhow.Error → Prop) (hinst : EntryDecryptClosure root detail walks inst)
    (hmsg : MessageSpecs)
    (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (drops : utils.AppUid → Prop)
    (zconv : ZVecConv) (called : DecryptFn utils.AppUid → std.path.Path → utils.AppUid → Bool)
    (h64 : System.Platform.numBits = 64) (hrd : ReadGenericBlobDecryptWithContract h64 pview file root detail walks drops zconv called)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : utils.AppUid)
    (hdrop : drops decrypt) (hpre : hasKnownPrefix al.val = false)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (hbad : file (entryFileBytes (view self.path) user uid al.val) = some .failed ∨
      ∃ bs, file (entryFileBytes (view self.path) user uid al.val) = some (.bytes bs) ∧
        (BlobBadLen bs ∨ (BlobKmPlain bs ∧ ∃ e, zconv (blobPayload bs) = .Err e))) :
    ∃ e', read_legacy_keystore_entry inst self uid al decrypt = ok (.Err e') ∧
      root e' = ErrRoot.other := by
  sorry

/-- conditional: if the file of the entry has another version than 3, or is a super key without a
salt, or has an unknown type, `read_legacy_keystore_entry` returns an error whose root cause is
`Rc VALUE_CORRUPTED`, the number 8 (class `ks`); the closure is dropped unused. Hypotheses: those of
`read_legacy_keystore_entry_absent`, with the bytes `bs` of the file, and the value 8 of the
constant `VALUE_CORRUPTED` (`ValueCorruptedSpec`).
Intent: the code of `new_from_stream` (legacy_blob.rs:384-387, 462-470: a blob of an unknown
version or type is `VALUE_CORRUPTED`) and legacy_blob.rs:820-821 (the error of the read is returned
with a context). -/
theorem read_legacy_keystore_entry_corrupted (inst : DecryptFn utils.AppUid)
    (root : anyhow.Error → ErrRoot) (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (walks : anyhow.Error → Prop) (hinst : EntryDecryptClosure root detail walks inst)
    (hmsg : MessageSpecs)
    (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (drops : utils.AppUid → Prop)
    (zconv : ZVecConv) (called : DecryptFn utils.AppUid → std.path.Path → utils.AppUid → Bool)
    (h64 : System.Platform.numBits = 64) (hrd : ReadGenericBlobDecryptWithContract h64 pview file root detail walks drops zconv called)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : utils.AppUid)
    (hdrop : drops decrypt) (hpre : hasKnownPrefix al.val = false)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (bs : List Std.U8)
    (hfile : file (entryFileBytes (view self.path) user uid al.val) = some (.bytes bs))
    (hbad : BlobCorrupted bs) (hvc : ValueCorruptedSpec) :
    ∃ e', read_legacy_keystore_entry inst self uid al decrypt = ok (.Err e') ∧
      root e' = ErrRoot.ks (error.Error.Rc 8#i32) := by
  sorry

/-- exact: the closure that `read_legacy_keystore_entry` passes to `Option::and_then` returns the
bytes of a blob whose value is `Generic`.
Intent: the code legacy_blob.rs:823-824 (`BlobValue::Generic(blob) => Some(blob)`) and the caller
legacykeystore/lib.rs:528-530, which stores these bytes. -/
theorem read_legacy_keystore_entry_closure_generic {F : Type} (inst : DecryptFn F)
    (b : legacy_blob.Blob) (d : alloc.vec.Vec Std.U8) (hv : b.value = .Generic d) :
    (entryClosureInst inst).call_once () b = ok (some d) := by
  sorry

/-- conditional: the closure that `read_legacy_keystore_entry` passes to `Option::and_then` returns
`None` for a blob whose value is not `Generic` (it logs a message). Hypothesis: the assumptions
about the logging calls.
dropped effect: dropping a consumed Decrypted payload wipes its nonempty secure buffer and
attempts to unlock its memory (crypto/zvec.rs:74-89, BD-110, idealisation I1).
Intent: the code legacy_blob.rs:825-828 ("Unexpected legacy keystore entry blob type.
Ignoring"). -/
theorem read_legacy_keystore_entry_closure_other {F : Type} (inst : DecryptFn F)
    (hlog : LogSpecs) (b : legacy_blob.Blob) (hv : ∀ d, b.value ≠ .Generic d) :
    (entryClosureInst inst).call_once () b = ok none := by
  sorry

end Keystore2Verify.LegacyBlob
