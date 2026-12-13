import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::read_characteristics_file`

`read_characteristics_file` reads the characteristics file of a key and returns its key
parameters as `LegacyKeyCharacteristics`. An absent file gives an empty `Cache`; a file gives a
`File` or a `Cache`, decrypted with the super key when it is encrypted; a corrupted, locked or
unreadable file is an error.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
open android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel
open keystore2.core.iter.traits.iterator.Iterator.map renaming default → mapDefault

/-! `owning_user` returns `user` for `uid`, the prefix and the alias hold the texts `tp` and `ta`,
and `read_characteristics_file` reads the file `<root>/user_<user>/.<uid>_chr_<encoded
prefix_alias>` (`chrFileBytes`) with `read_generic_blob`, whose contract relates its outcome to the
partial observation `file` of those bytes: the statement pins the exact outcome `fr` at that path
(`some`), and nothing is said about other paths. The path is built by the external functions of
`PathSpecs` with the contract for `encode_alias`, and twice its bytes are at most `isize::MAX`
bytes (idealisation I5). The blob read is then passed to `decrypt_if_required` and its value to
`read_key_parameters`, each with its contract; `walks` observes whether the cause chain of an error
can be walked: the contracts give it for the errors they return, and the `context` assumptions for
an `anyhow::Error` (`AnyWalkedCtxSpec`, `AnyDetailCtxSpec`) keep the root cause of such an error; a
super key is keystore2's `SuperKey` (`SuperKeyArc`); `read_characteristics_file` and
`decrypt_if_required` borrow the optional super key (`&Option<Arc<dyn AesGcm>>`,
legacy_blob.rs:633, 696), so neither drops the `Arc`. A list of `n` parameters is collected into a
vector, which grows by doubling from 4 elements of `sz` bytes each; above `isize::MAX` bytes Rust
panics with a capacity overflow, which the model does not represent (idealisation I5). The reader
contracts and their callers require the 64-bit AArch64 extraction target (`h64`,
EXTRACTION.md:49-52). -/

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::read_characteristics_file`**

boundary(SuperKey::decrypt): the statement pins the outcome of `SuperKey::decrypt` on the
encrypted value (one call): the AES-GCM decryption under the super key is not modelled (ledger row
BD-111).
dropped effect: the `ZVec` `z` of the `Decrypted` value of an unencrypted Keymaster blob is dropped
when the function returns the error; the plaintext `ZVec` of an encrypted value is dropped: for
`EncryptedCharacteristics` after its bytes are copied into a `Vec` (legacy_blob.rs:644-652), for
`EncryptedGeneric` likewise (669-679), for `Encrypted` as the value `Decrypted` that the function
discards when it returns the error (709-716). Discarding a nonempty plaintext `ZVec` runs
`ZVec::drop`, which wipes its bytes and attempts to unlock them (`munlock`), and logs with `error!`
when `munlock` fails (crypto/zvec.rs:74-89); an enabled logger that panics could unwind there, so
the typed error would not be returned. Idealisation I1 erases `Drop::drop`, which excludes that
run; S1 had no premise about `ZVec::drop`, and none is added here, so that the S1 statements
follow from this one.
conditional: the statement pins the outcome `fr` of `file` at the path of the file and, when the
file has a good header and a value, that value `v`. Then:
if the characteristics file is absent, `read_characteristics_file` returns `Ok (Cache params)`
with `params` empty, whatever the prefix;
if it cannot be opened or read, or is shorter than its header or its value, or is an unencrypted
Keymaster blob (`BlobKmPlain`) whose value cannot be converted into a `ZVec` (`zconv` gives an
error: its `mlock` fails), it returns an error of class `other` (an `io::Error`, `Error::BadLen` or
a `ZVec` error);
if it has another version than 3, or is a super key without a salt, or has an unknown type, it
returns an error whose root cause is `Rc VALUE_CORRUPTED`, the number 8 (class `ks`);
if it is an unencrypted Keymaster blob (type 4, neither encryption flag set) whose conversion into
a `ZVec` gives `z`, or a `Generic` blob (type 1, not encrypted), which hold no key characteristics,
it returns an error whose root cause is `Rc VALUE_CORRUPTED` (the value `Decrypted z` or `Generic`
is passed through `decrypt_if_required` and fails the test for key characteristics);
if it is encrypted and there is no super key, or it is a password-encrypted blob, it returns an
error whose root cause is `legacy_blob::Error::LockedComponent`: of class `other`, and
`LockedComponent` through the finer observation `detail`;
if it holds a `Characteristics` value `d` (type 5, not encrypted) whose key parameter list is
complete (`frameParams` gives `f`) and whose elements give the values `vals` (`decodeElems`), it
returns `Ok (File params)`, where `params` has one key parameter for each value, in order, with the
security level `SecurityLevel::KEYSTORE`, the number 100 (the bytes after the list are ignored);
if reading that list fails with the class `c` (`ParamsFail`: a field cut off, a section too long, a
range outside the indirect section or a bogus tag type), it returns an error of class `c`;
if it holds a `CharacteristicsCache` value `d` (type 6) with two complete key parameter lists, the
elements of the first (`f1`) giving `hwl` and those of the second, read from the bytes after the
first (`f1.rest`), giving `swl`, it returns `Ok (Cache params)`: the parameters of `hwl` with the
security level `hw_sec_level`, then those of `swl` with the security level
`SecurityLevel::KEYSTORE` (100); if reading the first list fails with the class `c`, it returns an
error of class `c` (in the Rust source this path returns before the second list is read); if the
first list gives `hwl` and reading the second fails with the class `c`, it returns an error of
class `c`;
if it is encrypted (`EncryptedCharacteristics`, `Encrypted` or `EncryptedGeneric`, with the IV `iv`,
the tag `tag` and the ciphertext `d`) and the super key is keystore2's `SuperKey` behind `k`: when
the decryption of the ciphertext with the IV and the tag returns an error `x` whose cause chain can
be walked, it returns an error with the root cause of `x`; when it returns the plaintext `z`, an
`EncryptedCharacteristics` file is read as the `Characteristics` value of the slice view `s` of `z`
(`Ok (File params)`, or an error of class `c` when reading the list of `s` fails with the class
`c`), and an `Encrypted` or `EncryptedGeneric` file, which holds no key characteristics, gives an
error whose root cause is `Rc VALUE_CORRUPTED` (the decrypted value is `Decrypted` or `Generic`).
Hypotheses: the outcome `fr` of `file` and the value `v` of a file with a good header (`hv`); the
`context` assumption for an `anyhow::Error`; and the message assumptions. Where a blob is passed to
`decrypt_if_required` (`hdir`): its contract and the `context` assumption for an `anyhow::Error`.
For a corrupted file: the value 8 of the constant `VALUE_CORRUPTED` (`ValueCorruptedSpec`). For a
file that holds no key characteristics (`hks`, and in `hdec` for a decrypted `Encrypted` or
`EncryptedGeneric` value): the `context` assumption for a `keystore2::error::Error` and the value
8 of `VALUE_CORRUPTED`. For a locked file (`hdctx`): the `context` assumption for an
`anyhow::Error` seen through `detail` (the contract gives `walks` for the `LockedComponent` error).
For an encrypted file with a super key (`hdec`): the super key is keystore2's `SuperKey`, the
decryption returns, and an error `x` of it can be walked; for a plaintext `z`: for
`EncryptedCharacteristics` and `EncryptedGeneric`, whose plaintext bytes `decrypt_if_required`
copies (legacy_blob.rs:644-652, 669-679), the slice view of `z` returns; for `Encrypted`, whose
plaintext it keeps as `Decrypted z` without taking its slice view (654-668), the observed outcome
`Ok (Blob flags (Decrypted z))` of `decrypt_if_required` (its contract states that outcome only
together with the slice view).
Where a key parameter list is read (`hchar`, `hcache`, and in `hdec` for
`EncryptedCharacteristics`): the contract for `read_key_parameters` and the `context` assumption
for an `anyhow::Error`; where the list is corrupted (`frameParams` gives `corrupted`, or the
elements give `corrupted`: a section too long or a bogus tag type), that the constant
`VALUE_CORRUPTED` returns (`∃ rc, VALUE_CORRUPTED = ok rc`), since the contract gives the error of
such a list only then: for the first list of a cache, for the second list once the first is read,
and for the list of a decrypted `EncryptedCharacteristics`; no element of the list has a byte range
that ends past `usize::MAX` (the contract says nothing about such a list); and, where every list is
complete, the assumptions about the iterator adapters that build the result, with the views
`viewSw`, `viewOpt`, `viewHw`, `viewFlat` and `viewChain` (with the `map` adapter of the hardware
list of a cache, which the translation builds before the second read), the bound on the vector,
and, when the software list (the one list of a file, the second list of a cache) is not empty, the
value 100 of the constant `KEYSTORE` (`KeystoreSecurityLevelSpec`): the closure of the software
list reads it once per element (legacy_blob.rs:733), and building the `map` adapter does not; when
the software list is empty, the observed outcome of the `map` call on its empty iterator, an
adapter whose view `viewSw` is empty (`MapSwSpec` states that outcome only for a closure that
returns on every value, which needs `KEYSTORE`).
Intent: the code legacy_blob.rs:701-704 and the caller `characteristics_file_to_cache`
(legacy_importer.rs:488-492), which keeps a `Cache` as it is: a key without a characteristics file
has no legacy parameters to add.
Intent: the code legacy_blob.rs:698-699 (the error of the read is returned with a context), the
code of `new_from_stream` (457-460: the error of the conversion is returned with a context) and
the test `read_golden_key_blob_too_short_test` (legacy_blob/tests.rs:138-145: a short blob is
`Error::BadLen`).
Intent: the code of `new_from_stream` (legacy_blob.rs:384-387, 462-470) and of
`read_characteristics_file` (698-699: the error is returned with a context).
Intent: the test `test_with_encrypted_characteristics` (legacy_blob/tests.rs:314-400: without the
super key, the root cause downcasts to `Error::LockedComponent`) and the caller
legacy_importer.rs:606-624, which checks for that error.
Intent: the code legacy_blob.rs:639-682 (for each of the three values the error of the decryption
is returned with a context) and 706-707, and the doc comment 625-632.
Intent: the code legacy_blob.rs:709-716 ("Characteristics file does not hold key
characteristics.").
Intent: the code legacy_blob.rs:457-460 (an unencrypted Keymaster blob is read as `Decrypted`),
633-638 (`Decrypted` is passed through) and 709-716 ("Characteristics file does not hold key
characteristics."); the test `test_legacy_blobs` (legacy_blob/tests.rs:255-262) reads such a blob
as `Decrypted` of its value.
Intent: the code legacy_blob.rs:654-682 (`Encrypted` decrypts to `Decrypted`, `EncryptedGeneric` to
`Generic`) and 709-716 ("Characteristics file does not hold key characteristics.").
Intent: the code legacy_blob.rs:730-740 (each value of the one list becomes a `KeyParameter` at
`SecurityLevel::KEYSTORE`, and a characteristics file gives `File`) and the doc comment 517-519 (a
characteristics file stores one list). No test reads an unencrypted characteristics file; the
encrypted file of the `EncryptedCharacteristics` case decrypts to this value.
Intent: the doc comment legacy_blob.rs:625-632 (`EncryptedCharacteristics` maps to
`Characteristics`) and the code 639-653, 730-740. The test `test_with_encrypted_characteristics`
(legacy_blob/tests.rs:314-400) asserts the parameters read from an encrypted file
(`structured_test_params()`), with a super key of the test type `TestKey`, which is not keystore2's
`SuperKey` and so is outside `SuperKeyArc`; the on-device test `keystore2_encrypted_characteristics`
(tests/legacy_blobs/keystore2_legacy_blob_tests.rs:128-340) runs the decryption with keystore2's
super key and compares the authorizations that keystore2 imports with `structured_test_params()`.
Intent: the code legacy_blob.rs:718-740 and its comment 719-720 ("the first is the hardware
enforced list"). The test `test_legacy_blobs` (legacy_blob/tests.rs:177-297) exercises this parse of
the cache files `USRPKEY_AUTHBOUND_CHR` and `USRPKEY_NON_AUTHBOUND_CHR` but does not assert the
lists (it binds them to `_params`); the on-device test `keystore2_encrypted_certificates`
(tests/legacy_blobs/keystore2_legacy_blob_tests.rs:371-552) compares the authorizations that
keystore2 imports from such a file with `structured_test_params_cache()`.
Intent: the code legacy_blob.rs:720-723 (the error of the first list is returned with a context)
and the doc comment of `read_key_parameters` (legacy_blob.rs:517-546, the layout that a corrupted
list breaks).
Intent: the code legacy_blob.rs:730-731 (the error of the list is returned with a context) and the
doc comment legacy_blob.rs:517-546.
Intent: the code legacy_blob.rs:639-653 (`EncryptedCharacteristics` decrypts to `Characteristics`)
and 730-731 (the error of the list is returned with a context), and the doc comment
legacy_blob.rs:517-546.
Intent: the code legacy_blob.rs:730-731 and the doc comment legacy_blob.rs:517-546. -/
@[step]
theorem read_characteristics_file_spec (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64)
    (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw_sec_level : SecurityLevel)
    (super_key : Option (alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn))))
    (user : utils.AndroidUserId)
    (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (fr : FileRead)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = some fr)
    (v : legacy_blob.BlobValue)
    (hv : ∀ bs, fr = .bytes bs → BlobHeaderOk bs → (∃ v', BlobValueOf bs v') → BlobValueOf bs v)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdir : (∃ bs, fr = .bytes bs ∧ (BlobHeaderOk bs ∧ BlobValueOf bs v ∨
        BlobKmPlain bs ∧ ∃ z, zconv (blobPayload bs) = .Ok z)) →
      DecryptIfRequiredContract root detail walks ∧ AnyWalkedCtxSpec walks root legacy_blob.Blob)
    (hvc : ∀ bs, fr = .bytes bs → BlobCorrupted bs → ValueCorruptedSpec)
    (hks : (∃ bs, fr = .bytes bs ∧ (BlobHeaderOk bs ∧ BlobValueOf bs v ∧ (∃ d, v = .Generic d) ∨
        BlobKmPlain bs ∧ ∃ z, zconv (blobPayload bs) = .Ok z)) →
      KsErrCtxSpec root legacy_blob.LegacyKeyCharacteristics ∧ ValueCorruptedSpec)
    (hdctx : ∀ bs, fr = .bytes bs → BlobHeaderOk bs → BlobValueOf bs v →
      (super_key = none ∧ (blobValueIndex v = 2 ∨ blobValueIndex v = 5 ∨ blobValueIndex v = 6) ∨
        blobValueIndex v = 4) →
      AnyDetailCtxSpec walks detail legacy_blob.Blob)
    (viewHw : HwMap → List key_parameter.KeyParameter)
    (viewSw : SwMap → List key_parameter.KeyParameter) (viewOpt : HwOpt → List HwMap)
    (viewFlat : HwFlat → List key_parameter.KeyParameter)
    (viewChain : ParamChain → List key_parameter.KeyParameter) (sz : Std.Usize)
    (hchar : ∀ bs, fr = .bytes bs → BlobHeaderOk bs → BlobValueOf bs v → ∀ d,
      v = .Characteristics d →
      ReadKeyParametersContract root walks ∧
        AnyWalkedCtxSpec walks root (alloc.vec.Vec key_parameter.KeyParameterValue) ∧
        (((∃ n, frameParams d.val = .corrupted n) ∨ ∃ f, frameParams d.val = .ok f ∧
            decodeElems f.indirect f.count f.elements = .corrupted) →
          ∃ rc, VALUE_CORRUPTED = ok rc) ∧
        ∀ f, frameParams d.val = .ok f →
          decodeElems f.indirect f.count f.elements ≠ .overflow ∧
          ∀ vals, decodeElems f.indirect f.count f.elements = .ok vals →
            MapSwSpec viewSw ∧ OptionIntoIterSpec viewOpt ∧ FlattenSpec viewOpt viewHw viewFlat ∧
            ChainSpec viewFlat viewSw viewChain ∧ ChainNextSpec viewChain ∧
            (vals ≠ [] → KeystoreSecurityLevelSpec) ∧
            (vals = [] → ∀ it : KpvIntoIter, it.val = [] →
              ∃ m, mapDefault kpvIterInst swFnMut it () = ok m ∧ viewSw m = []) ∧
            core.mem.size_of key_parameter.KeyParameter = ok sz ∧
            0 < sz.val ∧ max 4 (2 * vals.length) * sz.val ≤ Std.Isize.max)
    (hcache : ∀ bs, fr = .bytes bs → BlobHeaderOk bs → BlobValueOf bs v → ∀ d,
      v = .CharacteristicsCache d →
      ReadKeyParametersContract root walks ∧
        AnyWalkedCtxSpec walks root (alloc.vec.Vec key_parameter.KeyParameterValue) ∧
        (((∃ n, frameParams d.val = .corrupted n) ∨ ∃ f1, frameParams d.val = .ok f1 ∧
            decodeElems f1.indirect f1.count f1.elements = .corrupted) →
          ∃ rc, VALUE_CORRUPTED = ok rc) ∧
        ∀ f1, frameParams d.val = .ok f1 →
          decodeElems f1.indirect f1.count f1.elements ≠ .overflow ∧
          ∀ hwl, decodeElems f1.indirect f1.count f1.elements = .ok hwl →
            MapHwSpec viewHw ∧
            (((∃ n, frameParams f1.rest = .corrupted n) ∨ ∃ f2, frameParams f1.rest = .ok f2 ∧
                decodeElems f2.indirect f2.count f2.elements = .corrupted) →
              ∃ rc, VALUE_CORRUPTED = ok rc) ∧
            ∀ f2, frameParams f1.rest = .ok f2 →
              decodeElems f2.indirect f2.count f2.elements ≠ .overflow ∧
              ∀ swl, decodeElems f2.indirect f2.count f2.elements = .ok swl →
                MapSwSpec viewSw ∧ OptionIntoIterSpec viewOpt ∧
                FlattenSpec viewOpt viewHw viewFlat ∧ ChainSpec viewFlat viewSw viewChain ∧
                ChainNextSpec viewChain ∧ (swl ≠ [] → KeystoreSecurityLevelSpec) ∧
                (swl = [] → ∀ it : KpvIntoIter, it.val = [] →
                  ∃ m, mapDefault kpvIterInst swFnMut it () = ok m ∧ viewSw m = []) ∧
                core.mem.size_of key_parameter.KeyParameter = ok sz ∧ 0 < sz.val ∧
                max 4 (2 * (hwl.length + swl.length)) * sz.val ≤ Std.Isize.max)
    (hdec : ∀ k, super_key = some k → ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      BlobValueOf bs v → ∀ iv tag d, (v = .EncryptedCharacteristics iv tag d ∨
        v = .Encrypted iv tag d ∨ v = .EncryptedGeneric iv tag d) →
      SuperKeyArc k ∧ ∃ r, superKeyDecrypt k (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref iv)
        (alloc.vec.Vec.deref tag) = ok r ∧ (∀ x, r = .Err x → walks x) ∧
      ∀ z, r = .Ok z →
        (v = .EncryptedCharacteristics iv tag d → ∃ s, zvecSlice z = ok s ∧
          ReadKeyParametersContract root walks ∧
          AnyWalkedCtxSpec walks root (alloc.vec.Vec key_parameter.KeyParameterValue) ∧
          (((∃ n, frameParams s.val = .corrupted n) ∨ ∃ f, frameParams s.val = .ok f ∧
              decodeElems f.indirect f.count f.elements = .corrupted) →
            ∃ rc, VALUE_CORRUPTED = ok rc) ∧
          ∀ f, frameParams s.val = .ok f →
            decodeElems f.indirect f.count f.elements ≠ .overflow ∧
            ∀ vals, decodeElems f.indirect f.count f.elements = .ok vals →
              MapSwSpec viewSw ∧ OptionIntoIterSpec viewOpt ∧
              FlattenSpec viewOpt viewHw viewFlat ∧ ChainSpec viewFlat viewSw viewChain ∧
              ChainNextSpec viewChain ∧ (vals ≠ [] → KeystoreSecurityLevelSpec) ∧
              (vals = [] → ∀ it : KpvIntoIter, it.val = [] →
                ∃ m, mapDefault kpvIterInst swFnMut it () = ok m ∧ viewSw m = []) ∧
              core.mem.size_of key_parameter.KeyParameter = ok sz ∧ 0 < sz.val ∧
              max 4 (2 * vals.length) * sz.val ≤ Std.Isize.max) ∧
        (v = .EncryptedGeneric iv tag d → ∃ s, zvecSlice z = ok s) ∧
        (v = .Encrypted iv tag d →
          decrypt_if_required (some k) { flags := bs.getD 2 0#u8, value := v } =
            ok (.Ok { flags := bs.getD 2 0#u8, value := .Decrypted z })) ∧
        (v ≠ .EncryptedCharacteristics iv tag d →
          KsErrCtxSpec root legacy_blob.LegacyKeyCharacteristics ∧ ValueCorruptedSpec)) :
    read_characteristics_file self uid pre al hw_sec_level super_key
      ⦃ (result : core.result.Result legacy_blob.LegacyKeyCharacteristics anyhow.Error) =>
      (fr = .absent → ∃ params, result = .Ok (.Cache params) ∧ params.val = []) ∧
      ((fr = .failed ∨ ∃ bs, fr = .bytes bs ∧
          (BlobBadLen bs ∨ BlobKmPlain bs ∧ ∃ x, zconv (blobPayload bs) = .Err x)) →
        ∃ e', result = .Err e' ∧ root e' = ErrRoot.other) ∧
      (∀ bs, fr = .bytes bs → BlobCorrupted bs →
        ∃ e', result = .Err e' ∧ root e' = ErrRoot.ks (error.Error.Rc 8#i32)) ∧
      (∀ bs, fr = .bytes bs → BlobKmPlain bs → (∃ z, zconv (blobPayload bs) = .Ok z) →
        ∃ e', result = .Err e' ∧ root e' = ErrRoot.ks (error.Error.Rc 8#i32)) ∧
      (∀ bs, fr = .bytes bs → BlobHeaderOk bs → BlobValueOf bs v →
        (super_key = none ∧ (blobValueIndex v = 2 ∨ blobValueIndex v = 5 ∨
            blobValueIndex v = 6) ∨ blobValueIndex v = 4 →
          ∃ e', result = .Err e' ∧ root e' = ErrRoot.other ∧
            detail e' = .legacy legacy_blob.Error.LockedComponent) ∧
        (∀ d, v = .Generic d →
          ∃ e', result = .Err e' ∧ root e' = ErrRoot.ks (error.Error.Rc 8#i32)) ∧
        (∀ d, v = .Characteristics d →
          (∀ f, frameParams d.val = .ok f → ∀ vals,
            decodeElems f.indirect f.count f.elements = .ok vals →
            ∃ params, result = .Ok (.File params) ∧
              params.val = vals.map fun x => mkKeyParameter x 100#i32) ∧
          ∀ c, ParamsFail d.val c → ∃ e', result = .Err e' ∧ root e' = c) ∧
        (∀ d, v = .CharacteristicsCache d →
          (∀ f1, frameParams d.val = .ok f1 → ∀ hwl,
            decodeElems f1.indirect f1.count f1.elements = .ok hwl →
            (∀ f2, frameParams f1.rest = .ok f2 → ∀ swl,
              decodeElems f2.indirect f2.count f2.elements = .ok swl →
              ∃ params, result = .Ok (.Cache params) ∧
                params.val = (hwl.map fun x => mkKeyParameter x hw_sec_level) ++
                  (swl.map fun x => mkKeyParameter x 100#i32)) ∧
            ∀ c, ParamsFail f1.rest c → ∃ e', result = .Err e' ∧ root e' = c) ∧
          ∀ c, ParamsFail d.val c → ∃ e', result = .Err e' ∧ root e' = c) ∧
        ∀ k, super_key = some k → ∀ iv tag d, (v = .EncryptedCharacteristics iv tag d ∨
            v = .Encrypted iv tag d ∨ v = .EncryptedGeneric iv tag d) →
          (∀ x, superKeyDecrypt k (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref iv)
              (alloc.vec.Vec.deref tag) = ok (.Err x) →
            ∃ e', result = .Err e' ∧ root e' = root x) ∧
          ∀ z, superKeyDecrypt k (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref iv)
              (alloc.vec.Vec.deref tag) = ok (.Ok z) →
            (∀ s, zvecSlice z = ok s → v = .EncryptedCharacteristics iv tag d →
              (∀ f, frameParams s.val = .ok f → ∀ vals,
                decodeElems f.indirect f.count f.elements = .ok vals →
                ∃ params, result = .Ok (.File params) ∧
                  params.val = vals.map fun x => mkKeyParameter x 100#i32) ∧
              ∀ c, ParamsFail s.val c → ∃ e', result = .Err e' ∧ root e' = c) ∧
            (v ≠ .EncryptedCharacteristics iv tag d →
              ∃ e', result = .Err e' ∧ root e' = ErrRoot.ks (error.Error.Rc 8#i32))) ⦄ := by
  sorry

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file.closure.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.LegacyBlob

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::read_characteristics_file::{impl core::ops::function::FnMut<(keystore2::key_parameter::KeyParameterValue,), keystore2::key_parameter::KeyParameter> for keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::read_characteristics_file::{closure}<'_0>}::call_mut`**

exact: the closure of the hardware list of `read_characteristics_file` (legacy_blob.rs:725),
whose state is the captured security level `sl`, maps a value `value` to the key parameter of
`value` at `sl` and keeps its state.
Intent: the code legacy_blob.rs:725 (`.map(|value| KeyParameter::new(value, hw_sec_level))`) and
the comment legacy_blob.rs:719-720: the parameters of the hardware-enforced list carry the security
level of the device. -/
@[step]
theorem call_mut_spec (sl : SecLevel) (value : key_parameter.KeyParameterValue) :
    call_mut sl value
      ⦃ (result : key_parameter.KeyParameter ×
          legacy_blob.LegacyBlobLoader.read_characteristics_file.closure) =>
      result = (mkKeyParameter value sl, sl) ⦄ := by
  sorry

end keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file.closure.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter

namespace keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file.closure_1.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.LegacyBlob

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::read_characteristics_file::{impl core::ops::function::FnMut<(keystore2::key_parameter::KeyParameterValue,), keystore2::key_parameter::KeyParameter> for keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::read_characteristics_file::{closure#1}}::call_mut`**

conditional: the closure of the software list of `read_characteristics_file`
(legacy_blob.rs:733), which captures nothing (its state is `()`), maps a value `value` to the key
parameter of `value` at `SecurityLevel::KEYSTORE`, the number 100, and keeps its state `()`.
Hypothesis: the value 100 of the constant `KEYSTORE` (`KeystoreSecurityLevelSpec`).
Intent: the code legacy_blob.rs:733 (`.map(|value| KeyParameter::new(value,
SecurityLevel::KEYSTORE))`) and `test_with_encrypted_characteristics` (legacy_blob/tests.rs:357-373), which
compares the loaded parameters with `structured_test_params`; its expected software parameters
use `KEYSTORE` (legacy_blob/test_utils/legacy_blob_test_vectors.rs:35-44). -/
@[step]
theorem call_mut_spec (hks : KeystoreSecurityLevelSpec)
    (value : key_parameter.KeyParameterValue) :
    call_mut () value
      ⦃ (result : key_parameter.KeyParameter ×
          legacy_blob.LegacyBlobLoader.read_characteristics_file.closure_1) =>
      result = (mkKeyParameter value 100#i32, ()) ⦄ := by
  sorry

end keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file.closure_1.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter
