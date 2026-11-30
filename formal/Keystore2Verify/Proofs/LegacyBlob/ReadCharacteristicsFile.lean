import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open legacy_blob.LegacyBlobLoader
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
open android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel

/-- The optional super key that `read_characteristics_file` passes to `decrypt_if_required`. Both
borrow it (`&Option<Arc<dyn AesGcm>>`, legacy_blob.rs:633, 696), so neither drops the `Arc`. -/
abbrev SuperKey : Type := Option (alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn)))

/-! In each theorem `owning_user` returns `user` for `uid`, the prefix and the alias hold the texts
`tp` and `ta`, and `read_characteristics_file` reads the file
`<root>/user_<user>/.<uid>_chr_<encoded prefix_alias>` (`chrFileBytes`) with `read_generic_blob`,
whose contract relates its outcome to `file` of those bytes. The path is built by the external
functions of `PathSpecs` with the contract for `encode_alias`, and twice its bytes are at most
`isize::MAX` bytes (idealisation I5). The blob read is then passed to `decrypt_if_required` and its
value to `read_key_parameters`, each with its contract; `walks` observes whether the cause chain of
an error can be walked, and a super key is keystore2's `SuperKey` (`SuperKeyArc`). A list of `n`
parameters is collected into a vector, which grows by doubling from 4 elements of `sz` bytes each;
above `isize::MAX` bytes Rust panics with a capacity overflow, which the model does not represent
(idealisation I5). -/

/-- conditional: if the characteristics file is absent, `read_characteristics_file` returns
`Ok (Cache v)` with `v` empty. The result is a `Cache` whatever the prefix. Hypotheses: the outcome
of `file`; the `context` assumption for an `anyhow::Error`; and the message assumptions.
Intent: the code legacy_blob.rs:701-704 and the caller `characteristics_file_to_cache`
(legacy_importer.rs:488-492), which keeps a `Cache` as it is: a key without a characteristics file
has no legacy parameters to add. -/
theorem read_characteristics_file_absent (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = .absent) :
    ∃ v, read_characteristics_file self uid pre al hw sk = ok (.Ok (.Cache v)) ∧
      v.val = [] := by
  sorry

/-- conditional: if the characteristics file cannot be opened or read, or is shorter than its
header or its value, `read_characteristics_file` returns an error of class `other` (an
`io::Error` or `Error::BadLen`). Hypotheses: those of `read_characteristics_file_absent`, with that
outcome of `file`.
Intent: the code legacy_blob.rs:698-699 (the error of the read is returned with a context) and the
test `read_golden_key_blob_too_short_test` (legacy_blob/tests.rs:138-145: a short blob is
`Error::BadLen`). -/
theorem read_characteristics_file_read_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (hbad : file (chrFileBytes (view self.path) user uid pre.val al.val) = .failed ∨
      ∃ bs, file (chrFileBytes (view self.path) user uid pre.val al.val) = .bytes bs ∧
        BlobBadLen bs) :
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
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = .bytes bs)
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
the `context` assumptions for an `anyhow::Error` (with `root`, and with `detail` for an error whose
cause chain can be walked: the contract gives this for the `LockedComponent` error).
Intent: the test `test_with_encrypted_characteristics` (legacy_blob/tests.rs:314-400: without the
super key, the root cause downcasts to `Error::LockedComponent`) and the caller
legacy_importer.rs:606-624, which checks for that error. -/
theorem read_characteristics_file_locked (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyCtxLaw root legacy_blob.Blob)
    (hdctx : AnyDetailCtxLaw walks detail legacy_blob.Blob)
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = .bytes bs)
    (hhdr : BlobHeaderOk bs) (v : legacy_blob.BlobValue) (hv : BlobValueOf bs v)
    (hlock : (sk = none ∧ (blobValueIndex v = 2 ∨ blobValueIndex v = 5 ∨ blobValueIndex v = 6)) ∨
      blobValueIndex v = 4) :
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧
      root e' = ErrRoot.other ∧ detail e' = .legacy legacy_blob.Error.LockedComponent := by
  sorry

/-- conditional: if the characteristics file is encrypted (`EncryptedCharacteristics`, `Encrypted`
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
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyCtxLaw root legacy_blob.Blob)
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = .bytes bs)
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
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyCtxLaw root legacy_blob.Blob)
    (hks : KsErrCtxLaw root legacy_blob.LegacyKeyCharacteristics)
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = .bytes bs)
    (hhdr : BlobHeaderOk bs) (d : alloc.vec.Vec Std.U8) (hv : BlobValueOf bs (.Generic d))
    (hvc : ValueCorruptedSpec) :
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧
      root e' = ErrRoot.ks (error.Error.Rc 8#i32) := by
  sorry

/-- conditional: if the characteristics file is an encrypted blob of type `Encrypted` or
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
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyCtxLaw root legacy_blob.Blob)
    (hks : KsErrCtxLaw root legacy_blob.LegacyKeyCharacteristics)
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = .bytes bs)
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
encrypted) whose key parameter list is complete (`frameParams` gives `f`) and decodes to the values
`vals`, `read_characteristics_file` returns `Ok (File params)`, where `params` has one key parameter
for each value, in order, with the security level `SecurityLevel::KEYSTORE`, the number 100. The
bytes after the list are ignored. Hypotheses: those of `read_characteristics_file_absent`, with the
bytes `bs` of the file, whose header is good; the contracts for `decrypt_if_required` (a plaintext
value is passed through) and `read_key_parameters`; the value 100 of the constant `KEYSTORE`
(`KeystoreSecurityLevelSpec`); the assumptions about the
iterator adapters that build the result, with the views `viewSw`, `viewOpt`, `viewHw`, `viewFlat`
and `viewChain`; the `context` assumptions for an `anyhow::Error`; and the bound on the vector.
Intent: the test `test_legacy_blobs` (legacy_blob/tests.rs:177-297: a characteristics file gives
`LegacyKeyCharacteristics::File` of the parameters of the vector `KEY_PARAMETERS`, all at
`SecurityLevel::KEYSTORE`) and the doc comment legacy_blob.rs:517-519. -/
theorem read_characteristics_file_file (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyCtxLaw root legacy_blob.Blob)
    (decode : List Std.U8 → Nat → List Std.U8 →
      core.result.Result (alloc.vec.Vec key_parameter.KeyParameterValue) anyhow.Error)
    (hrkp : ReadKeyParametersContract decode root detail)
    (hctx'' : AnyCtxLaw root (alloc.vec.Vec key_parameter.KeyParameterValue))
    (viewSw : SwMap → List key_parameter.KeyParameter) (viewOpt : HwOpt → List HwMap)
    (viewHw : HwMap → List key_parameter.KeyParameter)
    (viewFlat : HwFlat → List key_parameter.KeyParameter)
    (viewChain : ParamChain → List key_parameter.KeyParameter)
    (hsw : MapSwSpec viewSw) (hopt : OptionIntoIterSpec viewOpt)
    (hflat : FlattenSpec viewOpt viewHw viewFlat) (hchain : ChainSpec viewFlat viewSw viewChain)
    (hnext : ChainNextSpec viewChain)
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = .bytes bs)
    (hhdr : BlobHeaderOk bs) (d : alloc.vec.Vec Std.U8) (hv : BlobValueOf bs (.Characteristics d))
    (f : ParamSections) (hfr : frameParams d.val = .ok f)
    (vals : alloc.vec.Vec key_parameter.KeyParameterValue)
    (hdecode : decode f.indirect f.count f.elements = .Ok vals)
    (hks : KeystoreSecurityLevelSpec)
    (sz : Std.Usize) (hsz : core.mem.size_of key_parameter.KeyParameter = ok sz)
    (hpos : 0 < sz.val)
    (hcap : max 4 (2 * vals.val.length) * sz.val ≤ Std.Isize.max) :
    ∃ params, read_characteristics_file self uid pre al hw sk = ok (.Ok (.File params)) ∧
      params.val = vals.val.map fun v => mkKeyParameter v 100#i32 := by
  sorry

/-- conditional: if the characteristics file is encrypted, the super key is keystore2's `SuperKey`
behind `k`, its decryption of the ciphertext with the IV and the tag of the file returns the
plaintext `z` with the slice view `s`, and `s` holds a complete key parameter list that decodes to
`vals`, `read_characteristics_file` returns `Ok (File params)` as in
`read_characteristics_file_file`: the decrypted bytes are read as a `Characteristics` value.
Hypotheses: those of `read_characteristics_file_file`, with the value
`EncryptedCharacteristics iv tag d` and the outcome of the decryption.
Intent: the test `test_with_encrypted_characteristics` (legacy_blob/tests.rs:314-400: with the
super key, the parameters of the encrypted file are read) and the doc comment
legacy_blob.rs:625-632 (`EncryptedCharacteristics` maps to `Characteristics`). -/
theorem read_characteristics_file_encrypted (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyCtxLaw root legacy_blob.Blob)
    (decode : List Std.U8 → Nat → List Std.U8 →
      core.result.Result (alloc.vec.Vec key_parameter.KeyParameterValue) anyhow.Error)
    (hrkp : ReadKeyParametersContract decode root detail)
    (hctx'' : AnyCtxLaw root (alloc.vec.Vec key_parameter.KeyParameterValue))
    (viewSw : SwMap → List key_parameter.KeyParameter) (viewOpt : HwOpt → List HwMap)
    (viewHw : HwMap → List key_parameter.KeyParameter)
    (viewFlat : HwFlat → List key_parameter.KeyParameter)
    (viewChain : ParamChain → List key_parameter.KeyParameter)
    (hsw : MapSwSpec viewSw) (hopt : OptionIntoIterSpec viewOpt)
    (hflat : FlattenSpec viewOpt viewHw viewFlat) (hchain : ChainSpec viewFlat viewSw viewChain)
    (hnext : ChainNextSpec viewChain)
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = .bytes bs)
    (hhdr : BlobHeaderOk bs) (iv tag d : alloc.vec.Vec Std.U8)
    (hv : BlobValueOf bs (.EncryptedCharacteristics iv tag d))
    (k : alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn))) (hsk : sk = some k)
    (hk : SuperKeyArc k) (z : keystore2_crypto.zvec.ZVec)
    (hdec : superKeyDecrypt k (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref iv)
      (alloc.vec.Vec.deref tag) = ok (.Ok z))
    (s : Slice Std.U8) (hz : zvecSlice z = ok s)
    (f : ParamSections) (hfr : frameParams s.val = .ok f)
    (vals : alloc.vec.Vec key_parameter.KeyParameterValue)
    (hdecode : decode f.indirect f.count f.elements = .Ok vals)
    (hks : KeystoreSecurityLevelSpec)
    (sz : Std.Usize) (hsz : core.mem.size_of key_parameter.KeyParameter = ok sz)
    (hpos : 0 < sz.val)
    (hcap : max 4 (2 * vals.val.length) * sz.val ≤ Std.Isize.max) :
    ∃ params, read_characteristics_file self uid pre al hw sk = ok (.Ok (.File params)) ∧
      params.val = vals.val.map fun v => mkKeyParameter v 100#i32 := by
  sorry

/-- conditional: if the characteristics file holds a `CharacteristicsCache` value `d` (type 6) with
two complete key parameter lists, the first (`f1`) decoding to `hwl` and the second, read from the
bytes after the first (`f1.rest`), decoding to `swl`, `read_characteristics_file` returns
`Ok (Cache params)`: the parameters of `hwl` with the security level `hw`, then those of `swl` with
the security level `SecurityLevel::KEYSTORE` (100). Hypotheses: those of
`read_characteristics_file_file`, with both lists, the assumption about the `map` adapter of the
hardware list, and the bound on the vector of both lists.
Intent: the test `test_legacy_blobs` (legacy_blob/tests.rs:177-297: a cache file gives
`LegacyKeyCharacteristics::Cache` of the vector `KEY_PARAMETERS_CACHE`, hardware-enforced
parameters first) and the comment legacy_blob.rs:718-719 ("the first is the hardware enforced
list"). -/
theorem read_characteristics_file_cache (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyCtxLaw root legacy_blob.Blob)
    (decode : List Std.U8 → Nat → List Std.U8 →
      core.result.Result (alloc.vec.Vec key_parameter.KeyParameterValue) anyhow.Error)
    (hrkp : ReadKeyParametersContract decode root detail)
    (hctx'' : AnyCtxLaw root (alloc.vec.Vec key_parameter.KeyParameterValue))
    (viewHw : HwMap → List key_parameter.KeyParameter)
    (viewSw : SwMap → List key_parameter.KeyParameter) (viewOpt : HwOpt → List HwMap)
    (viewFlat : HwFlat → List key_parameter.KeyParameter)
    (viewChain : ParamChain → List key_parameter.KeyParameter)
    (hhw : MapHwSpec viewHw) (hsw : MapSwSpec viewSw) (hopt : OptionIntoIterSpec viewOpt)
    (hflat : FlattenSpec viewOpt viewHw viewFlat) (hchain : ChainSpec viewFlat viewSw viewChain)
    (hnext : ChainNextSpec viewChain)
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = .bytes bs)
    (hhdr : BlobHeaderOk bs) (d : alloc.vec.Vec Std.U8)
    (hv : BlobValueOf bs (.CharacteristicsCache d))
    (f1 f2 : ParamSections) (hfr1 : frameParams d.val = .ok f1)
    (hfr2 : frameParams f1.rest = .ok f2)
    (hwl swl : alloc.vec.Vec key_parameter.KeyParameterValue)
    (hdec1 : decode f1.indirect f1.count f1.elements = .Ok hwl)
    (hdec2 : decode f2.indirect f2.count f2.elements = .Ok swl)
    (hks : KeystoreSecurityLevelSpec)
    (sz : Std.Usize) (hsz : core.mem.size_of key_parameter.KeyParameter = ok sz)
    (hpos : 0 < sz.val)
    (hcap : max 4 (2 * (hwl.val.length + swl.val.length)) * sz.val ≤ Std.Isize.max) :
    ∃ params, read_characteristics_file self uid pre al hw sk = ok (.Ok (.Cache params)) ∧
      params.val = (hwl.val.map fun v => mkKeyParameter v hw) ++
        (swl.val.map fun v => mkKeyParameter v 100#i32) := by
  sorry

/-- conditional: if the characteristics file holds a `CharacteristicsCache` value `d` and reading
its first key parameter list fails with the class `c` (`ParamsFail`: a size field cut off, a section
too long, or an error of the decoding of the elements), `read_characteristics_file` returns an
error of class `c`. In the Rust source this path returns before the second list is read.
Hypotheses: those of `read_characteristics_file_absent`, with the bytes `bs` of the file, whose
header is good; the contracts for `decrypt_if_required` and `read_key_parameters`; and the
`context` assumptions for an `anyhow::Error`.
Intent: the code legacy_blob.rs:720-723 (the error of the first list is returned with a context)
and the doc comment of `read_key_parameters` (legacy_blob.rs:517-546, the layout that a corrupted
list breaks). -/
theorem read_characteristics_file_hw_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyCtxLaw root legacy_blob.Blob)
    (decode : List Std.U8 → Nat → List Std.U8 →
      core.result.Result (alloc.vec.Vec key_parameter.KeyParameterValue) anyhow.Error)
    (hrkp : ReadKeyParametersContract decode root detail)
    (hctx'' : AnyCtxLaw root (alloc.vec.Vec key_parameter.KeyParameterValue))
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = .bytes bs)
    (hhdr : BlobHeaderOk bs) (d : alloc.vec.Vec Std.U8)
    (hv : BlobValueOf bs (.CharacteristicsCache d)) (c : ErrRoot)
    (hfail : ParamsFail decode root d.val c) :
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧ root e' = c := by
  sorry

/-- conditional: if the characteristics file holds a `Characteristics` value `d` and reading its key
parameter list fails with the class `c` (`ParamsFail`), `read_characteristics_file` returns an
error of class `c`. Hypotheses: as for `read_characteristics_file_hw_err`, for a `Characteristics`
value.
Intent: the code legacy_blob.rs:730-731 (the error of the list is returned with a context) and the
doc comment legacy_blob.rs:517-546. -/
theorem read_characteristics_file_sw_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyCtxLaw root legacy_blob.Blob)
    (decode : List Std.U8 → Nat → List Std.U8 →
      core.result.Result (alloc.vec.Vec key_parameter.KeyParameterValue) anyhow.Error)
    (hrkp : ReadKeyParametersContract decode root detail)
    (hctx'' : AnyCtxLaw root (alloc.vec.Vec key_parameter.KeyParameterValue))
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = .bytes bs)
    (hhdr : BlobHeaderOk bs) (d : alloc.vec.Vec Std.U8) (hv : BlobValueOf bs (.Characteristics d))
    (c : ErrRoot) (hfail : ParamsFail decode root d.val c) :
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧ root e' = c := by
  sorry

/-- conditional: if the characteristics file is encrypted (`EncryptedCharacteristics iv tag d`), the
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
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyCtxLaw root legacy_blob.Blob)
    (decode : List Std.U8 → Nat → List Std.U8 →
      core.result.Result (alloc.vec.Vec key_parameter.KeyParameterValue) anyhow.Error)
    (hrkp : ReadKeyParametersContract decode root detail)
    (hctx'' : AnyCtxLaw root (alloc.vec.Vec key_parameter.KeyParameterValue))
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = .bytes bs)
    (hhdr : BlobHeaderOk bs) (iv tag d : alloc.vec.Vec Std.U8)
    (hv : BlobValueOf bs (.EncryptedCharacteristics iv tag d))
    (k : alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn))) (hsk : sk = some k)
    (hk : SuperKeyArc k) (z : keystore2_crypto.zvec.ZVec)
    (hdec : superKeyDecrypt k (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref iv)
      (alloc.vec.Vec.deref tag) = ok (.Ok z))
    (s : Slice Std.U8) (hz : zvecSlice z = ok s)
    (c : ErrRoot) (hfail : ParamsFail decode root s.val c) :
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧ root e' = c := by
  sorry

/-- conditional: if the characteristics file holds a `CharacteristicsCache` value `d`, its first key
parameter list is complete (`f1`) and decodes to `hwl`, and reading the second list, from the bytes
after the first, fails with the class `c` (`ParamsFail`), `read_characteristics_file` returns an
error of class `c`. Hypotheses: as for `read_characteristics_file_hw_err`, with the first list, and
the assumption about the `map` adapter of the hardware list, which the translation builds before the
second read.
Intent: the code legacy_blob.rs:730-731 and the doc comment legacy_blob.rs:517-546. -/
theorem read_characteristics_file_cache_sw_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (hctx : AnyCtxLaw root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (henc : EncodeAliasContract)
    (file : List Std.U8 → FileRead) (hrgb : ReadGenericBlobContract pview file root)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (pre al : Str) (tp ta : String)
    (hpre : utf8Bytes tp = pre.val) (hal : utf8Bytes ta = al.val) (hw : SecurityLevel)
    (sk : SuperKey) (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤ Std.Isize.max)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (hdir : DecryptIfRequiredContract root detail walks)
    (hctx' : AnyCtxLaw root legacy_blob.Blob)
    (decode : List Std.U8 → Nat → List Std.U8 →
      core.result.Result (alloc.vec.Vec key_parameter.KeyParameterValue) anyhow.Error)
    (hrkp : ReadKeyParametersContract decode root detail)
    (hctx'' : AnyCtxLaw root (alloc.vec.Vec key_parameter.KeyParameterValue))
    (viewHw : HwMap → List key_parameter.KeyParameter) (hhw : MapHwSpec viewHw)
    (bs : List Std.U8)
    (hfile : file (chrFileBytes (view self.path) user uid pre.val al.val) = .bytes bs)
    (hhdr : BlobHeaderOk bs) (d : alloc.vec.Vec Std.U8)
    (hv : BlobValueOf bs (.CharacteristicsCache d))
    (f1 : ParamSections) (hfr1 : frameParams d.val = .ok f1)
    (hwl : alloc.vec.Vec key_parameter.KeyParameterValue)
    (hdec1 : decode f1.indirect f1.count f1.elements = .Ok hwl)
    (c : ErrRoot) (hfail : ParamsFail decode root f1.rest c) :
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
SecurityLevel::KEYSTORE))`) and the test `test_legacy_blobs` (legacy_blob/tests.rs:177-297: the
parameters of a characteristics file are all at `SecurityLevel::KEYSTORE`). -/
theorem read_characteristics_file_sw_closure (hks : KeystoreSecurityLevelSpec)
    (v : key_parameter.KeyParameterValue) :
    read_characteristics_file.closure_1.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter.call_mut
      () v = ok (mkKeyParameter v 100#i32, ()) := by
  sorry

end Keystore2Verify.LegacyBlob
