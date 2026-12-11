import Keystore2Verify.Proofs.LegacyBlob.ErrorEq
import Keystore2Verify.Proofs.LegacyBlob.BlobValueEq
import Keystore2Verify.Proofs.LegacyBlob.LegacyKeyCharacteristics
import Keystore2Verify.Proofs.LegacyBlob.BlobEq
import Keystore2Verify.Proofs.LegacyBlob.BlobNew
import Keystore2Verify.Proofs.LegacyBlob.BlobGetFlags
import Keystore2Verify.Proofs.LegacyBlob.BlobIsFallback
import Keystore2Verify.Proofs.LegacyBlob.BlobIsEncrypted
import Keystore2Verify.Proofs.LegacyBlob.BlobIsCriticalToDeviceEncryption
import Keystore2Verify.Proofs.LegacyBlob.BlobIsStrongbox
import Keystore2Verify.Proofs.LegacyBlob.BlobValue
import Keystore2Verify.Proofs.LegacyBlob.BlobTakeValue
import Keystore2Verify.Proofs.LegacyBlob.LoaderNew
import Keystore2Verify.Proofs.LegacyBlob.DecodeAlias
import Keystore2Verify.Proofs.LegacyBlob.TagType
import Keystore2Verify.Proofs.LegacyBlob.ReadCharacteristicsFile
import Keystore2Verify.Proofs.LegacyBlob.ReadLegacyKeystoreEntry
import Keystore2Verify.Proofs.LegacyBlob.RemoveLegacyKeystoreEntry
import Keystore2Verify.Proofs.LegacyBlob.ExtractLegacyAlias
import Keystore2Verify.Proofs.LegacyBlob.MakeLegacyKeystoreEntryFilename
import Keystore2Verify.Proofs.LegacyBlob.MakeBlobFilename
import Keystore2Verify.Proofs.LegacyBlob.MakeChrFilename
import Keystore2Verify.Proofs.LegacyBlob.MakeSuperKeyFilename
import Keystore2Verify.Proofs.LegacyBlob.MakeUserPathName
import Keystore2Verify.Proofs.LegacyBlob.IsEmptyUser
import Keystore2Verify.Proofs.LegacyBlob.ListUser
import Keystore2Verify.Proofs.LegacyBlob.WithRetryInterrupted
import Keystore2Verify.Proofs.LegacyBlob.MoveKeystoreFileIfExists
import Keystore2Verify.Proofs.LegacyBlob.RemoveUserDirIfEmpty
import Keystore2Verify.Proofs.LegacyBlob.HasSuperKey
import Keystore2Verify.Proofs.LegacyBlob.LoadSuperKey
import Keystore2Verify.Proofs.LegacyBlob.RemoveSuperKey


namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

section ErrorEq
open legacy_blob.Error.Insts renaming CoreCmpPartialEqError.eq → errorEq

recall legacy_blob_error_eq (a b : legacy_blob.Error) :
    errorEq a b = ok (decide (errorIndex a = errorIndex b))

end ErrorEq

section BlobValueEq
open legacy_blob.BlobValue.Insts renaming CoreCmpPartialEqBlobValue.eq → blobValueEq
open keystore2_crypto.zvec.ZVec.Insts renaming CoreCmpPartialEqZVec.eq → zvecEq

recall blob_value_eq_variant_ne (a b : legacy_blob.BlobValue)
    (h : blobValueIndex a ≠ blobValueIndex b) : blobValueEq a b = ok false

recall blob_value_eq_generic (a b : alloc.vec.Vec Std.U8) :
    blobValueEq (.Generic a) (.Generic b) = ok (decide (a.val = b.val))

recall blob_value_eq_characteristics (a b : alloc.vec.Vec Std.U8) :
    blobValueEq (.Characteristics a) (.Characteristics b) = ok (decide (a.val = b.val))

recall blob_value_eq_characteristics_cache (a b : alloc.vec.Vec Std.U8) :
    blobValueEq (.CharacteristicsCache a) (.CharacteristicsCache b) =
      ok (decide (a.val = b.val))

recall blob_value_eq_encrypted_characteristics
    (iv tag data iv' tag' data' : alloc.vec.Vec Std.U8) :
    blobValueEq (.EncryptedCharacteristics iv tag data) (.EncryptedCharacteristics iv' tag' data') =
      ok (decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val))

recall blob_value_eq_pw_encrypted (iv tag data salt iv' tag' data' salt' : alloc.vec.Vec Std.U8)
    (n n' : Std.Usize) :
    blobValueEq (.PwEncrypted iv tag data salt n) (.PwEncrypted iv' tag' data' salt' n') =
      ok (decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val ∧
        salt.val = salt'.val ∧ n.val = n'.val))

recall blob_value_eq_encrypted (iv tag data iv' tag' data' : alloc.vec.Vec Std.U8) :
    blobValueEq (.Encrypted iv tag data) (.Encrypted iv' tag' data') =
      ok (decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val))

recall blob_value_eq_encrypted_generic (iv tag data iv' tag' data' : alloc.vec.Vec Std.U8) :
    blobValueEq (.EncryptedGeneric iv tag data) (.EncryptedGeneric iv' tag' data') =
      ok (decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val))

recall blob_value_eq_decrypted (a b : keystore2_crypto.zvec.ZVec) :
    blobValueEq (.Decrypted a) (.Decrypted b) = zvecEq a b

recall blob_value_eq_decrypted_content {α : Type} (view : keystore2_crypto.zvec.ZVec → α)
    (h : ZVecEqSpec view) (a b : keystore2_crypto.zvec.ZVec) :
    ∃ r, blobValueEq (.Decrypted a) (.Decrypted b) = ok r ∧ (r = true ↔ view a = view b)

end BlobValueEq

section LegacyKeyCharacteristics
open legacy_blob.LegacyKeyCharacteristics.Insts
open alloc.vec.CloneVec renaming clone → vecClone
open alloc.vec.partial_eq.PartialEqVec renaming eq → vecEq
open alloc.vec.Vec.Insts.CoreCmpOrd renaming cmp → vecCmp
open CoreCloneClone renaming clone → lkcClone
open CoreCmpPartialEqLegacyKeyCharacteristics renaming eq → lkcEq
open CoreCmpOrd renaming cmp → lkcCmp
open CoreCmpPartialOrdLegacyKeyCharacteristics renaming partial_cmp → lkcPartialCmp
open key_parameter.KeyParameter.Insts renaming CoreCloneClone.clone → kpClone
open key_parameter.KeyParameter.Insts renaming CoreCloneClone → kpCloneInst
open key_parameter.KeyParameter.Insts renaming CoreCmpOrd → kpOrdInst
open key_parameter.KeyParameter.Insts renaming CoreCmpPartialEqKeyParameter → kpEqInst

recall lkc_clone_cache (v : alloc.vec.Vec key_parameter.KeyParameter)
    (r : legacy_blob.LegacyKeyCharacteristics) :
    lkcClone (.Cache v) = ok r ↔ ∃ v', vecClone kpCloneInst v = ok v' ∧
      r = .Cache v'

recall lkc_clone_file (v : alloc.vec.Vec key_parameter.KeyParameter)
    (r : legacy_blob.LegacyKeyCharacteristics) :
    lkcClone (.File v) = ok r ↔ ∃ v', vecClone kpCloneInst v = ok v' ∧
      r = .File v'

recall lkc_clone_eq (hkp : ∀ x, kpClone x = ok x) (x : legacy_blob.LegacyKeyCharacteristics) :
    lkcClone x = ok x

recall lkc_eq_variant_ne (a b : legacy_blob.LegacyKeyCharacteristics)
    (h : characteristicsIndex a ≠ characteristicsIndex b) : lkcEq a b = ok false

recall lkc_eq_cache (a b : alloc.vec.Vec key_parameter.KeyParameter) :
    lkcEq (.Cache a) (.Cache b) =
      vecEq kpEqInst a b

recall lkc_eq_file (a b : alloc.vec.Vec key_parameter.KeyParameter) :
    lkcEq (.File a) (.File b) =
      vecEq kpEqInst a b

recall lkc_cmp_cache_file (a b : alloc.vec.Vec key_parameter.KeyParameter) :
    lkcCmp (.Cache a) (.File b) = ok Ordering.lt

recall lkc_cmp_file_cache (a b : alloc.vec.Vec key_parameter.KeyParameter) :
    lkcCmp (.File a) (.Cache b) = ok Ordering.gt

recall lkc_cmp_cache (a b : alloc.vec.Vec key_parameter.KeyParameter) :
    lkcCmp (.Cache a) (.Cache b) =
      vecCmp alloc.alloc.Global kpOrdInst a b

recall lkc_cmp_file (a b : alloc.vec.Vec key_parameter.KeyParameter) :
    lkcCmp (.File a) (.File b) =
      vecCmp alloc.alloc.Global kpOrdInst a b

recall lkc_partial_cmp (a b : legacy_blob.LegacyKeyCharacteristics)
    (r : Option Ordering) :
    lkcPartialCmp a b = ok r ↔ ∃ o, lkcCmp a b = ok o ∧ r = some o

recall lkc_eq_content
    (hkp : ∀ x y, ∃ r, kpEqInst.eq x y = ok r ∧ (r = true ↔ x = y))
    (a b : legacy_blob.LegacyKeyCharacteristics)
    (h : characteristicsIndex a = characteristicsIndex b) :
    ∃ r, lkcEq a b = ok r ∧ (r = true ↔ lkcList a = lkcList b)

recall lkc_cmp_order
    (c : key_parameter.KeyParameter → key_parameter.KeyParameter → Ordering)
    (hc : ∀ x y, kpOrdInst.cmp x y = ok (c x y)) (hv : VecCmpSpec c)
    (a b : legacy_blob.LegacyKeyCharacteristics) :
    lkcCmp a b = ok (lkcOrder c a b)

recall lkc_partial_cmp_order
    (c : key_parameter.KeyParameter → key_parameter.KeyParameter → Ordering)
    (hc : ∀ x y, kpOrdInst.cmp x y = ok (c x y)) (hv : VecCmpSpec c)
    (a b : legacy_blob.LegacyKeyCharacteristics) :
    lkcPartialCmp a b = ok (some (lkcOrder c a b))

end LegacyKeyCharacteristics

section BlobEq
open legacy_blob.Blob.Insts renaming CoreCmpPartialEqBlob.eq → blobEq
open legacy_blob.BlobValue.Insts renaming CoreCmpPartialEqBlobValue.eq → blobValueEq

recall blob_eq_flags_ne (a b : legacy_blob.Blob) (h : a.flags ≠ b.flags) :
    blobEq a b = ok false

recall blob_eq_flags_eq (a b : legacy_blob.Blob) (h : a.flags = b.flags) :
    blobEq a b = blobValueEq a.value b.value

end BlobEq

section BlobNew

recall blob_new (flags : Std.U8) (value : legacy_blob.BlobValue) :
    legacy_blob.Blob.new flags value = ok { flags := flags, value := value }

end BlobNew

section BlobGetFlags

recall blob_get_flags (b : legacy_blob.Blob) : legacy_blob.Blob.get_flags b = ok b.flags

end BlobGetFlags

section BlobIsFallback

recall blob_is_fallback (b : legacy_blob.Blob) :
    legacy_blob.Blob.is_fallback b = ok (flagSet b 1)

end BlobIsFallback

section BlobIsEncrypted

recall blob_is_encrypted (b : legacy_blob.Blob) :
    legacy_blob.Blob.is_encrypted b = ok (flagSet b 2 || flagSet b 0)

end BlobIsEncrypted

section BlobIsCriticalToDeviceEncryption

recall blob_is_critical_to_device_encryption (b : legacy_blob.Blob) :
    legacy_blob.Blob.is_critical_to_device_encryption b = ok (flagSet b 3)

end BlobIsCriticalToDeviceEncryption

section BlobIsStrongbox

recall blob_is_strongbox (b : legacy_blob.Blob) :
    legacy_blob.Blob.is_strongbox b = ok (flagSet b 4)

end BlobIsStrongbox

section BlobValue
open legacy_blob.Blob.impl renaming value → implValue

recall blob_value (b : legacy_blob.Blob) : implValue b = ok b.value

end BlobValue

section BlobTakeValue

recall blob_take_value (b : legacy_blob.Blob) : legacy_blob.Blob.take_value b = ok b.value

end BlobTakeValue

section LoaderNew
open legacy_blob.LegacyBlobLoader
open std.path.Path.Insts.AllocBorrowToOwnedPathBuf renaming to_owned → pathToOwned

recall legacy_blob_loader_new_ok (path : std.path.Path)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hown : PathToOwnedSpec pview view) :
    ∃ pb, legacy_blob.LegacyBlobLoader.new path = ok { path := pb } ∧ view pb = pview path

end LoaderNew

section DecodeAlias
open legacy_blob.LegacyBlobLoader

recall decode_alias_bad_encoding (root : anyhow.Error → ErrRoot)
    (view : StrBytesIter → List Std.U8)
    (hbytes : StrBytesSpec view) (hnext : BytesNextSpec view) (hmsg : MessageSpecs)
    (hctx : LegacyErrCtxSpec root String)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdet : LegacyErrDetailCtxSpec detail String) (nm : Str)
    (hbad : decodeNat none (nm.val.map (·.val)) [] = none) :
    ∃ e, decode_alias nm = ok (.Err e) ∧ root e = ErrRoot.other ∧
      detail e = .legacy legacy_blob.Error.BadEncoding

recall decode_alias_ok (root : anyhow.Error → ErrRoot)
    (view : StrBytesIter → List Std.U8)
    (hbytes : StrBytesSpec view) (hnext : BytesNextSpec view) (hutf : StringFromUtf8Spec)
    (hmsg : MessageSpecs) (hctx : Utf8ErrCtxSpec root String) (nm : Str) (acc : List Nat)
    (hdec : decodeNat none (nm.val.map (·.val)) [] = some acc)
    (hvalid : ∃ s, (utf8Bytes s).map (·.val) = acc) :
    ∃ s, decode_alias nm = ok (.Ok s) ∧ (utf8Bytes s).map (·.val) = acc

recall decode_alias_invalid_utf8 (root : anyhow.Error → ErrRoot)
    (view : StrBytesIter → List Std.U8)
    (hbytes : StrBytesSpec view) (hnext : BytesNextSpec view) (hutf : StringFromUtf8Spec)
    (hmsg : MessageSpecs) (hctx : Utf8ErrCtxSpec root String)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (hdet : Utf8ErrDetailCtxSpec detail String)
    (nm : Str) (acc : List Nat)
    (hdec : decodeNat none (nm.val.map (·.val)) [] = some acc)
    (hvalid : ¬ ∃ s, (utf8Bytes s).map (·.val) = acc) :
    ∃ e, decode_alias nm = ok (.Err e) ∧ root e = ErrRoot.other ∧
      ∃ u, detail e = .utf8 u

recall decode_alias_encoded (root : anyhow.Error → ErrRoot)
    (view : StrBytesIter → List Std.U8)
    (hbytes : StrBytesSpec view) (hnext : BytesNextSpec view) (hutf : StringFromUtf8Spec)
    (hmsg : MessageSpecs) (hctx : Utf8ErrCtxSpec root String) (a : String) (nm : Str)
    (hnm : nm.val = encodeAlias (utf8Bytes a)) (hlen : 2 * nm.val.length ≤ Std.Isize.max) :
    decode_alias nm = ok (.Ok a)

end DecodeAlias

section TagType
open legacy_blob.LegacyBlobLoader
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

recall legacy_blob_tag_type
    (tag : Tag.Tag) :
    ∃ r, tag_type tag = ok r ∧ r.bv = tag.bv &&& 4278190080#32

end TagType

section ReadCharacteristicsFile
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open legacy_blob.LegacyBlobLoader
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
open android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel

recall read_characteristics_file_absent (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
      v.val = []

recall read_characteristics_file_read_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
      root e' = ErrRoot.other

recall read_characteristics_file_corrupted (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
      root e' = ErrRoot.ks (error.Error.Rc 8#i32)

recall read_characteristics_file_locked (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
      root e' = ErrRoot.other ∧ detail e' = .legacy legacy_blob.Error.LockedComponent

recall read_characteristics_file_decrypt_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
      root e' = root x

recall read_characteristics_file_wrong_type (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
      root e' = ErrRoot.ks (error.Error.Rc 8#i32)

recall read_characteristics_file_km_plain (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
      root e' = ErrRoot.ks (error.Error.Rc 8#i32)

recall read_characteristics_file_decrypted_wrong_type (root : anyhow.Error → ErrRoot)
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
      root e' = ErrRoot.ks (error.Error.Rc 8#i32)

recall read_characteristics_file_file (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
      params.val = vals.map fun v => mkKeyParameter v 100#i32

recall read_characteristics_file_encrypted (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
      params.val = vals.map fun v => mkKeyParameter v 100#i32

recall read_characteristics_file_cache (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
        (swl.map fun v => mkKeyParameter v 100#i32)

recall read_characteristics_file_hw_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧ root e' = c

recall read_characteristics_file_sw_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧ root e' = c

recall read_characteristics_file_encrypted_sw_err (root : anyhow.Error → ErrRoot)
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
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧ root e' = c

recall read_characteristics_file_cache_sw_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
    ∃ e', read_characteristics_file self uid pre al hw sk = ok (.Err e') ∧ root e' = c

recall read_characteristics_file_hw_closure (sl : SecLevel) (v : key_parameter.KeyParameterValue) :
    read_characteristics_file.closure.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter.call_mut
      sl v = ok (mkKeyParameter v sl, sl)

recall read_characteristics_file_sw_closure (hks : KeystoreSecurityLevelSpec)
    (v : key_parameter.KeyParameterValue) :
    read_characteristics_file.closure_1.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter.call_mut
      () v = ok (mkKeyParameter v 100#i32, ())

end ReadCharacteristicsFile

section ReadLegacyKeystoreEntry
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open legacy_blob.LegacyBlobLoader
open core.ops.function
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
open read_legacy_keystore_entry.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleBlobOptionVecU8 → entryClosureInst

recall read_legacy_keystore_entry_prefixed {F : Type} (inst : DecryptFn F)
    (drops : F → Prop) (hlog : LogSpecs) (hik : IsKeystoreAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : F)
    (hdrop : drops decrypt) (hpre : hasKnownPrefix al.val = true) :
    read_legacy_keystore_entry inst self uid al decrypt = ok (.Ok none)

recall read_legacy_keystore_entry_absent (inst : DecryptFn utils.AppUid)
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
    read_legacy_keystore_entry inst self uid al decrypt = ok (.Ok none)

recall read_legacy_keystore_entry_generic (inst : DecryptFn utils.AppUid)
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
    read_legacy_keystore_entry inst self uid al decrypt = ok (.Ok (some d))

recall read_legacy_keystore_entry_encrypted (inst : DecryptFn utils.AppUid)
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
      v.val = s.val

recall read_legacy_keystore_entry_decrypted (inst : DecryptFn utils.AppUid)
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
    read_legacy_keystore_entry inst self uid al decrypt = ok (.Ok none)

recall read_legacy_keystore_entry_decrypt_err (inst : DecryptFn utils.AppUid)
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
      root e' = root x ∧ detail e' = detail x

recall read_legacy_keystore_entry_no_super_key (inst : DecryptFn utils.AppUid)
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
      root e' = ErrRoot.other ∧ detail e' = .legacyKeystore (some 4#i32)

recall read_legacy_keystore_entry_decrypt_fails (inst : DecryptFn utils.AppUid)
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
    read_legacy_keystore_entry inst self uid al decrypt = fail er

recall read_legacy_keystore_entry_other (inst : DecryptFn utils.AppUid)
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
    read_legacy_keystore_entry inst self uid al decrypt = ok (.Ok none)

recall read_legacy_keystore_entry_err (inst : DecryptFn utils.AppUid)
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
      root e' = ErrRoot.other

recall read_legacy_keystore_entry_corrupted (inst : DecryptFn utils.AppUid)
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
      root e' = ErrRoot.ks (error.Error.Rc 8#i32)

recall read_legacy_keystore_entry_closure_generic {F : Type} (inst : DecryptFn F)
    (b : legacy_blob.Blob) (d : alloc.vec.Vec Std.U8) (hv : b.value = .Generic d) :
    (entryClosureInst inst).call_once () b = ok (some d)

recall read_legacy_keystore_entry_closure_other {F : Type} (inst : DecryptFn F)
    (hlog : LogSpecs) (b : legacy_blob.Blob) (hv : ∀ d, b.value ≠ .Generic d) :
    (entryClosureInst inst).call_once () b = ok none

end ReadLegacyKeystoreEntry

section RemoveLegacyKeystoreEntry
open legacy_blob.LegacyBlobLoader

recall remove_legacy_keystore_entry_prefixed (hlog : LogSpecs) (hik : IsKeystoreAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (hpre : hasKnownPrefix al.val = true) :
    remove_legacy_keystore_entry self uid al = ok (.Ok false)

recall remove_legacy_keystore_entry_removed (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (walks : anyhow.Error → Prop) (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Unit)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (hpre : hasKnownPrefix al.val = false) (user : utils.AndroidUserId)
    (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (r : Unit)
    (hrm : ∀ q, pview q = entryFileBytes (view self.path) user uid al.val →
      removeFileCall q = ok (.Ok r))
    (hdir : remove_user_dir_if_empty self user = ok (.Ok ())) :
    remove_legacy_keystore_entry self uid al = ok (.Ok true)

recall remove_legacy_keystore_entry_dir_err (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (walks : anyhow.Error → Prop) (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Unit)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (hpre : hasKnownPrefix al.val = false) (user : utils.AndroidUserId)
    (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (r : Unit)
    (hrm : ∀ q, pview q = entryFileBytes (view self.path) user uid al.val →
      removeFileCall q = ok (.Ok r))
    (e : anyhow.Error) (hwalk : walks e) (hdir : remove_user_dir_if_empty self user = ok (.Err e)) :
    ∃ e', remove_legacy_keystore_entry self uid al = ok (.Err e') ∧ root e' = root e

recall remove_legacy_keystore_entry_not_found (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (hpre : hasKnownPrefix al.val = false) (user : utils.AndroidUserId)
    (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (e : IoError)
    (hrm : ∀ q, pview q = entryFileBytes (view self.path) user uid al.val →
      removeFileCall q = ok (.Err e))
    (hk : ioErrorKind e = ok ioNotFound) :
    remove_legacy_keystore_entry self uid al = ok (.Ok false)

recall remove_legacy_keystore_entry_io_err (root : anyhow.Error → ErrRoot)
    (hmsg : MessageSpecs) (rootIo : IoError → ErrRoot)
    (hctx : IoErrCtxSpec rootIo root Bool)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (hpre : hasKnownPrefix al.val = false) (user : utils.AndroidUserId)
    (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (e : IoError)
    (hrm : ∀ q, pview q = entryFileBytes (view self.path) user uid al.val →
      removeFileCall q = ok (.Err e))
    (k : IoErrorKind) (hk : ioErrorKind e = ok k) (hne : k ≠ ioNotFound) (hni : k ≠ ioInterrupted)
    (hroot : ExternalsMore.IoRootSpec rootIo) :
    ∃ e', remove_legacy_keystore_entry self uid al = ok (.Err e') ∧
      root e' = ErrRoot.other

end RemoveLegacyKeystoreEntry

section ExtractLegacyAlias
open legacy_blob.LegacyBlobLoader

recall extract_legacy_alias_prefixed (hik : IsKeystoreAliasContract) (enc : Str)
    (hpre : hasKnownPrefix enc.val = true) :
    extract_legacy_alias enc = ok none

recall extract_legacy_alias_decoded (hik : IsKeystoreAliasContract) (enc : Str) (a : String)
    (hpre : hasKnownPrefix enc.val = false) (hdec : decode_alias enc = ok (.Ok a)) :
    extract_legacy_alias enc = ok (some a)

recall extract_legacy_alias_undecodable (hik : IsKeystoreAliasContract) (enc : Str)
    (e : anyhow.Error) (hpre : hasKnownPrefix enc.val = false)
    (hdec : decode_alias enc = ok (.Err e)) :
    extract_legacy_alias enc = ok none

end ExtractLegacyAlias

section MakeLegacyKeystoreEntryFilename
open legacy_blob.LegacyBlobLoader

recall make_legacy_keystore_entry_filename_prefixed (hlog : LogSpecs)
    (hik : IsKeystoreAliasContract) (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (al : Str) (hpre : hasKnownPrefix al.val = true) :
    make_legacy_keystore_entry_filename self uid al = ok none

recall make_legacy_keystore_entry_filename_path (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (hpre : hasKnownPrefix al.val = false) (user : utils.AndroidUserId)
    (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max) :
    ∃ p, make_legacy_keystore_entry_filename self uid al = ok (some p) ∧
      view p = entryFileBytes (view self.path) user uid al.val

end MakeLegacyKeystoreEntryFilename

section MakeBlobFilename
open legacy_blob.LegacyBlobLoader

recall make_blob_filename_ok (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (henc : EncodeAliasContract) (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (al pre : Str) (ta tp : String) (hal : utf8Bytes ta = al.val) (hpre : utf8Bytes tp = pre.val)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (blobFileBytes (view self.path) user uid pre.val al.val).length ≤
      Std.Isize.max) :
    ∃ p, make_blob_filename self uid al pre = ok p ∧
      view p = blobFileBytes (view self.path) user uid pre.val al.val

end MakeBlobFilename

section MakeChrFilename
open legacy_blob.LegacyBlobLoader

recall make_chr_filename_ok (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (henc : EncodeAliasContract) (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (al pre : Str) (ta tp : String) (hal : utf8Bytes ta = al.val) (hpre : utf8Bytes tp = pre.val)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤
      Std.Isize.max) :
    ∃ p, make_chr_filename self uid al pre = ok p ∧
      view p = chrFileBytes (view self.path) user uid pre.val al.val

end MakeChrFilename

section MakeSuperKeyFilename
open legacy_blob.LegacyBlobLoader

recall make_super_key_filename_ok (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max) :
    ∃ p, make_super_key_filename self user = ok p ∧
      view p = superKeyFileBytes (view self.path) user

end MakeSuperKeyFilename

section MakeUserPathName
open legacy_blob.LegacyBlobLoader

recall make_user_path_name_ok (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max) :
    ∃ p, make_user_path_name self user = ok p ∧ view p = userDirBytes (view self.path) user

end MakeUserPathName

section IsEmptyUser
open legacy_blob.LegacyBlobLoader
open std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError renaming
  next → readDirNextFn
open std.path.Path renaming is_dir → pathIsDir

recall is_empty_user_not_dir (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (hdir : ∀ p, pview p = userDirBytes (view self.path) user → pathIsDir p = ok false) :
    is_empty_user self user = ok (.Ok true)

recall is_empty_user_dir (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (rootIo : IoError → ErrRoot) (hctx : IoErrCtxSpec rootIo root std.fs.ReadDir)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (hdir : ∀ p, pview p = userDirBytes (view self.path) user → pathIsDir p = ok true)
    (dir : std.fs.ReadDir)
    (hrd : ∀ p, pview p = userDirBytes (view self.path) user → pathReadDirCall p = ok (.Ok dir))
    (o : Option (core.result.Result std.fs.DirEntry IoError)) (dir' : std.fs.ReadDir)
    (hn : readDirNextFn dir = ok (o, dir')) (dropsDir : std.fs.ReadDir → Prop)
    (hdrop : dropsDir dir') :
    is_empty_user self user = ok (.Ok o.isNone)

recall is_empty_user_read_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (rootIo : IoError → ErrRoot) (hctx : IoErrCtxSpec rootIo root std.fs.ReadDir)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (hdir : ∀ p, pview p = userDirBytes (view self.path) user → pathIsDir p = ok true)
    (e : IoError)
    (hrd : ∀ p, pview p = userDirBytes (view self.path) user → pathReadDirCall p = ok (.Err e))
    (k : IoErrorKind) (hk : ioErrorKind e = ok k) (hni : k ≠ ioInterrupted)
    (hroot : ExternalsMore.IoRootSpec rootIo) :
    ∃ e', is_empty_user self user = ok (.Err e') ∧ root e' = ErrRoot.other

end IsEmptyUser

section ListUser
open legacy_blob.LegacyBlobLoader
open std.fs.ReadDir.Insts renaming
  CoreIterTraitsIteratorIteratorResultDirEntryError.next → readDirNext

recall list_user_ok (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (rootIo : IoError → ErrRoot)
    (hctx : IoErrCtxSpec rootIo root std.fs.DirEntry) (hts : StrToStringSpec)
    (osBytes : std.ffi.os_str.OsStr → List Std.U8)
    (hto : OsStrToStrSpec osBytes)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (dir : std.fs.ReadDir)
    (hr : ∀ q, pview q = userDirBytes (view self.path) user → readDirCall q = ok (.Ok dir))
    (entries : List std.fs.DirEntry) (dirLast dirEnd : std.fs.ReadDir)
    (hrun : NextPrefix readDirNext dir (entries.map okEntry) dirLast)
    (hlast : readDirNext dirLast = ok (none, dirEnd))
    (dropsDir : std.fs.ReadDir → Prop) (hdrop : dropsDir dirEnd)
    (nm : std.fs.DirEntry → Option Str) (hnm : ∀ d ∈ entries, FileNameIs d (nm d))
    (sz : Std.Usize) (hsz : core.mem.size_of String = ok sz) (hpos : 0 < sz.val)
    (hcap : max 4 (2 * (entries.filterMap nm).length) * sz.val ≤ Std.Isize.max) :
    ∃ v, list_user self user = ok (.Ok v) ∧
      v.val.map utf8Bytes = (entries.filterMap nm).map (·.val)

recall list_user_entry_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (rootIo : IoError → ErrRoot)
    (hctx : IoErrCtxSpec rootIo root std.fs.DirEntry) (hts : StrToStringSpec)
    (osBytes : std.ffi.os_str.OsStr → List Std.U8)
    (hto : OsStrToStrSpec osBytes)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (dir : std.fs.ReadDir)
    (hr : ∀ q, pview q = userDirBytes (view self.path) user → readDirCall q = ok (.Ok dir))
    (pre : List std.fs.DirEntry) (dir1 dir2 : std.fs.ReadDir) (e : IoError)
    (hpre : NextPrefix readDirNext dir (pre.map okEntry) dir1)
    (hn : readDirNext dir1 = ok (some (.Err e), dir2))
    (dropsDir : std.fs.ReadDir → Prop) (hdrop : dropsDir dir2)
    (hnm : ∀ d ∈ pre, ∃ o, FileNameIs d o)
    (sz : Std.Usize) (hsz : core.mem.size_of String = ok sz) (hpos : 0 < sz.val)
    (hcap : max 4 (2 * pre.length) * sz.val ≤ Std.Isize.max)
    (hroot : ExternalsMore.IoRootSpec rootIo) :
    ∃ e', list_user self user = ok (.Err e') ∧ root e' = ErrRoot.other

recall list_user_not_found (hdef : VecStringDefaultSpec)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max) (e : IoError)
    (hr : ∀ q, pview q = userDirBytes (view self.path) user → readDirCall q = ok (.Err e))
    (hk : ioErrorKind e = ok ioNotFound) :
    ∃ v, list_user self user = ok (.Ok v) ∧ v.val = []

recall list_user_open_err (root : anyhow.Error → ErrRoot) (hfmt : AllocFmtFormatSpec)
    (rootIo : IoError → ErrRoot)
    (hctx : IoErrCtxSpec rootIo root (alloc.vec.Vec String))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max) (e : IoError)
    (hr : ∀ q, pview q = userDirBytes (view self.path) user → readDirCall q = ok (.Err e))
    (k : IoErrorKind) (hk : ioErrorKind e = ok k)
    (hne : k ≠ ioNotFound) (hni : k ≠ ioInterrupted)
    (hroot : ExternalsMore.IoRootSpec rootIo) :
    ∃ e', list_user self user = ok (.Err e') ∧ root e' = ErrRoot.other

end ListUser

section WithRetryInterrupted
open legacy_blob.LegacyBlobLoader

recall with_retry_interrupted_ok {F T : Type}
    (inst : RetryFn F T) (hds : ExternalsMore.DropSafe F)
    (f : F) (v : T) (h : inst.call f () = ok (.Ok v)) :
    with_retry_interrupted inst f = ok (.Ok v)

recall with_retry_interrupted_err {F T : Type}
    (inst : RetryFn F T) (hds : ExternalsMore.DropSafe F)
    (f : F) (e : IoError) (k : IoErrorKind)
    (h : inst.call f () = ok (.Err e)) (hk : ioErrorKind e = ok k)
    (hne : k ≠ ioInterrupted) :
    with_retry_interrupted inst f = ok (.Err e)

end WithRetryInterrupted

section MoveKeystoreFileIfExists
open legacy_blob.LegacyBlobLoader
open core.ops.function renaming Fn → functionFn

recall move_keystore_file_if_exists_ok (root : anyhow.Error → ErrRoot)
    (hmsg : MessageSpecs) (rootIo : IoError → ErrRoot)
    (hctx : IoErrCtxSpec rootIo root Unit)
    (inst : functionFn legacy_blob.LegacyBlobLoader (utils.AppUid × Str × Str) std.path.PathBuf)
    (hmk : MakeFilenameClosure inst)
    (src_uid dest_uid : utils.AppUid) (src_alias dest_alias pre : Str)
    (l : legacy_blob.LegacyBlobLoader) (src dest : std.path.PathBuf)
    (hsrc : inst.call l (src_uid, src_alias, pre) = ok src)
    (hdest : inst.call l (dest_uid, dest_alias, pre) = ok dest)
    (hr : renameCall src dest = ok (.Ok ())) :
    move_keystore_file_if_exists inst src_uid dest_uid src_alias dest_alias pre l =
      ok (.Ok ())

recall move_keystore_file_if_exists_not_found (root : anyhow.Error → ErrRoot)
    (hmsg : MessageSpecs) (rootIo : IoError → ErrRoot) (hctx : IoErrCtxSpec rootIo root Unit)
    (hroot : ExternalsMore.IoRootSpec rootIo) (hkeq : IoKindEqSpec)
    (inst : functionFn legacy_blob.LegacyBlobLoader (utils.AppUid × Str × Str) std.path.PathBuf)
    (hmk : MakeFilenameClosure inst)
    (src_uid dest_uid : utils.AppUid) (src_alias dest_alias pre : Str)
    (l : legacy_blob.LegacyBlobLoader) (src dest : std.path.PathBuf)
    (hsrc : inst.call l (src_uid, src_alias, pre) = ok src)
    (hdest : inst.call l (dest_uid, dest_alias, pre) = ok dest)
    (e : IoError) (hr : renameCall src dest = ok (.Err e))
    (hk : ioErrorKind e = ok ioNotFound) (present : Bool)
    (hsource : sourcePresentAtRename src dest e = present) :
    let moved := move_keystore_file_if_exists inst src_uid dest_uid src_alias dest_alias pre l
    match present with
    | false => moved = ok (.Ok ())
    | true => ∃ (msg : String) (wrapped : anyhow.Error),
        core.result.Result.Insts.AnyhowContext.context (T := Unit)
          (anyhow.context.ext.StdError.Blanket core.io.error.Error.Insts.CoreErrorError)
          alloc.string.String.Insts.CoreFmtDisplay (.Err e) msg = ok (.Err wrapped) ∧
        moved = ok (.Err wrapped) ∧ root wrapped = ErrRoot.other

recall move_keystore_file_if_exists_err (root : anyhow.Error → ErrRoot)
    (hmsg : MessageSpecs) (rootIo : IoError → ErrRoot)
    (hctx : IoErrCtxSpec rootIo root Unit) (hkeq : IoKindEqSpec)
    (inst : functionFn legacy_blob.LegacyBlobLoader (utils.AppUid × Str × Str) std.path.PathBuf)
    (hmk : MakeFilenameClosure inst)
    (src_uid dest_uid : utils.AppUid) (src_alias dest_alias pre : Str)
    (l : legacy_blob.LegacyBlobLoader) (src dest : std.path.PathBuf)
    (hsrc : inst.call l (src_uid, src_alias, pre) = ok src)
    (hdest : inst.call l (dest_uid, dest_alias, pre) = ok dest)
    (e : IoError) (hr : renameCall src dest = ok (.Err e))
    (k : IoErrorKind) (hk : ioErrorKind e = ok k) (hne : k ≠ ioNotFound)
    (hni : k ≠ ioInterrupted)
    (hroot : ExternalsMore.IoRootSpec rootIo) :
    ∃ e', move_keystore_file_if_exists inst src_uid dest_uid src_alias dest_alias pre l =
      ok (.Err e') ∧ root e' = ErrRoot.other

end MoveKeystoreFileIfExists

section RemoveUserDirIfEmpty
open legacy_blob.LegacyBlobLoader
open std.path.PathBuf renaming as_path → pathBufAsPath

recall remove_user_dir_if_empty_empty (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Bool) (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader)
    (user : utils.AndroidUserId) (his : is_empty_user self user = ok (.Ok true))
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (hr : ∀ q, pview q = userDirBytes (view self.path) user → CallReturns (removeDirCall q)) :
    remove_user_dir_if_empty self user = ok (.Ok ())

recall remove_user_dir_if_empty_not_empty (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Bool) (self : legacy_blob.LegacyBlobLoader)
    (user : utils.AndroidUserId) (his : is_empty_user self user = ok (.Ok false)) :
    remove_user_dir_if_empty self user = ok (.Ok ())

recall remove_user_dir_if_empty_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Bool) (self : legacy_blob.LegacyBlobLoader)
    (user : utils.AndroidUserId) (e : anyhow.Error)
    (hwalk : walks e) (his : is_empty_user self user = ok (.Err e)) :
    ∃ e', remove_user_dir_if_empty self user = ok (.Err e') ∧ root e' = root e

end RemoveUserDirIfEmpty

section HasSuperKey
open legacy_blob.LegacyBlobLoader
open std.path.Path renaming is_file → pathIsFile

recall has_super_key_ok (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId) (b : Bool)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hf : ∀ p, pview p = superKeyFileBytes (view self.path) user → pathIsFile p = ok b) :
    has_super_key self user = ok b

end HasSuperKey

section LoadSuperKey
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open legacy_blob.LegacyBlobLoader
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
open Aeneas.Std.alloc.vec.Vec renaming deref → vecDeref
open keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error renaming try_from → tryFromVec

recall load_super_key_absent (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64) (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hfile : file (superKeyFileBytes (view self.path) user) = some .absent) :
    load_super_key self user pw = ok (.Ok none)

recall load_super_key_read_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
    ∃ e', load_super_key self user pw = ok (.Err e') ∧ root e' = ErrRoot.other

recall load_super_key_corrupted (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
      root e' = ErrRoot.ks (error.Error.Rc 8#i32)

recall load_super_key_decrypted (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
        s.val.length = data.val.length

recall load_super_key_derive_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
      ∃ ze, e = .ZVec ze

recall load_super_key_decrypt_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
        ∃ ze, e = .ZVec ze)

recall load_super_key_unencrypted (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
      ∃ s, zvecSlice z = ok s ∧ s.val = blobPayload bs

recall load_super_key_try_from_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
    ∃ e', load_super_key self user pw = ok (.Err e') ∧ root e' = ErrRoot.other

recall load_super_key_wrong_type (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
      root e' = ErrRoot.ks (error.Error.Rc 8#i32)

end LoadSuperKey

section RemoveSuperKey
open legacy_blob.LegacyBlobLoader

recall remove_super_key_empty (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hr1 : ∀ q, pview q = superKeyFileBytes (view self.path) user →
      CallReturns (removeFileCall q))
    (his : is_empty_user self user = ok (.Ok true))
    (hr2 : ∀ q, pview q = userDirBytes (view self.path) user → CallReturns (removeDirCall q)) :
    remove_super_key self user = ok ()

recall remove_super_key_not_empty (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hr1 : ∀ q, pview q = superKeyFileBytes (view self.path) user →
      CallReturns (removeFileCall q))
    (his : is_empty_user self user = ok (.Ok false)) :
    remove_super_key self user = ok ()

recall remove_super_key_empty_err (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId) (e : anyhow.Error)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hr1 : ∀ q, pview q = superKeyFileBytes (view self.path) user →
      CallReturns (removeFileCall q))
    (his : is_empty_user self user = ok (.Err e)) :
    remove_super_key self user = ok ()

end RemoveSuperKey

end Keystore2Verify.LegacyBlob
