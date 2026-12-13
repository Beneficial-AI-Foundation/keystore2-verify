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


namespace keystore2.legacy_blob.Error.Insts.CoreCmpPartialEqError
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall eq_spec (self other : legacy_blob.Error) :
    eq self other ⦃ (result : Bool) =>
      result = decide (errorIndex self = errorIndex other) ⦄

end keystore2.legacy_blob.Error.Insts.CoreCmpPartialEqError

namespace keystore2.legacy_blob.BlobValue.Insts.CoreCmpPartialEqBlobValue
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall eq_spec {α : Type} (self other : legacy_blob.BlobValue)
    (view : keystore2_crypto.zvec.ZVec → α)
    (h : ∀ a b, self = .Decrypted a → other = .Decrypted b → ZVecEqSpec view) :
    eq self other ⦃ (result : Bool) =>
      (blobValueIndex self ≠ blobValueIndex other → result = false) ∧
      (∀ a b, self = .Generic a → other = .Generic b →
        result = decide (a.val = b.val)) ∧
      (∀ a b, self = .Characteristics a → other = .Characteristics b →
        result = decide (a.val = b.val)) ∧
      (∀ iv tag data iv' tag' data', self = .EncryptedCharacteristics iv tag data →
        other = .EncryptedCharacteristics iv' tag' data' →
        result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val)) ∧
      (∀ a b, self = .CharacteristicsCache a → other = .CharacteristicsCache b →
        result = decide (a.val = b.val)) ∧
      (∀ iv tag data salt n iv' tag' data' salt' n', self = .PwEncrypted iv tag data salt n →
        other = .PwEncrypted iv' tag' data' salt' n' →
        result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val ∧
          salt.val = salt'.val ∧ n.val = n'.val)) ∧
      (∀ iv tag data iv' tag' data', self = .Encrypted iv tag data →
        other = .Encrypted iv' tag' data' →
        result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val)) ∧
      (∀ iv tag data iv' tag' data', self = .EncryptedGeneric iv tag data →
        other = .EncryptedGeneric iv' tag' data' →
        result = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val)) ∧
      (∀ a b, self = .Decrypted a → other = .Decrypted b →
        (result = true ↔ view a = view b)) ⦄

end keystore2.legacy_blob.BlobValue.Insts.CoreCmpPartialEqBlobValue

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open legacy_blob.BlobValue.Insts renaming CoreCmpPartialEqBlobValue.eq → blobValueEq
open keystore2_crypto.zvec.ZVec.Insts renaming CoreCmpPartialEqZVec.eq → zvecEq

recall blob_value_eq_decrypted (a b : keystore2_crypto.zvec.ZVec) :
    blobValueEq (.Decrypted a) (.Decrypted b) = zvecEq a b

end Keystore2Verify.LegacyBlob

namespace keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCloneClone.clone → kpClone

recall clone_spec (self : legacy_blob.LegacyKeyCharacteristics)
    (hkp : lkcList self ≠ [] → ∀ x, kpClone x = ok x) :
    clone self ⦃ (result : legacy_blob.LegacyKeyCharacteristics) =>
      result = self ⦄

end keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCloneClone

namespace keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpPartialEqLegacyKeyCharacteristics
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCmpPartialEqKeyParameter → kpEqInst

recall eq_spec (self other : legacy_blob.LegacyKeyCharacteristics)
    (hkp : characteristicsIndex self = characteristicsIndex other →
      (lkcList self).length = (lkcList other).length → lkcList self ≠ [] →
      ∀ x y, ∃ r, kpEqInst.eq x y = ok r ∧ (r = true ↔ x = y)) :
    eq self other ⦃ (result : Bool) =>
      (characteristicsIndex self ≠ characteristicsIndex other → result = false) ∧
      (characteristicsIndex self = characteristicsIndex other →
        (result = true ↔ lkcList self = lkcList other)) ⦄

end keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpPartialEqLegacyKeyCharacteristics

namespace keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCmpOrd → kpOrdInst

recall cmp_spec (self other : legacy_blob.LegacyKeyCharacteristics)
    (c : key_parameter.KeyParameter → key_parameter.KeyParameter → Ordering)
    (hc : characteristicsIndex self = characteristicsIndex other → lkcList self ≠ [] →
      lkcList other ≠ [] → ∀ x y, kpOrdInst.cmp x y = ok (c x y))
    (hv : characteristicsIndex self = characteristicsIndex other → lkcList self ≠ [] →
      lkcList other ≠ [] → VecCmpSpec c)
    (hnil : ∀ a b, (self = .Cache a ∧ other = .Cache b ∨ self = .File a ∧ other = .File b) →
      a.val = [] ∨ b.val = [] →
      alloc.vec.Vec.Insts.CoreCmpOrd.cmp alloc.alloc.Global kpOrdInst a b =
        ok (lexOrd c a.val b.val)) :
    cmp self other ⦃ (result : Ordering) =>
      result = lkcOrder c self other ⦄

end keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpOrd

namespace keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpPartialOrdLegacyKeyCharacteristics
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCmpOrd → kpOrdInst

recall partial_cmp_spec (self other : legacy_blob.LegacyKeyCharacteristics)
    (c : key_parameter.KeyParameter → key_parameter.KeyParameter → Ordering)
    (hc : characteristicsIndex self = characteristicsIndex other → lkcList self ≠ [] →
      lkcList other ≠ [] → ∀ x y, kpOrdInst.cmp x y = ok (c x y))
    (hv : characteristicsIndex self = characteristicsIndex other → lkcList self ≠ [] →
      lkcList other ≠ [] → VecCmpSpec c)
    (hnil : ∀ a b, (self = .Cache a ∧ other = .Cache b ∨ self = .File a ∧ other = .File b) →
      a.val = [] ∨ b.val = [] →
      alloc.vec.Vec.Insts.CoreCmpOrd.cmp alloc.alloc.Global kpOrdInst a b =
        ok (lexOrd c a.val b.val)) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (lkcOrder c self other) ⦄

end keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpPartialOrdLegacyKeyCharacteristics

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open legacy_blob.LegacyKeyCharacteristics.Insts
open alloc.vec.CloneVec renaming clone → vecClone
open alloc.vec.partial_eq.PartialEqVec renaming eq → vecEq
open alloc.vec.Vec.Insts.CoreCmpOrd renaming cmp → vecCmp
open CoreCloneClone renaming clone → lkcClone
open CoreCmpPartialEqLegacyKeyCharacteristics renaming eq → lkcEq
open CoreCmpOrd renaming cmp → lkcCmp
open CoreCmpPartialOrdLegacyKeyCharacteristics renaming partial_cmp → lkcPartialCmp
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

recall lkc_eq_cache (a b : alloc.vec.Vec key_parameter.KeyParameter) :
    lkcEq (.Cache a) (.Cache b) =
      vecEq kpEqInst a b

recall lkc_eq_file (a b : alloc.vec.Vec key_parameter.KeyParameter) :
    lkcEq (.File a) (.File b) =
      vecEq kpEqInst a b

recall lkc_cmp_cache (a b : alloc.vec.Vec key_parameter.KeyParameter) :
    lkcCmp (.Cache a) (.Cache b) =
      vecCmp alloc.alloc.Global kpOrdInst a b

recall lkc_cmp_file (a b : alloc.vec.Vec key_parameter.KeyParameter) :
    lkcCmp (.File a) (.File b) =
      vecCmp alloc.alloc.Global kpOrdInst a b

recall lkc_partial_cmp (a b : legacy_blob.LegacyKeyCharacteristics)
    (r : Option Ordering) :
    lkcPartialCmp a b = ok r ↔ ∃ o, lkcCmp a b = ok o ∧ r = some o

end Keystore2Verify.LegacyBlob

namespace keystore2.legacy_blob.Blob.Insts.CoreCmpPartialEqBlob
open Aeneas Aeneas.Std Result

recall eq_spec (self other : legacy_blob.Blob) (h : self.flags ≠ other.flags) :
    eq self other ⦃ (result : Bool) =>
      result = false ⦄

end keystore2.legacy_blob.Blob.Insts.CoreCmpPartialEqBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open legacy_blob.Blob.Insts renaming CoreCmpPartialEqBlob.eq → blobEq
open legacy_blob.BlobValue.Insts renaming CoreCmpPartialEqBlobValue.eq → blobValueEq

recall blob_eq_flags_eq (a b : legacy_blob.Blob) (h : a.flags = b.flags) :
    blobEq a b = blobValueEq a.value b.value

end Keystore2Verify.LegacyBlob

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result

recall new_spec (flags : Std.U8) (value : legacy_blob.BlobValue) :
    new flags value ⦃ (result : legacy_blob.Blob) =>
      result = { flags := flags, value := value } ⦄

end keystore2.legacy_blob.Blob

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result

recall get_flags_spec (self : legacy_blob.Blob) :
    get_flags self ⦃ (result : Std.U8) =>
      result = self.flags ⦄

end keystore2.legacy_blob.Blob

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall is_fallback_spec (self : legacy_blob.Blob) :
    is_fallback self ⦃ (result : Bool) =>
      result = flagSet self 1 ⦄

end keystore2.legacy_blob.Blob

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall is_encrypted_spec (self : legacy_blob.Blob) :
    is_encrypted self ⦃ (result : Bool) =>
      result = (flagSet self 2 || flagSet self 0) ⦄

end keystore2.legacy_blob.Blob

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall is_critical_to_device_encryption_spec (self : legacy_blob.Blob) :
    is_critical_to_device_encryption self ⦃ (result : Bool) =>
      result = flagSet self 3 ⦄

end keystore2.legacy_blob.Blob

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall is_strongbox_spec (self : legacy_blob.Blob) :
    is_strongbox self ⦃ (result : Bool) =>
      result = flagSet self 4 ⦄

end keystore2.legacy_blob.Blob

namespace keystore2.legacy_blob.Blob.impl
open Aeneas Aeneas.Std Result

recall value_spec (self : legacy_blob.Blob) :
    value self ⦃ (result : legacy_blob.BlobValue) =>
      result = self.value ⦄

end keystore2.legacy_blob.Blob.impl

namespace keystore2.legacy_blob.Blob
open Aeneas Aeneas.Std Result

recall take_value_spec (self : legacy_blob.Blob) :
    take_value self ⦃ (result : legacy_blob.BlobValue) =>
      result = self.value ⦄

end keystore2.legacy_blob.Blob

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall new_spec (path : std.path.Path)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hown : PathToOwnedSpec pview view) :
    new path ⦃ (result : legacy_blob.LegacyBlobLoader) =>
      ∃ pb, result = { path := pb } ∧ view pb = pview path ⦄

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob

recall decode_alias_spec (nm : Str) (root : anyhow.Error → ErrRoot)
    (view : StrBytesIter → List Std.U8)
    (hbytes : StrBytesSpec view) (hnext : BytesNextSpec view) (hmsg : MessageSpecs)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hctx : decodeNat none (nm.val.map (·.val)) [] = none → LegacyErrCtxSpec root String)
    (hdet : decodeNat none (nm.val.map (·.val)) [] = none →
      LegacyErrDetailCtxSpec detail String)
    (hutf : ∀ acc, decodeNat none (nm.val.map (·.val)) [] = some acc → StringFromUtf8Spec)
    (hctxu : ∀ acc, decodeNat none (nm.val.map (·.val)) [] = some acc →
      Utf8ErrCtxSpec root String)
    (hdetu : ∀ acc, decodeNat none (nm.val.map (·.val)) [] = some acc →
      (¬ ∃ s, (utf8Bytes s).map (·.val) = acc) → Utf8ErrDetailCtxSpec detail String) :
    decode_alias nm ⦃ (result : core.result.Result String anyhow.Error) =>
      match result with
      | .Ok s => ∃ acc, decodeNat none (nm.val.map (·.val)) [] = some acc ∧
          (utf8Bytes s).map (·.val) = acc ∧
          ∀ a, nm.val = encodeAlias (utf8Bytes a) → 2 * nm.val.length ≤ Std.Isize.max →
            s = a
      | .Err e => root e = ErrRoot.other ∧
          ((decodeNat none (nm.val.map (·.val)) [] = none ∧
              detail e = .legacy legacy_blob.Error.BadEncoding) ∨
            ∃ acc, decodeNat none (nm.val.map (·.val)) [] = some acc ∧
              (¬ ∃ s, (utf8Bytes s).map (·.val) = acc) ∧ ∃ u, detail e = .utf8 u) ⦄

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

recall tag_type_spec (tag : Tag.Tag) :
    tag_type tag ⦃ (result : TagType.TagType) =>
      result.bv = tag.bv &&& 4278190080#32 ⦄

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
open android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel
open keystore2.core.iter.traits.iterator.Iterator.map renaming default → mapDefault

recall read_characteristics_file_spec (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
              ∃ e', result = .Err e' ∧ root e' = ErrRoot.ks (error.Error.Rc 8#i32))) ⦄

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file.closure.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.LegacyBlob

recall call_mut_spec (sl : SecLevel) (value : key_parameter.KeyParameterValue) :
    call_mut sl value
      ⦃ (result : key_parameter.KeyParameter ×
          legacy_blob.LegacyBlobLoader.read_characteristics_file.closure) =>
      result = (mkKeyParameter value sl, sl) ⦄

end keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file.closure.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter

namespace keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file.closure_1.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.LegacyBlob

recall call_mut_spec (hks : KeystoreSecurityLevelSpec)
    (value : key_parameter.KeyParameterValue) :
    call_mut () value
      ⦃ (result : key_parameter.KeyParameter ×
          legacy_blob.LegacyBlobLoader.read_characteristics_file.closure_1) =>
      result = (mkKeyParameter value 100#i32, ()) ⦄

end keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file.closure_1.Insts.CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter

namespace keystore2.legacy_blob.LegacyBlobLoader.read_legacy_keystore_entry.closure.Insts.CoreOpsFunctionFnOnceTupleBlobOptionVecU8
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob

recall call_once_spec {F : Type} (inst : DecryptFn F)
    (c : read_legacy_keystore_entry.closure F) (blob : legacy_blob.Blob)
    (hlog : (∀ d, blob.value ≠ .Generic d) →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Info) :
    call_once inst c blob ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      (∀ d, blob.value = .Generic d → result = some d) ∧
      ((∀ d, blob.value ≠ .Generic d) → result = none) ⦄

end keystore2.legacy_blob.LegacyBlobLoader.read_legacy_keystore_entry.closure.Insts.CoreOpsFunctionFnOnceTupleBlobOptionVecU8

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open read_legacy_keystore_entry.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleBlobOptionVecU8 → entryClosureInst

recall read_legacy_keystore_entry_spec {F : Type} (inst : DecryptFn F)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : F)
    (hik : IsKeystoreAliasContract) (root : anyhow.Error → ErrRoot)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (file : List Std.U8 → Option FileRead) (drops : F → Prop) (zconv : ZVecConv)
    (called : std.path.Path → F → Bool) (user : utils.AndroidUserId) (fr : FileRead)
    (v : legacy_blob.BlobValue) (a : DecryptArgs)
    (hwarn : hasKnownPrefix al.val = true →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Warn)
    (hinfo : hasKnownPrefix al.val = false → (∃ bs, fr = .bytes bs ∧
      ((BlobHeaderOk bs ∧ BlobValueOf bs v ∧ (blobValueIndex v = 1 ∨ blobValueIndex v = 2 ∨
          blobValueIndex v = 3 ∨ ((blobValueIndex v = 4 ∨ blobValueIndex v = 5) ∧
            CallbackArgs v a ∧ ∃ z, inst.call_once decrypt a = ok (.Ok z)))) ∨
        (BlobKmPlain bs ∧ ∃ z, zconv (blobPayload bs) = .Ok z))) →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Info)
    (hdrop : hasKnownPrefix al.val = true ∨
      ¬ (∃ bs, fr = .bytes bs ∧ BlobHeaderOk bs ∧ BlobValueOf bs v ∧ CallbackArgs v a) →
      drops decrypt)
    (hps : hasKnownPrefix al.val = false → PathSpecs pview view)
    (henc : hasKnownPrefix al.val = false → EncodeAliasContract)
    (hu : hasKnownPrefix al.val = false → utils.AppUid.owning_user uid = ok user)
    (hlen : hasKnownPrefix al.val = false →
      2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (hmsg : hasKnownPrefix al.val = false → MessageSpecs)
    (hctx : hasKnownPrefix al.val = false →
      ExternalsMore.AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (hrd : hasKnownPrefix al.val = false → ∃ h64 : System.Platform.numBits = 64,
      ReadGenericBlobDecryptWithAssumption h64 inst pview file root detail walks drops zconv
        called (read_generic_blob_decrypt_with inst))
    (hfile : hasKnownPrefix al.val = false →
      file (entryFileBytes (view self.path) user uid al.val) = some fr)
    (hand : hasKnownPrefix al.val = false → (fr = .absent ∨ ∃ bs, fr = .bytes bs ∧
      ((BlobHeaderOk bs ∧ BlobValueOf bs v ∧
          (¬ CallbackArgs v a ∨ ∃ z, inst.call_once decrypt a = ok (.Ok z))) ∨
        (BlobKmPlain bs ∧ ∃ z, zconv (blobPayload bs) = .Ok z))) →
      OptionAndThenSpec (entryClosureInst inst))
    (hvc : hasKnownPrefix al.val = false → ∀ bs, fr = .bytes bs → BlobCorrupted bs →
      ValueCorruptedSpec)
    (hv : hasKnownPrefix al.val = false → ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      (∃ v', BlobValueOf bs v') → BlobValueOf bs v)
    (ha : hasKnownPrefix al.val = false → ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      BlobValueOf bs v → (∃ a', CallbackArgs v a') → CallbackArgs v a)
    (hcall : hasKnownPrefix al.val = false → ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      BlobValueOf bs v → CallbackArgs v a → ∃ r, inst.call_once decrypt a = ok r ∧
        ∀ z, r = .Ok z → (blobValueIndex v = 6 → ∃ s, zvecSlice z = ok s) ∧
          (blobValueIndex v = 4 ∨ blobValueIndex v = 5 →
            ∀ p, pview p = entryFileBytes (view self.path) user uid al.val →
              read_generic_blob_decrypt_with inst p decrypt =
                ok (.Ok (some { flags := bs.getD 2 0#u8, value := .Decrypted z }))))
    (hdctx : hasKnownPrefix al.val = false → ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      BlobValueOf bs v → CallbackArgs v a → ∀ x, inst.call_once decrypt a = ok (.Err x) →
      walks x ∧ AnyDetailCtxSpec walks detail (Option legacy_blob.Blob)) :
    read_legacy_keystore_entry inst self uid al decrypt
      ⦃ (result : core.result.Result (Option (alloc.vec.Vec Std.U8)) anyhow.Error) =>
      (hasKnownPrefix al.val = true → result = .Ok none) ∧
      (hasKnownPrefix al.val = false →
        (fr = .absent → result = .Ok none) ∧
        ((fr = .failed ∨ ∃ bs, fr = .bytes bs ∧
            (BlobBadLen bs ∨ BlobKmPlain bs ∧ ∃ x, zconv (blobPayload bs) = .Err x)) →
          ∃ e', result = .Err e' ∧ root e' = ErrRoot.other) ∧
        (∀ bs, fr = .bytes bs → BlobCorrupted bs →
          ∃ e', result = .Err e' ∧ root e' = ErrRoot.ks (error.Error.Rc 8#i32)) ∧
        (∀ bs, fr = .bytes bs → BlobKmPlain bs → (∃ z, zconv (blobPayload bs) = .Ok z) →
          result = .Ok none) ∧
        (∀ bs, fr = .bytes bs → BlobHeaderOk bs → BlobValueOf bs v →
          (∀ d, v = .Generic d → result = .Ok (some d)) ∧
          (blobValueIndex v = 1 ∨ blobValueIndex v = 2 ∨ blobValueIndex v = 3 →
            result = .Ok none) ∧
          (CallbackArgs v a →
            (∀ z, inst.call_once decrypt a = ok (.Ok z) →
              (∀ s, zvecSlice z = ok s → blobValueIndex v = 6 →
                ∃ w, result = .Ok (some w) ∧ w.val = s.val) ∧
              (blobValueIndex v = 4 ∨ blobValueIndex v = 5 → result = .Ok none)) ∧
            (∀ x, inst.call_once decrypt a = ok (.Err x) →
              ∃ e', result = .Err e' ∧ root e' = root x ∧ detail e' = detail x)))) ⦄

end keystore2.legacy_blob.LegacyBlobLoader

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open legacy_blob.LegacyBlobLoader
open core.ops.function
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
open read_legacy_keystore_entry.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleBlobOptionVecU8 → entryClosureInst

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

end Keystore2Verify.LegacyBlob

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob

recall remove_legacy_keystore_entry_spec (hik : IsKeystoreAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (user : utils.AndroidUserId) (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (walks : anyhow.Error → Prop) (rm : core.result.Result Unit IoError)
    (rdir : core.result.Result Unit anyhow.Error)
    (hlog : hasKnownPrefix al.val = true →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Warn)
    (hps : hasKnownPrefix al.val = false → PathSpecs pview view)
    (henc : hasKnownPrefix al.val = false → EncodeAliasContract)
    (hu : hasKnownPrefix al.val = false → utils.AppUid.owning_user uid = ok user)
    (hlen : hasKnownPrefix al.val = false →
      2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (hrm : hasKnownPrefix al.val = false →
      ∀ q, pview q = entryFileBytes (view self.path) user uid al.val → removeFileCall q = ok rm)
    (hk : hasKnownPrefix al.val = false → ∀ e, rm = .Err e →
      ∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted ∧
        (k ≠ ioNotFound → MessageSpecs ∧ IoErrCtxSpec rootIo root Bool ∧
          ExternalsMore.IoRootSpec rootIo))
    (hdir : hasKnownPrefix al.val = false → rm = .Ok () →
      remove_user_dir_if_empty self user = ok rdir ∧ AllocFmtFormatSpec ∧
        ExternalsMore.AnyWalkedCtxSpec walks root Unit ∧ ∀ e, rdir = .Err e → walks e) :
    remove_legacy_keystore_entry self uid al
      ⦃ (result : core.result.Result Bool anyhow.Error) =>
      (hasKnownPrefix al.val = true → result = .Ok false) ∧
      (hasKnownPrefix al.val = false →
        (∀ e, rm = .Err e → ioErrorKind e = ok ioNotFound → result = .Ok false) ∧
        (∀ e k, rm = .Err e → ioErrorKind e = ok k → k ≠ ioNotFound →
          ∃ e', result = .Err e' ∧ root e' = ErrRoot.other) ∧
        (rm = .Ok () → rdir = .Ok () → result = .Ok true) ∧
        (rm = .Ok () → ∀ e, rdir = .Err e → ∃ e', result = .Err e' ∧ root e' = root e)) ⦄

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.LegacyBlob

recall extract_legacy_alias_spec (hik : IsKeystoreAliasContract) (encoded_alias : Str)
    (r : core.result.Result String anyhow.Error)
    (hdec : hasKnownPrefix encoded_alias.val = false → decode_alias encoded_alias = ok r) :
    extract_legacy_alias encoded_alias ⦃ (result : Option String) =>
      (hasKnownPrefix encoded_alias.val = true → result = none) ∧
      (hasKnownPrefix encoded_alias.val = false →
        (∀ a, r = .Ok a → result = some a) ∧ (∀ e, r = .Err e → result = none)) ⦄

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob

recall make_legacy_keystore_entry_filename_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hik : IsKeystoreAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (user : utils.AndroidUserId)
    (hlog : hasKnownPrefix al.val = true →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Warn)
    (hps : hasKnownPrefix al.val = false → PathSpecs pview view)
    (henc : hasKnownPrefix al.val = false → EncodeAliasContract)
    (hu : hasKnownPrefix al.val = false → utils.AppUid.owning_user uid = ok user)
    (hlen : hasKnownPrefix al.val = false →
      2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max) :
    make_legacy_keystore_entry_filename self uid al ⦃ (result : Option std.path.PathBuf) =>
      (hasKnownPrefix al.val = true → result = none) ∧
      (hasKnownPrefix al.val = false → ∃ p, result = some p ∧
        view p = entryFileBytes (view self.path) user uid al.val) ⦄

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall make_blob_filename_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (henc : EncodeAliasContract) (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (al pre : Str) (ta tp : String) (hal : utf8Bytes ta = al.val)
    (hpre : utf8Bytes tp = pre.val)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (blobFileBytes (view self.path) user uid pre.val al.val).length ≤
      Std.Isize.max) :
    make_blob_filename self uid al pre ⦃ (result : std.path.PathBuf) =>
      view result = blobFileBytes (view self.path) user uid pre.val al.val ⦄

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall make_chr_filename_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (henc : EncodeAliasContract) (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (al pre : Str) (ta tp : String) (hal : utf8Bytes ta = al.val)
    (hpre : utf8Bytes tp = pre.val)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤
      Std.Isize.max) :
    make_chr_filename self uid al pre ⦃ (result : std.path.PathBuf) =>
      view result = chrFileBytes (view self.path) user uid pre.val al.val ⦄

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall make_super_key_filename_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max) :
    make_super_key_filename self user ⦃ (result : std.path.PathBuf) =>
      view result = superKeyFileBytes (view self.path) user ⦄

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall make_user_path_name_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max) :
    make_user_path_name self user ⦃ (result : std.path.PathBuf) =>
      view result = userDirBytes (view self.path) user ⦄

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError renaming
  next → readDirNextFn
open std.path.Path renaming is_dir → pathIsDir

recall is_empty_user_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (b : Bool) (hdir : ∀ p, pview p = userDirBytes (view self.path) user → pathIsDir p = ok b)
    (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (dropsDir : std.fs.ReadDir → Prop)
    (hmsg : b = true → MessageSpecs)
    (hctx : b = true → IoErrCtxSpec rootIo root std.fs.ReadDir)
    (hrd : b = true → ∃ rd,
      (∀ p, pview p = userDirBytes (view self.path) user → pathReadDirCall p = ok rd) ∧
      (∀ dir, rd = .Ok dir → ∃ o dir', readDirNextFn dir = ok (o, dir') ∧ dropsDir dir') ∧
      (∀ e, rd = .Err e →
        (∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted) ∧ ExternalsMore.IoRootSpec rootIo)) :
    is_empty_user self user ⦃ (result : core.result.Result Bool anyhow.Error) =>
      match result with
      | .Ok v => (b = false ∧ v = true) ∨
          (b = true ∧ ∀ rd,
            (∀ p, pview p = userDirBytes (view self.path) user → pathReadDirCall p = ok rd) →
            ∃ dir, rd = .Ok dir ∧ ∀ o dir', readDirNextFn dir = ok (o, dir') → v = o.isNone)
      | .Err e' => b = true ∧ root e' = ErrRoot.other ∧ ∀ rd,
          (∀ p, pview p = userDirBytes (view self.path) user → pathReadDirCall p = ok rd) →
          ∃ e, rd = .Err e ⦄

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open std.fs.ReadDir.Insts renaming
  CoreIterTraitsIteratorIteratorResultDirEntryError.next → readDirNext

recall list_user_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (osBytes : std.ffi.os_str.OsStr → List Std.U8) (dropsDir : std.fs.ReadDir → Prop)
    (nm : std.fs.DirEntry → Option Str) (sz : Std.Usize)
    (hrd : ∃ rd, (∀ q, pview q = userDirBytes (view self.path) user → readDirCall q = ok rd) ∧
      (∀ e, rd = .Err e → ∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted ∧
        (k = ioNotFound → VecStringDefaultSpec) ∧
        (k ≠ ioNotFound → AllocFmtFormatSpec ∧
          IoErrCtxSpec rootIo root (alloc.vec.Vec String) ∧ ExternalsMore.IoRootSpec rootIo)) ∧
      (∀ dir, rd = .Ok dir → ∃ (pre : List std.fs.DirEntry) (dirLast : std.fs.ReadDir)
          (last : Option (core.result.Result std.fs.DirEntry IoError)) (dirEnd : std.fs.ReadDir),
          NextPrefix readDirNext dir (pre.map okEntry) dirLast ∧
          readDirNext dirLast = ok (last, dirEnd) ∧ dropsDir dirEnd ∧
          (last = none ∨ ∃ e, last = some (.Err e) ∧ ExternalsMore.IoRootSpec rootIo) ∧
          (pre ≠ [] ∨ last ≠ none → MessageSpecs ∧ IoErrCtxSpec rootIo root std.fs.DirEntry) ∧
          (pre ≠ [] → OsStrToStrSpec osBytes) ∧ (∀ d ∈ pre, FileNameIs d (nm d)) ∧
          (pre.filterMap nm ≠ [] → core.mem.size_of String = ok sz ∧ 0 < sz.val ∧
            max 4 (2 * (pre.filterMap nm).length) * sz.val ≤ Std.Isize.max))) :
    list_user self user ⦃ (result : core.result.Result (alloc.vec.Vec String) anyhow.Error) =>
      match result with
      | .Ok v => ∀ rd,
          (∀ q, pview q = userDirBytes (view self.path) user → readDirCall q = ok rd) →
          (∃ e, rd = .Err e ∧ ioErrorKind e = ok ioNotFound ∧ v.val = []) ∨
          ∃ dir, rd = .Ok dir ∧ ∀ (pre : List std.fs.DirEntry) dirLast last dirEnd,
            NextPrefix readDirNext dir (pre.map okEntry) dirLast →
            readDirNext dirLast = ok (last, dirEnd) → (∀ d, last ≠ some (.Ok d)) →
            last = none ∧ v.val.map utf8Bytes = (pre.filterMap nm).map (·.val)
      | .Err e' => root e' = ErrRoot.other ∧ ∀ rd,
          (∀ q, pview q = userDirBytes (view self.path) user → readDirCall q = ok rd) →
          (∃ e k, rd = .Err e ∧ ioErrorKind e = ok k ∧ k ≠ ioNotFound) ∨
          ∃ dir, rd = .Ok dir ∧ ∀ (pre : List std.fs.DirEntry) dirLast last dirEnd,
            NextPrefix readDirNext dir (pre.map okEntry) dirLast →
            readDirNext dirLast = ok (last, dirEnd) → (∀ d, last ≠ some (.Ok d)) →
            ∃ e, last = some (.Err e) ⦄

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.LegacyBlob

recall with_retry_interrupted_spec {F T : Type}
    (inst : RetryFn F T) (hds : ExternalsMore.DropSafe F)
    (f : F) (r : core.result.Result T IoError) (h : inst.call f () = ok r)
    (hk : ∀ e, r = .Err e → ∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted) :
    with_retry_interrupted inst f ⦃ (result : core.result.Result T core.io.error.Error) =>
      result = r ⦄

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open core.ops.function renaming Fn → functionFn

recall move_keystore_file_if_exists_spec (root : anyhow.Error → ErrRoot)
    (hmsg : MessageSpecs) (rootIo : IoError → ErrRoot)
    (hctx : IoErrCtxSpec rootIo root Unit)
    (inst : functionFn legacy_blob.LegacyBlobLoader (utils.AppUid × Str × Str) std.path.PathBuf)
    (hmk : MakeFilenameClosure inst)
    (src_uid dest_uid : utils.AppUid) (src_alias dest_alias pre : Str)
    (l : legacy_blob.LegacyBlobLoader) (src dest : std.path.PathBuf)
    (hsrc : inst.call l (src_uid, src_alias, pre) = ok src)
    (hdest : inst.call l (dest_uid, dest_alias, pre) = ok dest)
    (r : core.result.Result Unit IoError) (hr : renameCall src dest = ok r)
    (hkeq : ∀ e, r = .Err e → IoKindEqSpec)
    (hk : ∀ e, r = .Err e → ∃ k, ioErrorKind e = ok k ∧ k ≠ ioNotFound ∧ k ≠ ioInterrupted)
    (hroot : ∀ e, r = .Err e → ExternalsMore.IoRootSpec rootIo) :
    move_keystore_file_if_exists inst src_uid dest_uid src_alias dest_alias pre l
      ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok _ => r = .Ok ()
      | .Err e' => (∃ e, r = .Err e) ∧ root e' = ErrRoot.other ⦄

end keystore2.legacy_blob.LegacyBlobLoader

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open legacy_blob.LegacyBlobLoader
open core.ops.function renaming Fn → functionFn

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

end Keystore2Verify.LegacyBlob

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob

recall remove_user_dir_if_empty_spec (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Bool)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (r : core.result.Result Bool anyhow.Error) (his : is_empty_user self user = ok r)
    (hwalk : ∀ e, r = .Err e → walks e)
    (hps : r = .Ok true → PathSpecs pview view)
    (hlen : r = .Ok true → 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (hr : r = .Ok true →
      ∀ q, pview q = userDirBytes (view self.path) user → CallReturns (removeDirCall q)) :
    remove_user_dir_if_empty self user ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok _ => ∃ b, r = .Ok b
      | .Err e' => ∃ e, r = .Err e ∧ root e' = root e ⦄

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open std.path.Path renaming is_file → pathIsFile

recall has_super_key_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId) (b : Bool)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hf : ∀ p, pview p = superKeyFileBytes (view self.path) user → pathIsFile p = ok b) :
    has_super_key self user ⦃ (result : Bool) =>
      result = b ⦄

end keystore2.legacy_blob.LegacyBlobLoader

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open Aeneas.Std.alloc.vec.Vec renaming deref → vecDeref
open keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error renaming try_from → tryFromVec

recall load_super_key_spec (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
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
            ∃ e', result = .Err e' ∧ root e' = ErrRoot.other))) ⦄

end keystore2.legacy_blob.LegacyBlobLoader

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)
open legacy_blob.LegacyBlobLoader
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
open Aeneas.Std.alloc.vec.Vec renaming deref → vecDeref
open keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error renaming try_from → tryFromVec

recall load_super_key_decrypted (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
        s.val.length = data.val.length ⦄

recall load_super_key_decrypt_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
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
          ∃ ze, e = .ZVec ze) ⦄

end Keystore2Verify.LegacyBlob

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

recall remove_super_key_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hr1 : ∀ q, pview q = superKeyFileBytes (view self.path) user →
      CallReturns (removeFileCall q))
    (r : core.result.Result Bool anyhow.Error) (his : is_empty_user self user = ok r)
    (hr2 : r = .Ok true →
      ∀ q, pview q = userDirBytes (view self.path) user → CallReturns (removeDirCall q)) :
    remove_super_key self user ⦃ (result : Unit) =>
      result = () ⦄

end keystore2.legacy_blob.LegacyBlobLoader
