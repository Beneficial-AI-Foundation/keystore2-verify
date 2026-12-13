import Keystore2Verify.Proofs.KmCompat.KeyImportDataNew
import Keystore2Verify.Proofs.KmCompat.WrapKeyblob
import Keystore2Verify.Proofs.KmCompat.UnwrapKeyblob
import Keystore2Verify.Proofs.KmCompat.Detectors

namespace keystore2.km_compat.KeyImportData
open Aeneas Aeneas.Std Result
open Keystore2Verify

recall new_spec (code : binder.Status → Std.I32) (key_format : Std.I32)
    (key_data : Slice Std.U8)
    (hec : key_format ≠ 1#i32 → key_format ≠ 3#i32 → ExternalsMore.KmErrorCodesSpec)
    (hnew : key_format ≠ 1#i32 → key_format ≠ 3#i32 →
      ExternalsMore.StatusServiceSpecificSpec code) :
    new key_format key_data ⦃ (result : core.result.Result KeyImportData binder.Status) =>
      match result with
      | .Ok v =>
        (key_format = 1#i32 ∧ v = .Pkcs8 key_data) ∨ (key_format = 3#i32 ∧ v = .Raw key_data)
      | .Err s =>
        key_format ≠ 1#i32 ∧ key_format ≠ 3#i32 ∧
        binder.Status.new_service_specific_error (-17)#i32 none = ok s ∧ code s = (-17)#i32 ⦄

end keystore2.km_compat.KeyImportData

namespace keystore2.km_compat
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.KmCompat

recall wrap_keyblob_spec (root : anyhow.Error → ErrRoot) (keyblob : Slice Std.U8)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : CryptoCtxLaw root (alloc.vec.Vec Std.U8))
    (hn : HmacSha256LenSpec) (hh : HmacSha256Spec)
    (hcap : KEYBLOB_PREFIX.length + keyblob.val.length + 32 ≤ Std.Isize.max) :
    wrap_keyblob keyblob ⦃ (result : core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) =>
      match result with
      | .Ok v => ∃ tag, keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY keyblob = ok (.Ok tag) ∧
          v.val = KEYBLOB_PREFIX.val ++ keyblob.val ++ tag.val
      | .Err e => ∃ x, keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY keyblob = ok (.Err x) ∧
          root e = ErrRoot.crypto keystore2_crypto.error.Error.HmacSha256Failed ⦄

recall unwrap_keyblob_spec (keyblob : Slice Std.U8)
    (hstart : CoreSliceStartsWithSpec)
    (hn : KEYBLOB_PREFIX.val <+: keyblob.val → HmacSha256LenSpec)
    (hmac : KEYBLOB_PREFIX.val <+: keyblob.val → 32 ≤ (unwrapRest keyblob).length →
      ∀ inner : Slice Std.U8, inner.val = unwrapInner keyblob 32 →
        keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY inner ⦃ fun _ => True ⦄)
    (heq : KEYBLOB_PREFIX.val <+: keyblob.val → 32 ≤ (unwrapRest keyblob).length →
      ∀ (inner : Slice Std.U8) (tag : alloc.vec.Vec Std.U8),
        inner.val = unwrapInner keyblob 32 →
        keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY inner = ok (.Ok tag) →
        Shared0SliceEqSpec)
    (hlog : KEYBLOB_PREFIX.val <+: keyblob.val → 32 ≤ (unwrapRest keyblob).length →
      ∀ (inner : Slice Std.U8) (x : keystore2_crypto.error.Error),
        inner.val = unwrapInner keyblob 32 →
        keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY inner = ok (.Err x) →
        LogLevelPartialCmpSpec ∧
        (core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
            log.Level.Error log.STATIC_MAX_LEVEL = ok true →
          LogMaxLevelSpec ∧
          ∀ lf, log.max_level = ok lf →
            core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
              log.Level.Error lf = ok true →
            LogLocSpec ∧ LogPrivateApiLogSpec)) :
    unwrap_keyblob keyblob ⦃ (result : KeyBlob) =>
      (¬ KEYBLOB_PREFIX.val <+: keyblob.val → result = .Raw keyblob) ∧
      (KEYBLOB_PREFIX.val <+: keyblob.val → (unwrapRest keyblob).length < 32 →
        result = .Raw keyblob) ∧
      (KEYBLOB_PREFIX.val <+: keyblob.val → 32 ≤ (unwrapRest keyblob).length →
        ∀ inner : Slice Std.U8, inner.val = unwrapInner keyblob 32 →
          (∀ tag, keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY inner = ok (.Ok tag) →
            (unwrapTag keyblob 32 = tag.val → result = .Wrapped inner) ∧
            (unwrapTag keyblob 32 ≠ tag.val → result = .Raw keyblob)) ∧
          (∀ x, keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY inner = ok (.Err x) →
            result = .Raw keyblob)) ⦄

end keystore2.km_compat

namespace keystore2.km_compat.KeyMintV1
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

recall new_spec (sec_level : SecurityLevel.SecurityLevel) :
    new sec_level ⦃ (result : KeyMintV1) =>
      result = { sec_level := sec_level } ⦄

end keystore2.km_compat.KeyMintV1

namespace keystore2.km_compat.Keymaster
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

recall new_spec (sec_level : SecurityLevel.SecurityLevel) :
    new sec_level ⦃ (result : Keymaster) =>
      result = { v1 := { sec_level := sec_level } } ⦄

end keystore2.km_compat.Keymaster
