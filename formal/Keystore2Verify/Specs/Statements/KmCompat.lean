/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.KmCompat.KeyImportDataNew
import Keystore2Verify.Proofs.KmCompat.WrapKeyblob
import Keystore2Verify.Proofs.KmCompat.UnwrapKeyblob
import Keystore2Verify.Proofs.KmCompat.Detectors

/-!
# Exported statements for `KmCompat`

The statements of `Proofs/KmCompat/`, restated with `recall`.
-/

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

/-- info: 'keystore2.km_compat.KeyImportData.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.Status,
 binder.Status.new_service_specific_error,
 core.ffi.c_str.CStr,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode.INVALID_ARGUMENT,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode.UNSUPPORTED_KEY_FORMAT] -/
#guard_msgs (whitespace := lax) in
#print axioms new_spec

end keystore2.km_compat.KeyImportData

namespace keystore2.km_compat
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.KmCompat

recall wrap_keyblob_spec (root : anyhow.Error → ErrRoot) (keyblob : Slice Std.U8)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : CryptoCtxSpec root (alloc.vec.Vec Std.U8))
    (hn : HmacSha256LenSpec) (hh : HmacSha256Spec)
    (hcap : KEYBLOB_PREFIX.length + keyblob.val.length + 32 ≤ Std.Isize.max) :
    wrap_keyblob keyblob ⦃ (result : core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) =>
      match result with
      | .Ok v => ∃ tag, keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY keyblob = ok (.Ok tag) ∧
          v.val = KEYBLOB_PREFIX.val ++ keyblob.val ++ tag.val
      | .Err e => ∃ x, keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY keyblob = ok (.Err x) ∧
          root e = ErrRoot.crypto keystore2_crypto.error.Error.HmacSha256Failed ⦄

/-- info: 'keystore2.km_compat.wrap_keyblob_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_crypto.HMAC_SHA256_LEN,
 keystore2_crypto.hmac_sha256,
 alloc.fmt.format,
 core.fmt.Arguments.from_str_nonconst,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms wrap_keyblob_spec

recall unwrap_keyblob_spec (keyblob : Slice Std.U8)
    (hstart : CoreSliceStartsWithSpec)
    (hn : KEYBLOB_PREFIX.val <+: keyblob.val → HmacSha256LenSpec)
    (hmac : KeyblobHmacContract keyblob) :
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

/-- info: 'keystore2.km_compat.unwrap_keyblob_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.HMAC_SHA256_LEN,
 keystore2_crypto.hmac_sha256,
 log.Metadata,
 log.Record,
 log.max_level,
 log.__private_api.loc,
 log.__private_api.log,
 Shared0Slice.Insts.CoreCmpPartialEqVec.eq,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 core.panic.location.Location,
 core.slice.Slice.starts_with,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log] -/
#guard_msgs (whitespace := lax) in
#print axioms unwrap_keyblob_spec

end keystore2.km_compat

namespace keystore2.km_compat.KeyMintV1
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

recall new_spec (sec_level : SecurityLevel.SecurityLevel) :
    new sec_level ⦃ (result : KeyMintV1) =>
      result = { sec_level := sec_level } ⦄

/-- info: 'keystore2.km_compat.KeyMintV1.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms new_spec

end keystore2.km_compat.KeyMintV1

namespace keystore2.km_compat.Keymaster
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

recall new_spec (sec_level : SecurityLevel.SecurityLevel) :
    new sec_level ⦃ (result : Keymaster) =>
      result = { v1 := { sec_level := sec_level } } ⦄

/-- info: 'keystore2.km_compat.Keymaster.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms new_spec

end keystore2.km_compat.Keymaster
