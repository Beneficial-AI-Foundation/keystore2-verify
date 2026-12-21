/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Error.Error
import Keystore2Verify.Proofs.Error.Sys
import Keystore2Verify.Proofs.Error.Perm
import Keystore2Verify.Proofs.Error.LogLevel
import Keystore2Verify.Proofs.Error.FromRkpdError
import Keystore2Verify.Proofs.Error.FromPostProcessorError
import Keystore2Verify.Proofs.Error.MapBinderStatusCode
import Keystore2Verify.Proofs.Error.LogClientError
import Keystore2Verify.Proofs.Error.IntoBinder
import Keystore2Verify.Proofs.Error.SerializedError
import Keystore2Verify.Proofs.Error.ErrorToSerializedError

/-!
# Exported statements for `Error`

The statements of `Proofs/Error/`, restated with `recall`.
-/

namespace keystore2.error.Error.Insts.CoreCmpPartialEqError
open Aeneas Aeneas.Std Result
open Keystore2Verify.Error

recall eq_spec (self other : error.Error)
    (hrc : ∀ a b, self = .Rc a → other = .Rc b → ResponseCodeEqSpec)
    (hec : ∀ a b, self = .Km a → other = .Km b → ErrorCodeEqSpec)
    (hex : ∀ c c' n, self = .Binder c n → other = .Binder c' n → ExceptionCodeEqSpec)
    (hsc : ∀ s s', self = .BinderTransaction s → other = .BinderTransaction s' →
      StatusCodeEqSpec) :
    eq self other ⦃ (result : Bool) =>
      (result = true ↔ self = other) ⦄

/-- info: 'keystore2.error.Error.Insts.CoreCmpPartialEqError.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode,
 binder.ExceptionCode.Insts.CoreCmpPartialEqExceptionCode.eq,
 binder.StatusCode.Insts.CoreCmpPartialEqStatusCode.eq,
 android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.Insts.CoreCmpPartialEqResponseCode.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode.Insts.CoreCmpPartialEqErrorCode.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.error.Error.Insts.CoreCmpPartialEqError

namespace keystore2.error.Error.BinderTransaction
open Aeneas Aeneas.Std Result

recall constructor_spec (sc : binder.StatusCode) :
    error.Error.BinderTransaction.constructor sc ⦃ (result : error.Error) =>
      result = error.Error.BinderTransaction sc ⦄

/-- info: 'keystore2.error.Error.BinderTransaction.constructor_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode] -/
#guard_msgs (whitespace := lax) in
#print axioms constructor_spec

end keystore2.error.Error.BinderTransaction

namespace keystore2.error.Error
open Aeneas Aeneas.Std Result
open Keystore2Verify

recall sys_spec :
    sys ⦃ (result : error.Error) =>
      result = error.Error.Rc 4#i32 ⦄

/-- info: 'keystore2.error.Error.sys_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode] -/
#guard_msgs (whitespace := lax) in
#print axioms sys_spec

recall perm_spec (h : ExternalsMore.KsResponseCodesSpec) :
    perm ⦃ (result : error.Error) =>
      result = error.Error.Rc 6#i32 ⦄

/-- info: 'keystore2.error.Error.perm_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode,
 android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.BACKEND_BUSY,
 android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.OUT_OF_KEYS_PENDING_INTERNET_CONNECTIVITY,
 android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.OUT_OF_KEYS_PERMANENT_ERROR,
 android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.OUT_OF_KEYS_REQUIRES_SYSTEM_UPGRADE,
 android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.OUT_OF_KEYS_TRANSIENT_ERROR,
 android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.PERMISSION_DENIED,
 android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.TOO_MUCH_DATA] -/
#guard_msgs (whitespace := lax) in
#print axioms perm_spec

recall log_level_spec (self : error.Error) :
    log_level self ⦃ (result : Option log.Level) =>
      (∀ rc, self = .Rc rc → result = (if rc = 7#i32 then none else some log.Level.Error)) ∧
      (∀ ec, self = .Km ec →
        result = (if ec = (-26)#i32 ∨ ec = (-67)#i32 then some log.Level.Info
          else some log.Level.Error)) ∧
      (∀ c n, self = .Binder c n → result = some log.Level.Error) ∧
      (∀ s, self = .BinderTransaction s → result = some log.Level.Error) ⦄

/-- info: 'keystore2.error.Error.log_level_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode] -/
#guard_msgs (whitespace := lax) in
#print axioms log_level_spec

end keystore2.error.Error

namespace keystore2.error.Error.Insts.CoreConvertFromError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals

recall from_spec (e : rkpd_client.Error)
    (h_codes : e = .RequestCancelled ∨ e = .GetRegistrationFailed ∨ e = .RetryableTimeout ∨
      e = .TooManyConcurrentOperations ∨ (∃ e1, e = .GetKeyFailed e1) →
      ExternalsMore.KsResponseCodesSpec)
    (h_log : ∀ e1, e = .GetKeyFailed e1 → e1 ≠ 1#i8 → e1 ≠ 2#i8 → e1 ≠ 3#i8 → e1 ≠ 5#i8 →
      LogLevelPartialCmpSpec ∧
      (core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
          log.Level.Error log.STATIC_MAX_LEVEL = ok true →
        LogMaxLevelSpec ∧
        ∀ lf, log.max_level = ok lf →
          core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
            log.Level.Error lf = ok true →
          LogLocSpec ∧ LogPrivateApiLogSpec)) :
    «from» e ⦃ (result : error.Error) =>
      (e = .RequestCancelled ∨ e = .GetRegistrationFailed ∨ e = .RetryableTimeout →
        result = .Rc 25#i32) ∧
      (∀ e1, e = .GetKeyFailed e1 →
        (e1 = 1#i8 → result = .Rc 25#i32) ∧
        (e1 = 5#i8 → result = .Rc 26#i32) ∧
        (e1 = 3#i8 → result = .Rc 24#i32) ∧
        (e1 = 2#i8 → result = .Rc 23#i32) ∧
        (e1 ≠ 1#i8 → e1 ≠ 2#i8 → e1 ≠ 3#i8 → e1 ≠ 5#i8 → result = .Rc 25#i32)) ∧
      (e = .StoreUpgradedKeyFailed ∨ e = .Timeout → result = .Rc 4#i32) ∧
      (∀ s, e = .BinderTransaction s → result = .BinderTransaction s) ∧
      (e = .TooManyConcurrentOperations → result = .Rc 18#i32) ⦄

/-- info: 'keystore2.error.Error.Insts.CoreConvertFromError.from_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode,
 log.Metadata,
 log.Record,
 log.max_level,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 core.panic.location.Location,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log,
 android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.BACKEND_BUSY,
 android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.OUT_OF_KEYS_PENDING_INTERNET_CONNECTIVITY,
 android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.OUT_OF_KEYS_PERMANENT_ERROR,
 android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.OUT_OF_KEYS_REQUIRES_SYSTEM_UPGRADE,
 android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.OUT_OF_KEYS_TRANSIENT_ERROR,
 android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.PERMISSION_DENIED,
 android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.TOO_MUCH_DATA,
 android_security_rkp_aidl.aidl.android.security.rkp.IGetKeyCallback.ErrorCode.ErrorCode.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms from_spec

end keystore2.error.Error.Insts.CoreConvertFromError

namespace keystore2.error.Error.Insts.CoreConvertFromPostProcessorError
open Aeneas Aeneas.Std Result

recall from_spec (e : postprocessor_client.PostProcessorError) :
    «from» e ⦃ (result : error.Error) =>
      result = error.Error.BinderTransaction e ⦄

/-- info: 'keystore2.error.Error.Insts.CoreConvertFromPostProcessorError.from_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode] -/
#guard_msgs (whitespace := lax) in
#print axioms from_spec

end keystore2.error.Error.Insts.CoreConvertFromPostProcessorError

namespace keystore2.error
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Error
open alloc.ffi.c_str (CString)
open core.ffi.c_str (CStr)

recall map_binder_status_code_spec {T : Type} (r : core.result.Result T binder.StatusCode) :
    map_binder_status_code r ⦃ (result : core.result.Result T error.Error) =>
      match result with
      | .Ok v => r = .Ok v
      | .Err e => ∃ s, r = .Err s ∧ e = .BinderTransaction s ⦄

/-- info: 'keystore2.error.map_binder_status_code_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode] -/
#guard_msgs (whitespace := lax) in
#print axioms map_binder_status_code_spec

recall log_client_error_spec (formats : anyhow.Error → Prop) (level : Option log.Level)
    (e : anyhow.Error)
    (h_uid : ∀ l, level = some l → binder.ThreadState.get_calling_uid ⦃ fun _ => True ⦄)
    (h_log : ∀ l, level = some l →
      core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter l
          log.STATIC_MAX_LEVEL ⦃ fun _ => True ⦄ ∧
      (core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter l
          log.STATIC_MAX_LEVEL = ok true →
        LogMaxLevelSpec ∧
        ∀ lf, log.max_level = ok lf →
          core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter l
              lf ⦃ fun _ => True ⦄ ∧
          (core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter l
              lf = ok true →
            LogLocSpec ∧ LogPrivateApiLogSpec ∧ formats e))) :
    log_client_error level e ⦃ (result : Unit) =>
      result = () ⦄

/-- info: 'keystore2.error.log_client_error_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 log.Metadata,
 log.Record,
 log.max_level,
 binder.ThreadState.get_calling_uid,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 core.panic.location.Location,
 anyhow.Error.Insts.CoreFmtDebug.fmt,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log] -/
#guard_msgs (whitespace := lax) in
#print axioms log_client_error_spec

recall into_binder_spec (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (code : binder.Status → Std.I32)
    (sBytes : CString → List Std.U8) (cBytes : CStr → List Std.U8)
    (hser : AnyhowErrorToSerializedErrorContract walks root)
    (hder : CStringAsDerefSpec) (hnew : ExternalsMore.StatusServiceSpecificSpec code)
    (e : anyhow.Error) (hdrop : OwnedErrorDropReturns e)
    (hw : walks e) (hnz : wireCode (root e) ≠ 0#i32)
    (h_cstring : anyhow_error_to_cstring e ⦃ fun _ => True ⦄)
    (hcd : ∀ msg, anyhow_error_to_cstring e = ok (some msg) → CStringDerefSpec sBytes cBytes) :
    into_binder e ⦃ (result : binder.Status) =>
      code result = wireCode (root e) ∧
      (anyhow_error_to_cstring e = ok none →
        binder.Status.new_service_specific_error (wireCode (root e)) none = ok result) ∧
      (∀ msg, anyhow_error_to_cstring e = ok (some msg) →
        ∃ m, binder.Status.new_service_specific_error (wireCode (root e)) (some m) = ok result ∧
          cBytes m = sBytes msg) ⦄

/-- info: 'keystore2.error.into_binder_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.Status,
 binder.StatusCode,
 anyhow_error_to_cstring,
 anyhow_error_to_serialized_error,
 binder.Status.new_service_specific_error,
 CString,
 CStr,
 core.option.Option.and_then,
 core.option.Option.as_deref,
 CString.Insts.CoreOpsDerefDerefCStr.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms into_binder_spec

recall error_to_serialized_error_spec (e : error.Error) :
    error_to_serialized_error e ⦃ (result : SerializedError) =>
      (∀ rcode, e = .Rc rcode → result = rcode) ∧
      (∀ ec, e = .Km ec → result = ec) ∧
      (∀ c n, e = .Binder c n → result = 4#i32) ∧
      (∀ s, e = .BinderTransaction s → result = 4#i32) ⦄

/-- info: 'keystore2.error.error_to_serialized_error_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 binder.ExceptionCode,
 binder.StatusCode] -/
#guard_msgs (whitespace := lax) in
#print axioms error_to_serialized_error_spec

end keystore2.error

namespace keystore2.error.SerializedError.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : error.SerializedError) :
    clone self ⦃ (result : error.SerializedError) =>
      result = self ⦄

/-- info: 'keystore2.error.SerializedError.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.error.SerializedError.Insts.CoreCloneClone

namespace keystore2.error.SerializedError.Insts.CoreCmpPartialEqSerializedError
open Aeneas Aeneas.Std Result

recall eq_spec (self other : error.SerializedError) :
    eq self other ⦃ (result : Bool) =>
      result = decide (self = other) ⦄

/-- info: 'keystore2.error.SerializedError.Insts.CoreCmpPartialEqSerializedError.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.error.SerializedError.Insts.CoreCmpPartialEqSerializedError

namespace keystore2.error.SerializedError.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

recall cmp_spec (self other : error.SerializedError) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄

/-- info: 'keystore2.error.SerializedError.Insts.CoreCmpOrd.cmp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cmp_spec

end keystore2.error.SerializedError.Insts.CoreCmpOrd

namespace keystore2.error.SerializedError.Insts.CoreCmpPartialOrdSerializedError
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : error.SerializedError) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄

/-- info: 'keystore2.error.SerializedError.Insts.CoreCmpPartialOrdSerializedError.partial_cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_cmp_spec

end keystore2.error.SerializedError.Insts.CoreCmpPartialOrdSerializedError

namespace Keystore2Verify.Error
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

section IntoBinder
open alloc.ffi.c_str (CString)
open core.ffi.c_str (CStr)
open alloc.ffi.c_str.CString.Insts renaming CoreOpsDerefDerefCStr → cstringDeref

recall into_binder_message_fails (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (formats : anyhow.Error → Prop)
    (hser : AnyhowErrorToSerializedErrorContract walks root)
    (hcs : AnyhowErrorToCstringContract formats)
    (e : anyhow.Error) (hdrop : OwnedErrorDropReturns e)
    (hw : walks e) (er : Error)
    (hmsg : error.anyhow_error_to_cstring e = fail er) :
    error.into_binder e = fail er

/-- info: 'Keystore2Verify.Error.into_binder_message_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.Status,
 binder.StatusCode,
 error.anyhow_error_to_cstring,
 error.anyhow_error_to_serialized_error,
 log.Metadata,
 log.Record,
 log.max_level,
 binder.Status.new_service_specific_error,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 CString,
 CStr,
 core.option.Option.and_then,
 core.option.Option.as_deref,
 core.panic.location.Location,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log,
 CString.Insts.CoreOpsDerefDerefCStr.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms into_binder_message_fails

end IntoBinder

end Keystore2Verify.Error
