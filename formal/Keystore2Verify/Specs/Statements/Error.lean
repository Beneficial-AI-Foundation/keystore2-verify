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

end keystore2.error.Error.Insts.CoreCmpPartialEqError

namespace keystore2.error.Error.BinderTransaction
open Aeneas Aeneas.Std Result

recall constructor_spec (sc : binder.StatusCode) :
    error.Error.BinderTransaction.constructor sc ⦃ (result : error.Error) =>
      result = error.Error.BinderTransaction sc ⦄

end keystore2.error.Error.BinderTransaction

namespace keystore2.error.Error
open Aeneas Aeneas.Std Result
open Keystore2Verify

recall sys_spec :
    sys ⦃ (result : error.Error) =>
      result = error.Error.Rc 4#i32 ⦄

recall perm_spec (h : ExternalsMore.KsResponseCodesSpec) :
    perm ⦃ (result : error.Error) =>
      result = error.Error.Rc 6#i32 ⦄

recall log_level_spec (self : error.Error) :
    log_level self ⦃ (result : Option log.Level) =>
      (∀ rc, self = .Rc rc → result = (if rc = 7#i32 then none else some log.Level.Error)) ∧
      (∀ ec, self = .Km ec →
        result = (if ec = (-26)#i32 ∨ ec = (-67)#i32 then some log.Level.Info
          else some log.Level.Error)) ∧
      (∀ c n, self = .Binder c n → result = some log.Level.Error) ∧
      (∀ s, self = .BinderTransaction s → result = some log.Level.Error) ⦄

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

end keystore2.error.Error.Insts.CoreConvertFromError

namespace keystore2.error.Error.Insts.CoreConvertFromPostProcessorError
open Aeneas Aeneas.Std Result

recall from_spec (e : postprocessor_client.PostProcessorError) :
    «from» e ⦃ (result : error.Error) =>
      result = error.Error.BinderTransaction e ⦄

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

recall error_to_serialized_error_spec (e : error.Error) :
    error_to_serialized_error e ⦃ (result : SerializedError) =>
      (∀ rcode, e = .Rc rcode → result = rcode) ∧
      (∀ ec, e = .Km ec → result = ec) ∧
      (∀ c n, e = .Binder c n → result = 4#i32) ∧
      (∀ s, e = .BinderTransaction s → result = 4#i32) ⦄

end keystore2.error

namespace keystore2.error.SerializedError.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : error.SerializedError) :
    clone self ⦃ (result : error.SerializedError) =>
      result = self ⦄

end keystore2.error.SerializedError.Insts.CoreCloneClone

namespace keystore2.error.SerializedError.Insts.CoreCmpPartialEqSerializedError
open Aeneas Aeneas.Std Result

recall eq_spec (self other : error.SerializedError) :
    eq self other ⦃ (result : Bool) =>
      result = decide (self = other) ⦄

end keystore2.error.SerializedError.Insts.CoreCmpPartialEqSerializedError

namespace keystore2.error.SerializedError.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

recall cmp_spec (self other : error.SerializedError) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄

end keystore2.error.SerializedError.Insts.CoreCmpOrd

namespace keystore2.error.SerializedError.Insts.CoreCmpPartialOrdSerializedError
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : error.SerializedError) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄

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

end IntoBinder

end Keystore2Verify.Error
