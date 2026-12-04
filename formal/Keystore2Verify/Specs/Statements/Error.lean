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

namespace Keystore2Verify.Error
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

section Error
open error.Error.Insts.CoreCmpPartialEqError renaming eq → errorEq
open error.Error.BinderTransaction renaming constructor → binderTransactionNew

recall Error_eq_different_variants (x y : error.Error)
    (h : error.Error.read_discriminant x ≠ error.Error.read_discriminant y) :
    errorEq x y = ok false

recall Error_eq_rc (a b : Std.I32)
    (hrc : ResponseCodeEqSpec) :
    ∃ r, errorEq (error.Error.Rc a) (error.Error.Rc b) = ok r ∧ (r = true ↔ a = b)

recall Error_eq_km (a b : Std.I32)
    (hec : ErrorCodeEqSpec) :
    ∃ r, errorEq (error.Error.Km a) (error.Error.Km b) = ok r ∧ (r = true ↔ a = b)

recall Error_eq_binder_number_differs (c c' : binder.ExceptionCode) (n n' : Std.I32)
    (h : n ≠ n') :
    errorEq (error.Error.Binder c n) (error.Error.Binder c' n') = ok false

recall Error_eq_binder_same_number (c c' : binder.ExceptionCode) (n : Std.I32)
    (hex : ExceptionCodeEqSpec) :
    ∃ r, errorEq (error.Error.Binder c n) (error.Error.Binder c' n) = ok r ∧
      (r = true ↔ c = c')

recall Error_eq_binder_transaction (s s' : binder.StatusCode) (hsc : StatusCodeEqSpec) :
    ∃ r, errorEq (error.Error.BinderTransaction s) (error.Error.BinderTransaction s') = ok r ∧
      (r = true ↔ s = s')

recall Error_BinderTransaction_constructor (s : binder.StatusCode) :
    binderTransactionNew s = ok (error.Error.BinderTransaction s)

end Error

section Sys

recall Error_sys : error.Error.sys = ok (error.Error.Rc 4#i32)

end Sys

section Perm
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode

recall Error_perm (h : ExternalsMore.KsResponseCodesSpec) :
    error.Error.perm = ok (error.Error.Rc 6#i32)

end Perm

section LogLevel

recall Error_log_level_rc (c : Std.I32) :
    error.Error.log_level (error.Error.Rc c) =
      ok (if c = 7#i32 then none else some log.Level.Error)

recall Error_log_level_km (c : Std.I32) :
    error.Error.log_level (error.Error.Km c) =
      ok (if c = (-26)#i32 ∨ c = (-67)#i32 then some log.Level.Info
        else some log.Level.Error)

recall Error_log_level_binder (c : binder.ExceptionCode) (n : Std.I32) :
    error.Error.log_level (error.Error.Binder c n) = ok (some log.Level.Error)

recall Error_log_level_binder_transaction (s : binder.StatusCode) :
    error.Error.log_level (error.Error.BinderTransaction s) = ok (some log.Level.Error)

end LogLevel

section FromRkpdError
open error.Error.Insts.CoreConvertFromError renaming «from» → errorFromRkpd
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode

recall Error_from_rkpd_transient (e : rkpd_client.Error)
    (he : e = rkpd_client.Error.RequestCancelled ∨ e = rkpd_client.Error.GetRegistrationFailed ∨
      e = rkpd_client.Error.RetryableTimeout)
    (h : ExternalsMore.KsResponseCodesSpec) :
    errorFromRkpd e = ok (error.Error.Rc 25#i32)

recall Error_from_rkpd_get_key_unknown (h : ExternalsMore.KsResponseCodesSpec) :
    errorFromRkpd (rkpd_client.Error.GetKeyFailed 1#i8) = ok (error.Error.Rc 25#i32)

recall Error_from_rkpd_get_key_permanent (h : ExternalsMore.KsResponseCodesSpec) :
    errorFromRkpd (rkpd_client.Error.GetKeyFailed 5#i8) = ok (error.Error.Rc 26#i32)

recall Error_from_rkpd_get_key_pending (h : ExternalsMore.KsResponseCodesSpec) :
    errorFromRkpd (rkpd_client.Error.GetKeyFailed 3#i8) = ok (error.Error.Rc 24#i32)

recall Error_from_rkpd_get_key_security_patch (h : ExternalsMore.KsResponseCodesSpec) :
    errorFromRkpd (rkpd_client.Error.GetKeyFailed 2#i8) = ok (error.Error.Rc 23#i32)

recall Error_from_rkpd_get_key_other (g : Std.I8)
    (h1 : g ≠ 1#i8) (h2 : g ≠ 2#i8) (h3 : g ≠ 3#i8) (h5 : g ≠ 5#i8)
    (h : ExternalsMore.KsResponseCodesSpec)
    (hmax : LogMaxLevelSpec) (hcmp : LogLevelPartialCmpSpec) (hloc : LogLocSpec)
    (hlog : LogPrivateApiLogSpec) :
    errorFromRkpd (rkpd_client.Error.GetKeyFailed g) = ok (error.Error.Rc 25#i32)

recall Error_from_rkpd_system_error (e : rkpd_client.Error)
    (he : e = rkpd_client.Error.StoreUpgradedKeyFailed ∨ e = rkpd_client.Error.Timeout) :
    errorFromRkpd e = ok (error.Error.Rc 4#i32)

recall Error_from_rkpd_binder_transaction (s : binder.StatusCode) :
    errorFromRkpd (rkpd_client.Error.BinderTransaction s) =
      ok (error.Error.BinderTransaction s)

recall Error_from_rkpd_too_many_operations (h : ExternalsMore.KsResponseCodesSpec) :
    errorFromRkpd rkpd_client.Error.TooManyConcurrentOperations =
      ok (error.Error.Rc 18#i32)

end FromRkpdError

section FromPostProcessorError
open error.Error.Insts.CoreConvertFromPostProcessorError
  renaming «from» → errorFromPostProcessor

recall Error_from_post_processor (s : postprocessor_client.PostProcessorError) :
    errorFromPostProcessor s = ok (error.Error.BinderTransaction s)

end FromPostProcessorError

section MapBinderStatusCode
open Aeneas.Std.core.result.Result renaming Ok → rOk, Err → rErr

recall map_binder_status_code_ok {T : Type} (t : T) :
    error.map_binder_status_code
      (rOk t : core.result.Result T binder.StatusCode) =
      ok (rOk t)

recall map_binder_status_code_err {T : Type} (s : binder.StatusCode) :
    error.map_binder_status_code
      (rErr s : core.result.Result T binder.StatusCode) =
      ok (rErr (error.Error.BinderTransaction s))

end MapBinderStatusCode

section LogClientError
open core.cmp.PartialOrd.le renaming trait_default → leTraitDefault
open log.Level.Insts renaming CoreCmpPartialOrdLevelFilter → levelFilterOrd

recall log_client_error_none (e : anyhow.Error) :
    error.log_client_error none e = ok ()

recall log_client_error_some_filtered (l : log.Level) (e : anyhow.Error) (u : Std.U32)
    (lf : log.LevelFilter)
    (huid : binder.ThreadState.get_calling_uid = ok u)
    (hfilt : leTraitDefault levelFilterOrd l log.STATIC_MAX_LEVEL = ok false ∨
      (leTraitDefault levelFilterOrd l log.STATIC_MAX_LEVEL = ok true ∧ log.max_level = ok lf ∧
        leTraitDefault levelFilterOrd l lf = ok false)) :
    error.log_client_error (some l) e = ok ()

recall log_client_error_some_logged (formats : anyhow.Error → Prop) (l : log.Level)
    (e : anyhow.Error) (u : Std.U32) (lf : log.LevelFilter)
    (huid : binder.ThreadState.get_calling_uid = ok u)
    (hstatic : leTraitDefault levelFilterOrd l log.STATIC_MAX_LEVEL = ok true)
    (hmax : log.max_level = ok lf) (hle : leTraitDefault levelFilterOrd l lf = ok true)
    (hloc : LogLocSpec) (hlog : LogPrivateApiLogSpec) (hfmt : formats e) :
    error.log_client_error (some l) e = ok ()

end LogClientError

section IntoBinder
open alloc.ffi.c_str (CString)
open core.ffi.c_str (CStr)
open alloc.ffi.c_str.CString.Insts renaming CoreOpsDerefDerefCStr → cstringDeref

recall into_binder_ok (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (formats : anyhow.Error → Prop) (code : binder.Status → Std.I32)
    (sBytes : CString → List Std.U8) (cBytes : CStr → List Std.U8)
    (hser : AnyhowErrorToSerializedErrorContract walks root)
    (hcs : AnyhowErrorToCstringContract formats)
    (hmax : LogMaxLevelSpec) (hcmp : LogLevelPartialCmpSpec) (hloc : LogLocSpec)
    (hlog : LogPrivateApiLogSpec)
    (hder : CStringAsDerefSpec) (hcd : CStringDerefSpec sBytes cBytes)
    (hnew : ExternalsMore.StatusServiceSpecificSpec code)
    (e : anyhow.Error) (hdrop : OwnedErrorDropReturns e)
    (hw : walks e) (hf : formats e) (hnz : wireCode (root e) ≠ 0#i32) :
    ∃ s, error.into_binder e = ok s ∧ code s = wireCode (root e)

recall into_binder_no_message (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (formats : anyhow.Error → Prop) (code : binder.Status → Std.I32)
    (hser : AnyhowErrorToSerializedErrorContract walks root)
    (hcs : AnyhowErrorToCstringContract formats)
    (hder : CStringAsDerefSpec) (hnew : ExternalsMore.StatusServiceSpecificSpec code)
    (e : anyhow.Error) (hdrop : OwnedErrorDropReturns e)
    (hw : walks e) (hnz : wireCode (root e) ≠ 0#i32)
    (hmsg : error.anyhow_error_to_cstring e = ok none) :
    ∃ s, error.into_binder e = ok s ∧
      binder.Status.new_service_specific_error (wireCode (root e)) none = ok s ∧
      code s = wireCode (root e)

recall into_binder_message (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (formats : anyhow.Error → Prop) (code : binder.Status → Std.I32)
    (msg : CString) (sBytes : CString → List Std.U8) (cBytes : CStr → List Std.U8)
    (hser : AnyhowErrorToSerializedErrorContract walks root)
    (hcs : AnyhowErrorToCstringContract formats)
    (hder : CStringAsDerefSpec) (hcd : CStringDerefSpec sBytes cBytes)
    (hnew : ExternalsMore.StatusServiceSpecificSpec code)
    (e : anyhow.Error) (hdrop : OwnedErrorDropReturns e)
    (hw : walks e) (hnz : wireCode (root e) ≠ 0#i32)
    (hmsg : error.anyhow_error_to_cstring e = ok (some msg)) :
    ∃ m s, error.into_binder e = ok s ∧
      binder.Status.new_service_specific_error (wireCode (root e)) (some m) = ok s ∧
      cBytes m = sBytes msg ∧ code s = wireCode (root e)

recall into_binder_message_fails (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (formats : anyhow.Error → Prop)
    (hser : AnyhowErrorToSerializedErrorContract walks root)
    (hcs : AnyhowErrorToCstringContract formats)
    (e : anyhow.Error) (hdrop : OwnedErrorDropReturns e)
    (hw : walks e) (er : Error)
    (hmsg : error.anyhow_error_to_cstring e = fail er) :
    error.into_binder e = fail er

end IntoBinder

section SerializedError
open error.SerializedError.Insts
open CoreCloneClone renaming clone → serializedClone
open CoreCmpPartialEqSerializedError renaming eq → serializedEq
open CoreCmpOrd renaming cmp → serializedCmp
open CoreCmpPartialOrdSerializedError renaming partial_cmp → serializedPartialCmp

recall SerializedError_clone (x : error.SerializedError) : serializedClone x = ok x

recall SerializedError_eq (x y : error.SerializedError) :
    serializedEq x y = ok (decide (x = y))

recall SerializedError_cmp (x y : error.SerializedError) :
    serializedCmp x y = ok (compare x.val y.val)

recall SerializedError_partial_cmp (x y : error.SerializedError) :
    serializedPartialCmp x y = ok (some (compare x.val y.val))

end SerializedError

section ErrorToSerializedError

recall error_to_serialized_error_rc (c : Std.I32) :
    error.error_to_serialized_error (error.Error.Rc c) = ok c

recall error_to_serialized_error_km (c : Std.I32) :
    error.error_to_serialized_error (error.Error.Km c) = ok c

recall error_to_serialized_error_binder (c : binder.ExceptionCode) (n : Std.I32) :
    error.error_to_serialized_error (error.Error.Binder c n) = ok 4#i32

recall error_to_serialized_error_binder_transaction (s : binder.StatusCode) :
    error.error_to_serialized_error (error.Error.BinderTransaction s) = ok 4#i32

end ErrorToSerializedError

end Keystore2Verify.Error
