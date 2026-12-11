import Keystore2Verify.Specs.Defs.Error

namespace Keystore2Verify.Error
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open alloc.ffi.c_str (CString)
open core.ffi.c_str (CStr)
open alloc.ffi.c_str.CString.Insts renaming CoreOpsDerefDerefCStr → cstringDeref

/-- conditional: for an error `e` whose cause chain can be walked and whose formatting returns,
`into_binder` returns a Binder status whose service-specific code, as a client reads it (`code`),
is the wire code of the class of the root cause of `e`: the number of a keystore2 `Rc` or `Km`
error, `PERMISSION_DENIED` (6) for an SELinux permission denial, `SYSTEM_ERROR` (4) otherwise. The
message of the status is not stated (message text not specified, idealisation I6).
Hypotheses: the contracts of `anyhow_error_to_serialized_error` and `anyhow_error_to_cstring`; the
assumptions about logging (the `warn!` that `anyhow_error_to_cstring` reaches for a message with a
NUL byte), `Option::as_deref`, the dereference of a `CString` and
`Status::new_service_specific_error`; `walks e`, `formats e` and a wire code other than 0.
Domain: the drop of the owned error returns at error.rs:245-248 and the wire code is nonzero
(`hnz`). Code zero is excluded. A `Km` error
comes from `map_km_error` only for a negative service-specific code (error.rs:183-186) or from a
named `ErrorCode` constant other than `OK` (ErrorCode.aidl:38), and an `Rc` error from a
`ResponseCode` constant, none of which is 0 (ResponseCode.aidl:38-60).
Intent: doc comments error.rs:244 and error.rs:250-260; test `keystore_error_test`
(error/tests.rs:78-154), whose nested `Rc`, `Km` and SELinux errors reach the client with these
codes. -/
theorem into_binder_ok (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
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
    ∃ s, error.into_binder e = ok s ∧ code s = wireCode (root e) := by
  sorry

/-- conditional: when `anyhow_error_to_cstring` gives no message, `into_binder` returns the
status that `Status::new_service_specific_error` makes from the wire code of `e` and no message,
and the service-specific code of that status is the wire code. Hypotheses: the contract of
`anyhow_error_to_serialized_error` and `walks e`; the contract of `anyhow_error_to_cstring`, which
returns `ok none`; the assumptions about `Option::as_deref` and
`Status::new_service_specific_error`; a wire code other than 0.
Domain: the drop of the owned error returns at error.rs:245-248 and the wire code is nonzero
(`hnz`). Code zero is excluded. A `Km` error
comes from `map_km_error` only for a negative service-specific code (error.rs:183-186) or from a
named `ErrorCode` constant other than `OK` (ErrorCode.aidl:38), and an `Rc` error from a
`ResponseCode` constant, none of which is 0 (ResponseCode.aidl:38-60).
Intent: doc comment error.rs:244 and error.rs:250-260; the body error.rs:245-247. -/
theorem into_binder_no_message (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (formats : anyhow.Error → Prop) (code : binder.Status → Std.I32)
    (hser : AnyhowErrorToSerializedErrorContract walks root)
    (hcs : AnyhowErrorToCstringContract formats)
    (hder : CStringAsDerefSpec) (hnew : ExternalsMore.StatusServiceSpecificSpec code)
    (e : anyhow.Error) (hdrop : OwnedErrorDropReturns e)
    (hw : walks e) (hnz : wireCode (root e) ≠ 0#i32)
    (hmsg : error.anyhow_error_to_cstring e = ok none) :
    ∃ s, error.into_binder e = ok s ∧
      binder.Status.new_service_specific_error (wireCode (root e)) none = ok s ∧
      code s = wireCode (root e) := by
  sorry

/-- conditional: when `anyhow_error_to_cstring` gives the message `msg`, `into_binder` returns the
status that `Status::new_service_specific_error` makes from the wire code of `e` and the borrowed
message, and the service-specific code of that status is the wire code. The text of `msg` is not
stated (message text not specified, idealisation I6); the status carries its bytes. Hypotheses: the
contract of `anyhow_error_to_serialized_error` and `walks e`; the contract of
`anyhow_error_to_cstring`, which returns `ok (some msg)`; the assumptions about `Option::as_deref`,
the dereference of a `CString` (a `CStr` view `m` of the same bytes, observations `sBytes` and
`cBytes`) and `Status::new_service_specific_error`; a wire code other than 0.
Domain: the drop of the owned error returns at error.rs:245-248 and the wire code is nonzero
(`hnz`). Code zero is excluded. A `Km` error
comes from `map_km_error` only for a negative service-specific code (error.rs:183-186) or from a
named `ErrorCode` constant other than `OK` (ErrorCode.aidl:38), and an `Rc` error from a
`ResponseCode` constant, none of which is 0 (ResponseCode.aidl:38-60).
Intent: doc comment error.rs:244 and the body error.rs:245-247: the Binder status carries the error
message whenever `anyhow_error_to_cstring` gives one, with the wire code of error.rs:250-260. -/
theorem into_binder_message (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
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
      cBytes m = sBytes msg ∧ code s = wireCode (root e) := by
  sorry

/-- conditional: if `anyhow_error_to_cstring` fails with `er` (a formatting of `e` that panics),
`into_binder` fails with `er`: the panic passes on before the status is built. Hypotheses: the
contract of `anyhow_error_to_serialized_error` and `walks e` (the wire code is computed first);
the outcome of `anyhow_error_to_cstring`.
The owned error drop returns during unwinding.
Intent: the body error.rs:245-247: the message is built before `new_service_specific_error` is
called, and a panic in it is not caught. -/
theorem into_binder_message_fails (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (formats : anyhow.Error → Prop)
    (hser : AnyhowErrorToSerializedErrorContract walks root)
    (hcs : AnyhowErrorToCstringContract formats)
    (e : anyhow.Error) (hdrop : OwnedErrorDropReturns e)
    (hw : walks e) (er : Error)
    (hmsg : error.anyhow_error_to_cstring e = fail er) :
    error.into_binder e = fail er := by
  sorry

end Keystore2Verify.Error
