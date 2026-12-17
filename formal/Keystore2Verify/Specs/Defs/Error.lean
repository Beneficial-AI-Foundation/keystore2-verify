/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore

/-!
# Definitions for the statements about `error.rs`

Assumptions about the equality functions of the four types that `keystore2::error::Error`
wraps. Nothing here is an axiom.
-/

namespace Keystore2Verify.Error
open Aeneas Aeneas.Std Result keystore2
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.Insts
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open ErrorCode.ErrorCode.Insts
open binder.StatusCode.Insts binder.ExceptionCode.Insts
open keystore2.core.option.Option renaming as_deref → optionAsDeref
open alloc.ffi.c_str.CString.Insts renaming CoreOpsDerefDerefCStr → cstringDeref

/-- An `eq` function never panics and returns `true` exactly when its two arguments are equal.
Domain: every two values of the type; call sites: all translated uses (not restricted). -/
def EqAssumption {A : Type} (eq : A → A → Result Bool) : Prop :=
  ∀ a b, ∃ r, eq a b = ok r ∧ (r = true ↔ a = b)

/-- Assumption about an external function: `ResponseCode::eq` (`PartialEq` on the AIDL enum
`android_system_keystore2::ResponseCode`).
It never panics and returns `true` exactly when the two codes are equal. Source: the AIDL stand-in
declares `ResponseCode` with `declare_binder_enum!` (fvs-harness/binder/src/lib.rs:463-471), a
newtype over `i32` with a derived `PartialEq`; the translated use is the derived `PartialEq` of
`keystore2::error::Error` (error.rs:49).
Domain: every two response codes; call sites: all translated uses (not restricted). -/
def ResponseCodeEqSpec : Prop :=
  EqAssumption CoreCmpPartialEqResponseCode.eq

/-- Assumption about an external function: `ErrorCode::eq` (`PartialEq` on the AIDL enum
`android_hardware_security_keymint::ErrorCode`).
It never panics and returns `true` exactly when the two codes are equal. Source: the AIDL stand-in
declares `ErrorCode` with `declare_binder_enum!` (fvs-harness/binder/src/lib.rs:463-471), a
newtype over `i32` with a derived `PartialEq`; the translated use is the derived `PartialEq` of
`keystore2::error::Error` (error.rs:49).
Domain: every two error codes; call sites: all translated uses (not restricted). -/
def ErrorCodeEqSpec : Prop :=
  EqAssumption CoreCmpPartialEqErrorCode.eq

/-- Assumption about an external function (`StatusCode::eq`, register record
`ks2-ext-binder-statuscode-insts-corecmppartialeqstatuscode-eq`).
It never panics and returns `true` exactly when the two status codes are equal. Source: the Binder
stand-in derives `PartialEq` for the fieldless enum `StatusCode`
(fvs-harness/binder/src/lib.rs:23-25); the translated use is the derived `PartialEq` of
`keystore2::error::Error` (error.rs:49).
Domain: every two status codes; call sites: all translated uses (not restricted). -/
def StatusCodeEqSpec : Prop :=
  EqAssumption CoreCmpPartialEqStatusCode.eq

/-- Assumption about an external function (`ExceptionCode::eq`, register record
`ks2-ext-binder-exceptioncode-insts-corecmppartialeqexceptioncode-eq`).
It never panics and returns `true` exactly when the two exception codes are equal. Source: the
Binder stand-in derives `PartialEq` for the fieldless enum `ExceptionCode`
(fvs-harness/binder/src/lib.rs:56-58); the translated use is the derived `PartialEq` of
`keystore2::error::Error` (error.rs:49).
Domain: every two exception codes; call sites: all translated uses (not restricted). -/
def ExceptionCodeEqSpec : Prop :=
  EqAssumption CoreCmpPartialEqExceptionCode.eq

/-- `as_deref` returns `None` for `None`, and `Some` of the dereferenced value for `Some x`
when `deref x` returns a value.
Domain: every option and dereference `deref`; call sites: all translated uses (not restricted). -/
def AsDerefAssumption {T U : Type} (deref : T → Result U)
    (as_deref : Option T → Result (Option U)) : Prop :=
  as_deref none = ok none ∧ ∀ x y, deref x = ok y → as_deref (some x) = ok (some y)

/-- Assumption about an external function (`Option::as_deref` at `CString`, register record
`ks2-ext-core-option-option-as-deref`). It returns `None` for `None`, and `Some` of the
dereferenced string for `Some`. With `CStringDerefSpec` the dereference always returns, so a
present message is never dropped.
Source: `core/src/option.rs`, `Option::as_deref` (`self.as_ref().map(|t| t.deref())`).
Domain: `Option<CString>`; call sites: error.rs:247. -/
def CStringAsDerefSpec : Prop :=
  AsDerefAssumption cstringDeref.deref (optionAsDeref cstringDeref)

/-- Assumption about an external function, over the dereference `deref` of a C string and the
observations `sBytes` (the bytes of a `CString`, with the final NUL) and `cBytes` (the bytes of a
`CStr`, with the final NUL): the call never panics and returns a view of the same bytes.
Domain: every `CString`; call sites: error.rs:247 (through `CStringDerefSpec`). -/
def CStringDerefAssumption {S C : Type} (sBytes : S → List Std.U8) (cBytes : C → List Std.U8)
    (deref : S → Result C) : Prop :=
  ∀ x, ∃ y, deref x = ok y ∧ cBytes y = sBytes x

/-- Assumption about an external function: `Deref<Target = CStr>` of `CString` (register record
`ks2-ext-alloc-ffi-c-str-cstring-insts-coreopsderefderefcstr-deref`). It is
`CStringDerefAssumption` at the extracted symbol. Source: `alloc/src/ffi/c_str.rs`, `Deref for
CString` (`CStr::from_bytes_with_nul_unchecked(self.as_bytes_with_nul())`). The translation passes
it to `Option::as_deref` at error.rs:247 and calls it nowhere else.
Domain: every `CString`; call sites: all translated uses (not restricted). -/
def CStringDerefSpec (sBytes : alloc.ffi.c_str.CString → List Std.U8)
    (cBytes : core.ffi.c_str.CStr → List Std.U8) : Prop :=
  CStringDerefAssumption sBytes cBytes cstringDeref.deref

open Keystore2Verify.Externals

/-! ## The two opaque helpers of `into_binder`

`into_binder` (error.rs:245-248) sends an error to a client as a Binder status: the wire code comes
from `anyhow_error_to_serialized_error` and the message from `anyhow_error_to_cstring`. The
translation keeps both opaque. The contracts below state what `into_binder` needs from them. -/

/-- The wire code of an error whose root cause has the class `c`, as the doc comment of
`SerializedError` (error.rs:250-260) gives it: a keystore2 `Rc` or `Km` error keeps its number, a
`Binder` or `BinderTransaction` error gives `SYSTEM_ERROR` (4), an SELinux `PermissionDenied`
gives `PERMISSION_DENIED` (6), and any other root cause gives `SYSTEM_ERROR` (4). The numbers are
those of ResponseCode.aidl. -/
def wireCode : ErrRoot → Std.I32
  | .ks (.Rc rc) => rc
  | .ks (.Km ec) => ec
  | .ks _ => 4#i32
  | .selinux .PermissionDenied => 6#i32
  | _ => 4#i32

/-- The shape of the contract of `anyhow_error_to_serialized_error`, over the observations `walks`
and `root` of an error and the function `f`: for an error whose cause chain can be walked
(`walks e`), the call returns the wire code of the class of its root cause.
`walks e` says that walking the cause chain of `e` with `source`, from `e` to its last cause,
returns normally in finitely many steps and gives the same causes on every walk; `root e` is the
class of that last cause. An error outside `walks` has no root cause that one value names: nothing
is stated about it.
Domain: errors whose cause chain can be walked; call sites: error.rs:246 (through
`AnyhowErrorToSerializedErrorContract`). -/
def AnyhowErrorToSerializedErrorAssumption {Err : Type} (walks : Err → Prop)
    (root : Err → ErrRoot) (f : Err → Result Std.I32) : Prop :=
  ∀ e, walks e → f e = ok (wireCode (root e))

/-- Unproved assumption about keystore2 code: `anyhow_error_to_serialized_error` (error.rs:276-288,
record `ks2-ext-error-anyhow-error-to-serialized-error`; opaque in the translation). It is
`AnyhowErrorToSerializedErrorAssumption` at the opaque function: for an error whose cause chain can
be walked, the call returns `wireCode (root e)`. The function takes `e.root_cause()`, which is
`self.chain().last().unwrap()` in `anyhow` 1.0.102 (src/error.rs): the walk of the cause chain to
its end. Then it downcasts the root cause to `keystore2::error::Error` (`error_to_serialized_error`:
`Rc` and `Km` keep their number, the Binder variants give `SYSTEM_ERROR`) and to
`keystore2_selinux::Error` (`PermissionDenied` gives `PERMISSION_DENIED`), and gives `SYSTEM_ERROR`
for anything else. The wire code decides what the client of a keystore2 service sees; a wrong code
can turn a permission denial into another error.
Intent: doc comment error.rs:250-260 (`SerializedError`); test `keystore_error_test`
(error/tests.rs:78-154: nested `Rc` and `Km` errors keep their code, a nested SELinux permission
error gives `PERMISSION_DENIED`, any other root cause `SYSTEM_ERROR`).
Domain: errors whose cause chain can be walked; call sites: error.rs:246. -/
def AnyhowErrorToSerializedErrorContract (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot) : Prop :=
  AnyhowErrorToSerializedErrorAssumption walks root error.anyhow_error_to_serialized_error

/-- The shape of the contract of `anyhow_error_to_cstring`, over the observation `formats` of an
error and the function `f`: when the logging calls return (the assumptions about `log` in
`Externals.lean`), the call returns, with or without a message, for an error whose formatting
returns (`formats e`). The message is not stated (idealisation I6).
`formats e` says that formatting `e` with `{e:?}` (its message, the messages of its causes and its
backtrace) returns normally: a `Display` of a cause can panic or fail, and the capture of a
backtrace can wait on a lock, so the formatting of an arbitrary error need not return.
Domain: errors whose formatting returns; call sites: error.rs:247 (through
`AnyhowErrorToCstringContract`). -/
def AnyhowErrorToCstringAssumption {Err S : Type} (formats : Err → Prop)
    (f : Err → Result (Option S)) : Prop :=
  LogMaxLevelSpec → LogLevelPartialCmpSpec → LogLocSpec → LogPrivateApiLogSpec →
    ∀ e, formats e → ∃ o, f e = ok o

/-- Unproved assumption about keystore2 code: `anyhow_error_to_cstring` (error.rs:234-242; opaque in
the translation since its `format!` is data-bearing). It is `AnyhowErrorToCstringAssumption` at the
opaque function: when the logging calls return, the call returns `Some` of the formatted error, or
`None` after the `warn!` of error.rs:238 when the text has a NUL byte, for an error whose formatting
`format!("{e:?}")` returns (`formats e`). The text of the message is not stated (idealisation I6).
A formatting that panics makes the call panic, and `into_binder` passes the panic on before it
builds the status (`into_binder_message_fails`). Idealisation: allocation never fails.
Intent: doc comment error.rs:230-233 (a message string for a service-specific error, `None` and a
warning when it has a NUL byte).
Domain: errors whose formatting returns; call sites: error.rs:247. -/
def AnyhowErrorToCstringContract (formats : anyhow.Error → Prop) : Prop :=
  AnyhowErrorToCstringAssumption formats error.anyhow_error_to_cstring

/-- The destructor of this owned dynamic error returns. Observe it with the extracted
`Option::and_then` on `None::<()>` and a closure whose sole move capture is `e`. On this branch
the library drops the closure without calling it. Its sole owned field therefore runs exactly the
drop of `e`, and the library returns `None` if that drop completes (core/src/option.rs:1539-1547).
The observation is made in the drop phase of this call, including unwinding after a panic.
The translation erases this destructor at error.rs:245-248. -/
def OwnedErrorDropReturns (e : anyhow.Error) : Prop :=
  keystore2.core.option.Option.and_then
    (⟨fun _ _ => ok none⟩ : core.ops.function.FnOnce anyhow.Error Unit (Option Unit))
    none e = ok none

end Keystore2Verify.Error
