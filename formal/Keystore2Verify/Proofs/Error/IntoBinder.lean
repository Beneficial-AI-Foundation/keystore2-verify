/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Error
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::error::into_binder`

`into_binder` turns an `anyhow::Error` into the Binder status that a client of keystore2 receives:
a service-specific error whose code is the wire code of the root cause of the error, and whose
message is the error message when `anyhow_error_to_cstring` gives one.

Source: "keystore2/src/error.rs"
-/

namespace keystore2.error
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Error
open alloc.ffi.c_str (CString)
open core.ffi.c_str (CStr)

/-- **Spec theorem for `keystore2::error::into_binder`**

conditional: for an error `e` whose cause chain can be walked, `into_binder` returns a Binder
status whose service-specific code, as a client reads it (`code`), is the wire code of the class of
the root cause of `e`: the number of a keystore2 `Rc` or `Km` error, `PERMISSION_DENIED` (6) for an
SELinux permission denial, `SYSTEM_ERROR` (4) otherwise. When `anyhow_error_to_cstring` gives no
message, the status is the one that `Status::new_service_specific_error` makes from the wire code
and no message. When `anyhow_error_to_cstring` gives the message `msg`, the status is the one that
`Status::new_service_specific_error` makes from the wire code and the borrowed message: a `CStr`
view `m` of the same bytes (observations `sBytes` and `cBytes`). The text of `msg` is not stated
(message text not specified, idealisation I6); the status carries its bytes.
Hypotheses: `anyhow_error_to_serialized_error` and `binder::Status::new_service_specific_error`
are left opaque by extraction, so the wire-code mapping comes from
`AnyhowErrorToSerializedErrorContract` (with `walks e`) and the Binder status code comes from
`ExternalsMore.StatusServiceSpecificSpec`; the assumption about `Option::as_deref`
(`CStringAsDerefSpec`); a wire code other than 0; the call
`anyhow_error_to_cstring e` returns (under its contract `AnyhowErrorToCstringContract formats` this
holds when the logging calls return and the formatting of `e` returns, `formats e`; a formatting
that panics is the panic equation `into_binder_message_fails`). Only when that call gives a message:
the assumption about the dereference of a `CString` (`CStringDerefSpec`).
Domain: the drop of the owned error returns at error.rs:245-248 and the wire code is nonzero
(`hnz`). Code zero is excluded. A `Km` error
comes from `map_km_error` only for a negative service-specific code (error.rs:183-186) or from a
named `ErrorCode` constant other than `OK` (ErrorCode.aidl:38), and an `Rc` error from a
`ResponseCode` constant, none of which is 0 (ResponseCode.aidl:38-60).
Intent: doc comments error.rs:244 and error.rs:250-260; the body error.rs:245-247: the Binder status
carries the error message whenever `anyhow_error_to_cstring` gives one, with the wire code of
error.rs:250-260; test `keystore_error_test` (error/tests.rs:78-154), whose nested `Rc`, `Km` and
SELinux errors reach the client with these codes. -/
@[step]
theorem into_binder_spec (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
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
          cBytes m = sBytes msg) ⦄ := by
  have _ := hdrop
  unfold into_binder
  have h1 := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hser e hw)
  have hn := fun m => Keystore2Verify.StepAdapters.spec_with_eq
    (Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hnew (wireCode (root e)) m hnz))
  step as ⟨c, hc⟩
  subst hc
  step with Keystore2Verify.StepAdapters.spec_with_eq h_cstring as ⟨o, ho⟩
  cases o with
  | none =>
    have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hder.1
    step*
    subst_vars
    exact ⟨result_post1, fun _ => result_post, fun msg h => by simp [ho] at h⟩
  | some msg =>
    obtain ⟨m, hm, hbytes⟩ := hcd msg ho msg
    have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hder.2 msg m hm)
    step*
    subst_vars
    refine ⟨result_post1, fun h => by simp [ho] at h, fun msg' h => ?_⟩
    obtain rfl := Option.some.inj (Result.ok_injective (ho.symm.trans h))
    exact ⟨m, result_post, hbytes⟩

end keystore2.error

namespace Keystore2Verify.Error
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open alloc.ffi.c_str (CString)
open core.ffi.c_str (CStr)
open alloc.ffi.c_str.CString.Insts renaming CoreOpsDerefDerefCStr → cstringDeref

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
  have _ := hcs
  have _ := hdrop
  unfold error.into_binder
  simp [hser e hw, hmsg]

end Keystore2Verify.Error
