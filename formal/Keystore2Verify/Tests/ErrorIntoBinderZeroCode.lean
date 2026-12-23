/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Error.IntoBinder

/-!
# Regression test: `error::into_binder` covers wire code 0

The previous `into_binder_spec` required `wireCode (root e) ≠ 0#i32`, leaving returning runs with
`Error::Rc(ResponseCode(0))` or `Error::Km(ErrorCode(0))` outside its precondition. Dropping that
restriction from `StatusServiceSpecificAssumption` and `into_binder_spec` covers wire code 0.
-/

namespace Keystore2Verify.Tests.ErrorIntoBinderZeroCode
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Error
open alloc.ffi.c_str (CString)
open core.ffi.c_str (CStr)

/-- An error whose root cause is `Error::Rc 0` failed the previous `hnz` precondition. -/
theorem old_pre_rejects_zero_code (root : anyhow.Error → ErrRoot) (e : anyhow.Error)
    (hroot : root e = .ks (.Rc 0#i32)) :
    ¬ (wireCode (root e) ≠ 0#i32) := by
  rw [hroot]
  simp only [wireCode, not_not]

/-- Under the strengthened `into_binder_spec`, the same `Error::Rc 0` input is accepted and
produces a Binder status with observed wire code `0`. -/
theorem new_spec_accepts_zero_code
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (code : binder.Status → Std.I32)
    (sBytes : CString → List Std.U8) (cBytes : CStr → List Std.U8)
    (hser : AnyhowErrorToSerializedErrorContract walks root)
    (hder : CStringAsDerefSpec) (hnew : ExternalsMore.StatusServiceSpecificSpec code)
    (e : anyhow.Error) (hdrop : OwnedErrorDropReturns e)
    (hw : walks e) (hroot : root e = .ks (.Rc 0#i32))
    (h_cstring : error.anyhow_error_to_cstring e ⦃ fun _ => True ⦄)
    (hcd : ∀ msg, error.anyhow_error_to_cstring e = ok (some msg) →
      CStringDerefSpec sBytes cBytes) :
    error.into_binder e ⦃ (result : binder.Status) =>
      code result = 0#i32 ∧
      (error.anyhow_error_to_cstring e = ok none →
        binder.Status.new_service_specific_error 0#i32 none = ok result) ⦄ :=
  WP.spec_mono
    (error.into_binder_spec walks root code sBytes cBytes hser hder hnew e hdrop hw h_cstring hcd)
    fun _ ⟨hc, hnone, _⟩ => by
      rw [hroot] at hc hnone
      exact ⟨hc, hnone⟩

/-- Concrete model witnessing that all external-contract shapes of `into_binder_spec` hold jointly
at an error whose root cause has wire code `0`. -/
theorem premises_satisfiable :
    ∃ (root : ErrRoot → ErrRoot) (ser : ErrRoot → Result Std.I32)
      (deref : List Std.U8 → Result (List Std.U8))
      (as_deref : Option (List Std.U8) → Result (Option (List Std.U8)))
      (new : Std.I32 → Option (List Std.U8) → Result Std.I32),
      AnyhowErrorToSerializedErrorAssumption (fun _ => True) root ser ∧
      CStringDerefAssumption id id deref ∧
      AsDerefAssumption deref as_deref ∧
      ExternalsMore.StatusServiceSpecificAssumption id new ∧
      root (.ks (.Rc 0#i32)) = .ks (.Rc 0#i32) ∧
      new 0#i32 none = ok 0#i32 :=
  ⟨id, fun e => ok (wireCode e), ok,
    fun o => match o with | none => ok none | some x => ok (some x),
    fun c _ => ok c,
    fun _ _ => rfl, fun x => ⟨x, rfl, rfl⟩,
    ⟨rfl, fun _ _ h => by simp only [ok.injEq] at h; subst h; rfl⟩,
    fun c _ => ⟨c, rfl, rfl⟩, rfl, rfl⟩

end Keystore2Verify.Tests.ErrorIntoBinderZeroCode
