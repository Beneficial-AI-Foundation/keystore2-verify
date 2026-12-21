/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Error
import Keystore2Verify.Proofs.Error.Error
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `keystore2::error::map_binder_status_code`

`map_binder_status_code` turns the `Err` of a Binder status code into the `BinderTransaction`
variant of `Error` and keeps an `Ok` value unchanged.

Source: "keystore2/src/error.rs"
-/

namespace keystore2.error
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::error::map_binder_status_code`**

exact: `map_binder_status_code` keeps an `Ok` value unchanged, and turns an `Err s` into an `Err`
of the `BinderTransaction` variant that wraps `s`. -/
@[step]
theorem map_binder_status_code_spec {T : Type} (r : core.result.Result T binder.StatusCode) :
    map_binder_status_code r ⦃ (result : core.result.Result T error.Error) =>
      match result with
      | .Ok v => r = .Ok v
      | .Err e => ∃ s, r = .Err s ∧ e = .BinderTransaction s ⦄ := by
  unfold map_binder_status_code
  cases r with
  | Ok v =>
    unfold core.result.Result.map_err
    step*
  | Err s =>
    simp only [core.result.Result.map_err,
      P.Insts.CoreOpsFunctionFnOnceTupleStatusCodeError.call_once]
    step*

end keystore2.error
