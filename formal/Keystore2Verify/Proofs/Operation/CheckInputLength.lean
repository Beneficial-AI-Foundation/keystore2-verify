/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Operation
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `Operation::check_input_length`

`check_input_length` accepts an input of at most `MAX_RECEIVE_DATA` = 32768 bytes and rejects a
longer one with the keystore2 error `Rc(TOO_MUCH_DATA)`.

Source: "keystore2/src/operation.rs"
-/

namespace keystore2.operation.Operation
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Operation
open Keystore2Verify.SpecStyle

/-- **Spec theorem for
`keystore2::operation::{keystore2::operation::Operation}::check_input_length`**

conditional: an input of at most `MAX_RECEIVE_DATA` = 32768 bytes (including the empty input) is
accepted: `check_input_length` returns `Ok ()`. An input of more than 32768 bytes (32769 is the
smallest) is rejected with an error whose root cause is the keystore2 error `Rc(TOO_MUCH_DATA)`, the
code 21, with no context.
Hypotheses, only on the path where the input is longer than 32768 bytes: the assumption about the
`ResponseCode` constants (`KsResponseCodesSpec`), and the assumptions about
`anyhow::kind::Trait::new` (`AnyhowKindTraitNewSpec`) and `anyhow::__private::must_use`
(`AnyhowMustUseSpec`). The path that accepts the input calls none of them.
Intent: comment and body operation.rs:354-362 (an input longer than `MAX_RECEIVE_DATA` is rejected
with `TOO_MUCH_DATA`) and ResponseCode.aidl (`TOO_MUCH_DATA = 21`). -/
@[step]
theorem check_input_length_spec (root : anyhow.Error → ErrRoot) (data : Slice Std.U8)
    (hnew : 32768 < data.length → AnyhowKindTraitNewSpec root)
    (hmust : 32768 < data.length → AnyhowMustUseSpec)
    (hrc : 32768 < data.length → ExternalsMore.KsResponseCodesSpec) :
    check_input_length data ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok _ => data.length ≤ 32768
      | .Err e => 32768 < data.length ∧ root e = ErrRoot.ks (error.Error.Rc 21#i32) ⦄ := by
  unfold check_input_length operation.MAX_RECEIVE_DATA
  by_cases hlen : 32768 < data.length
  · have hgt : data.len > 32768#usize := by scalar_tac
    have hrc' := (hrc hlen).2.2.1
    unfold ExternalsMore.AidlConstAssumption at hrc'
    obtain ⟨e, he, hroot⟩ := hnew hlen () (error.Error.Rc 21#i32)
    have := hmust hlen
    unfold anyhow.kind.TraitKind.anyhow_kind.default
    simp only [hgt, ↓reduceIte]
    step with spec_eq_iff_ok.mpr hrc' as ⟨rc, hrc⟩
    subst hrc
    step with spec_eq_iff_ok.mpr he as ⟨x, hx⟩
    subst hx
    step as ⟨y, hy⟩
    subst hy
    exact ⟨hlen, hroot⟩
  · have hle : ¬ (data.len > 32768#usize) := by scalar_tac
    simp only [hle, ↓reduceIte]
    step*

end keystore2.operation.Operation
