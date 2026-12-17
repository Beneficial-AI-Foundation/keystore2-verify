/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `keystore2::apc::{keystore2::apc::ApcManager}::is_supported`

`ApcManager::is_supported` returns `Ok true` exactly when the APC service lookup finds a service.

Source: "keystore2/src/apc.rs"
-/

namespace keystore2.apc.ApcManager
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::apc::{keystore2::apc::ApcManager}::is_supported`**

boundary(keystore2_apc_compat::ApcHal::try_get_service): the statement pins the outcome `o` of
the service lookup (one lookup, idealisation I3); which APC service the device has is ambient
state.
dropped effect: handle close. conditional: if `ApcHal::try_get_service` returns `o`, then
`is_supported` returns `Ok b`, where `b` is `true` exactly when a service was found. Hypothesis:
the outcome of `try_get_service`. In Rust the service handle in `o` is dropped at the end of the
call, which closes it; the translation runs no destructor, so the close is not stated (see "What
the model does not represent" in `formal/EXTRACTION.md`). -/
@[step]
theorem is_supported_spec (o : Option keystore2_apc_compat.ApcHal)
    (h : keystore2_apc_compat.ApcHal.try_get_service = ok o) :
    is_supported ⦃ (result : core.result.Result Bool anyhow.Error) =>
      ∃ b, result = .Ok b ∧ (b = true ↔ o ≠ none) ⦄ := by
  unfold is_supported
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h as ⟨o', ho⟩
  subst ho
  refine ⟨_, rfl, ?_⟩
  cases o' <;> simp

end keystore2.apc.ApcManager
