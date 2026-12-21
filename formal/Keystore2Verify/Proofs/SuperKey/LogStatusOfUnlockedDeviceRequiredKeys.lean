/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `SuperKeyManager::log_status_of_unlocked_device_required_keys`

`log_status_of_unlocked_device_required_keys` makes one `info!` macro invocation about the state of
the unlocked-device-required keys of a user, which emits a log record only when `Info` passes both
log filters. The statement says only that it returns `()`, because the translation does not model
the log output.

Source: "keystore2/src/super_key.rs"
-/

namespace keystore2.super_key.SuperKeyManager
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals

private theorem ite_ite_ok_spec {α : Type _} {p q : Prop} [Decidable p] [Decidable q]
    (s1 s2 s3 s4 : α) :
    (if p then if q then ok s1 else ok s2 else if q then ok s3 else ok s4) ⦃ _ => True ⦄ := by
  split <;> split <;> step*

/-- **Spec theorem for
`keystore2::super_key::{keystore2::super_key::SuperKeyManager}::
log_status_of_unlocked_device_required_keys`**

termination only: the function only logs, and log events are not specified (idealisation I6).
conditional: the function returns `()` for every user and every `UserSuperKeys`; the entry is
not changed (the Rust takes `&UserSuperKeys`). The text that the Rust logs depends on whether
`unlocked_device_required_symmetric` and `biometric_unlock` are `Some`; the translation does not
model the log output, so the statement does not give it. The `info!` macro compares `Info` with
the static maximum level (`STATIC_MAX_LEVEL`), then reads the runtime maximum level with
`log::max_level` and compares `Info` with it; only when both comparisons pass does it call `loc` and
`log`.
Hypotheses: the assumption `LogLevelPartialCmpSpec` for the level comparisons. Only when `Info`
passes `STATIC_MAX_LEVEL`: the assumption `LogMaxLevelSpec` for the read of the runtime level. Only
when, in addition, `Info` passes the level `lf` that this read returns: the assumptions
`LogLocSpec` and `LogPrivateApiLogSpec` for the logging call.
Intent: the code super_key.rs:984-997 (one `info!` macro invocation, emitting a log only when
`Info` passes both filters, no other effect). -/
@[step]
theorem log_status_of_unlocked_device_required_keys_spec
    (user : utils.AndroidUserId) (entry : UserSuperKeys) (hcmp : LogLevelPartialCmpSpec)
    (h_log : core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
        log.Level.Info log.STATIC_MAX_LEVEL = ok true →
      LogMaxLevelSpec ∧
      ∀ lf, log.max_level = ok lf →
        core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
          log.Level.Info lf = ok true →
        LogLocSpec ∧ LogPrivateApiLogSpec) :
    log_status_of_unlocked_device_required_keys user entry ⦃ (result : Unit) =>
      result = () ⦄ := by
  unfold log_status_of_unlocked_device_required_keys
  apply WP.spec_bind (ite_ite_ok_spec _ _ _ _)
  intro status _
  step with Keystore2Verify.StepAdapters.spec_with_eq
    (Keystore2Verify.StepAdapters.le_level_spec hcmp log.Level.Info log.STATIC_MAX_LEVEL)
    as ⟨b2, hb2⟩
  cases b2
  · step*
  · simp only [↓reduceIte]
    obtain ⟨hmax, hlog_spec⟩ := h_log hb2
    step with Keystore2Verify.StepAdapters.spec_with_eq
      (Keystore2Verify.StepAdapters.max_level_spec hmax) as ⟨lf, hlf⟩
    step with Keystore2Verify.StepAdapters.spec_with_eq
      (Keystore2Verify.StepAdapters.le_level_spec hcmp log.Level.Info lf) as ⟨b3, hb3⟩
    cases b3
    · step*
    · simp only [↓reduceIte]
      obtain ⟨hloc, hpriv⟩ := hlog_spec lf hlf hb3
      step*

end keystore2.super_key.SuperKeyManager
