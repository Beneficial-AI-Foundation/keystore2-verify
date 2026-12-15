import Keystore2Verify.Specs.Defs.SuperKey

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

private def argUnit : core.fmt.rt.Argument := ()

private def argsUnit : core.fmt.Arguments := ()

/-- **Spec theorem for `keystore2::super_key::{keystore2::super_key::SuperKeyManager}::log_status_of_unlocked_device_required_keys`**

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
  obtain ⟨c1, hc1⟩ := hcmp log.Level.Info log.STATIC_MAX_LEVEL
  have hle1 : ∃ b, core.cmp.PartialOrd.le.trait_default
      log.Level.Insts.CoreCmpPartialOrdLevelFilter log.Level.Info log.STATIC_MAX_LEVEL = ok b := by
    simp only [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
      core.cmp.PartialOrd.le_body, hc1, bind_tc_ok]
    exact ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ := hle1
  have hnd : core.fmt.rt.Argument.new_debug utils.AndroidUserId.Insts.CoreFmtDebug user =
      ok argUnit := rfl
  have hdisp : ∀ s, core.fmt.rt.Argument.new_display
      (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay) s = ok argUnit := fun _ => rfl
  have hargs : ∀ a1 a2, core.fmt.Arguments.new
      (Array.make 48#usize [
        38#u8, 85#u8, 110#u8, 108#u8, 111#u8, 99#u8, 107#u8, 101#u8,
        100#u8, 68#u8, 101#u8, 118#u8, 105#u8, 99#u8, 101#u8, 82#u8,
        101#u8, 113#u8, 117#u8, 105#u8, 114#u8, 101#u8, 100#u8, 32#u8,
        115#u8, 117#u8, 112#u8, 101#u8, 114#u8, 32#u8, 107#u8, 101#u8,
        121#u8, 115#u8, 32#u8, 102#u8, 111#u8, 114#u8, 32#u8, 192#u8, 5#u8,
        32#u8, 97#u8, 114#u8, 101#u8, 32#u8, 192#u8, 0#u8
        ]) (Array.make 2#usize [ a1, a2 ]) = ok argsUnit := fun _ _ => rfl
  unfold log_status_of_unlocked_device_required_keys
  cases b1 with
  | false =>
    cases entry.unlocked_device_required_symmetric <;> cases entry.biometric_unlock <;>
      simp [core.option.Option.is_some, hb1]
  | true =>
    obtain ⟨hmax, hlog_spec⟩ := h_log hb1
    obtain ⟨lf, hlf⟩ := hmax
    obtain ⟨c2, hc2⟩ := hcmp log.Level.Info lf
    have hle2 : ∃ b, core.cmp.PartialOrd.le.trait_default
        log.Level.Insts.CoreCmpPartialOrdLevelFilter log.Level.Info lf = ok b := by
      simp only [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
        core.cmp.PartialOrd.le_body, hc2, bind_tc_ok]
      exact ⟨_, rfl⟩
    obtain ⟨b2, hb2⟩ := hle2
    cases b2 with
    | false =>
      cases entry.unlocked_device_required_symmetric <;> cases entry.biometric_unlock <;>
        simp [core.option.Option.is_some, hb1, hlf, hb2]
    | true =>
      obtain ⟨⟨l, hl⟩, hlog'⟩ := hlog_spec lf hlf hb2
      cases entry.unlocked_device_required_symmetric <;> cases entry.biometric_unlock <;>
        (simp [core.option.Option.is_some, hb1, hlf, hb2, hnd, hdisp, hargs, hl];
         rw [hlog']; simp)

end keystore2.super_key.SuperKeyManager
