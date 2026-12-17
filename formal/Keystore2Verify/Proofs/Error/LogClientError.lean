import Keystore2Verify.Specs.Defs.Error
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Utils.AppUid

/-!
# Spec theorem for `keystore2::error::log_client_error`

`log_client_error` logs an error that is returned to a client, at the level that the error log
level policy gives (no level: no log). The function has no result, and log events are not
specified, so the statement only says that it returns.

Source: "keystore2/src/error.rs"
-/

namespace keystore2.error
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals

/-- **Spec theorem for `keystore2::error::log_client_error`**

termination only: the function only logs, and log events are not specified (idealisation I6).
conditional: `log_client_error` returns `()`. With no level, in the Rust source this path returns
before `AppUid::calling` is called. With a level `l`, the calling uid is read, and `log!` compares
`l` with the two filters: the static maximum level (`STATIC_MAX_LEVEL`), and, only when `l` passes
it, the runtime maximum level `lf` that `log::max_level` returns (one read, idealisation I3). A
level that a filter rejects returns before the record is built or rendered, so the error `e` is
not formatted. A level that passes both filters hands the record `"{e:?} for {uid:?}"` to the
global logger, which renders it when it writes it: the `Debug` text of `e` (its message, the
messages of its causes, its backtrace), which can panic when a `Display` of a cause panics.
Only on that path, `formats e` observes that this rendering of `e` returns normally; the text is
not stated. The translation erases the arguments of the record (`core::fmt::Arguments` is `Unit`,
idealisation I10): its result does not depend on `e`, and the rendering is not in the model. So a
rendering that panics, which makes the Rust call panic, is not represented, and nothing is stated
about it; on the path where `level = some l` and `l` passes both filters, this statement covers the
runs in which the rendering of `e` returns. With no level, or with a level that a filter rejects,
the call returns `()` without the formatter and the statement covers every `e`. The rendering of
the uid (a derived `Debug` of an integer) and the logger itself are covered by the assumptions
about `log` in `Externals.lean`.
Hypotheses: only with a level `l`: the call that reads the calling uid returns, and the comparison
of `l` with `STATIC_MAX_LEVEL` returns. Only when, in addition, `l` passes `STATIC_MAX_LEVEL`: the
assumption `LogMaxLevelSpec` for the read of the runtime level, and the comparison of `l` with the
level `lf` that this read returns returns. Only when, in addition, `l` passes `lf`: the assumptions
about `loc` and `log`, and the observation `formats` of the rendering, at `e`.
Domain: when `level = some l` and `l` passes both `STATIC_MAX_LEVEL` and the runtime level, errors
`e` whose rendering `{e:?}` returns; with no level, or a level that a filter rejects, every error
`e`, because that path does not call the formatter; call sites: error.rs:69 (the `log!` of
`log_client_error`, reached through the macro `log_client_err!`).
Intent: the doc comment of `log_client_error` (error.rs:65: the error is logged according to the
error log level policy; the function has no result); the code error.rs:66-70. -/
@[step]
theorem log_client_error_spec (formats : anyhow.Error → Prop) (level : Option log.Level)
    (e : anyhow.Error)
    (h_uid : ∀ l, level = some l → binder.ThreadState.get_calling_uid ⦃ fun _ => True ⦄)
    (h_log : ∀ l, level = some l →
      core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter l
          log.STATIC_MAX_LEVEL ⦃ fun _ => True ⦄ ∧
      (core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter l
          log.STATIC_MAX_LEVEL = ok true →
        LogMaxLevelSpec ∧
        ∀ lf, log.max_level = ok lf →
          core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter l
              lf ⦃ fun _ => True ⦄ ∧
          (core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter l
              lf = ok true →
            LogLocSpec ∧ LogPrivateApiLogSpec ∧ formats e))) :
    log_client_error level e ⦃ (result : Unit) =>
      result = () ⦄ := by
  unfold log_client_error
  cases level with
  | none => simp
  | some l =>
    obtain ⟨u, hu, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp (h_uid l rfl)
    obtain ⟨hcmp1, h1⟩ := h_log l rfl
    obtain ⟨b, hb, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hcmp1
    unfold utils.AppUid.calling
    simp only [hu, bind_ok, lift, hb]
    cases b with
    | false => simp
    | true =>
      obtain ⟨⟨lf, hlf⟩, h2⟩ := h1 hb
      obtain ⟨hcmp2, h3⟩ := h2 lf hlf
      obtain ⟨b1, hb1, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hcmp2
      simp only [hlf, bind_ok, hb1]
      cases b1 with
      | false => simp
      | true =>
        obtain ⟨⟨loc, hloc⟩, hlog, _⟩ := h3 hb1
        have hnd : ∀ {T : Type} (i : core.fmt.Debug T) (x : T),
            core.fmt.rt.Argument.new_debug i x = ok (id () : core.fmt.rt.Argument) :=
          fun _ _ => rfl
        have han : ∀ {N M : Usize} (x : Array U8 N) (y : Array core.fmt.rt.Argument M),
            core.fmt.Arguments.new x y = ok (id () : core.fmt.Arguments) :=
          fun _ _ => rfl
        simp only [↓reduceIte, hnd, han, bind_ok, hloc]
        rw [hlog]
        simp

end keystore2.error
