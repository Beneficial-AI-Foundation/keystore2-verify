import Keystore2Verify.Specs.Defs.Error

namespace Keystore2Verify.Error
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open core.cmp.PartialOrd.le renaming trait_default → leTraitDefault
open log.Level.Insts renaming CoreCmpPartialOrdLevelFilter → levelFilterOrd

/-- termination only: the function only logs, and log events are not specified (idealisation I6).
exact: `log_client_error` with no level returns `()`. In the Rust source this path returns
before `AppUid::calling` is called.
Intent: the doc comment of `log_client_error` (error.rs:65: the error is logged according to the
error log level policy; the function has no result). -/
theorem log_client_error_none (e : anyhow.Error) :
    error.log_client_error none e = ok () := by
  sorry

/-- termination only: the function only logs, and log events are not specified (idealisation I6).
conditional: `log_client_error` with a level that the filters of `log!` reject returns `()`: the
level is above `STATIC_MAX_LEVEL`, or it is not but is above the current `max_level()`. In the Rust
source the calling uid is read, and `log!` compares the level with the two filters and returns
before it builds or renders the record, so the error `e` is not formatted. Hypotheses: the call
that reads the calling uid returns `ok u`; the outcomes of the two comparisons and of the read of
`max_level` (one read, idealisation I3).
Intent: the doc comment of `log_client_error` (error.rs:65: the error is logged according to the
error log level policy; the function has no result); the code error.rs:66-70. -/
theorem log_client_error_some_filtered (l : log.Level) (e : anyhow.Error) (u : Std.U32)
    (lf : log.LevelFilter)
    (huid : binder.ThreadState.get_calling_uid = ok u)
    (hfilt : leTraitDefault levelFilterOrd l log.STATIC_MAX_LEVEL = ok false ∨
      (leTraitDefault levelFilterOrd l log.STATIC_MAX_LEVEL = ok true ∧ log.max_level = ok lf ∧
        leTraitDefault levelFilterOrd l lf = ok false)) :
    error.log_client_error (some l) e = ok () := by
  sorry

/-- termination only: the function only logs, and log events are not specified (idealisation I6).
conditional: `log_client_error` with a level that passes the two filters of `log!` returns `()`,
for an error `e` whose rendering returns (`formats e`). In the Rust source the calling uid is
read and the record `"{e:?} for {uid:?}"` is handed to the global logger, which renders it when it
writes it: the `Debug` text of `e` (its message, the messages of its causes, its backtrace), which
can panic when a `Display` of a cause panics. `formats e` observes that this rendering of `e`
returns normally; the text is not stated.
The translation erases the arguments of the record (`core::fmt::Arguments` is `Unit`, idealisation
I10): its result does not depend on `e`, and the rendering is not in the model. So a rendering that
panics, which makes the Rust call panic, is not represented, and nothing is stated about it; this
statement covers the runs in which the rendering of `e` returns. The rendering of the uid (a derived
`Debug` of an integer) and the logger itself are covered by the assumptions about `log` in
`Externals.lean`.
Hypotheses: the call that reads the calling uid returns `ok u`; the outcomes `true` of the two
comparisons and the level `lf` that `max_level` returns (one read, idealisation I3); the
assumptions about `loc` and `log`; the observation `formats` of the rendering, at `e`.
Domain: errors `e` whose rendering `{e:?}` returns; call sites: error.rs:69 (the `log!` of
`log_client_error`, reached through the macro `log_client_err!`).
Intent: the doc comment of `log_client_error` (error.rs:65: the error is logged according to the
error log level policy; the function has no result); the code error.rs:66-70. -/
theorem log_client_error_some_logged (formats : anyhow.Error → Prop) (l : log.Level)
    (e : anyhow.Error) (u : Std.U32) (lf : log.LevelFilter)
    (huid : binder.ThreadState.get_calling_uid = ok u)
    (hstatic : leTraitDefault levelFilterOrd l log.STATIC_MAX_LEVEL = ok true)
    (hmax : log.max_level = ok lf) (hle : leTraitDefault levelFilterOrd l lf = ok true)
    (hloc : LogLocSpec) (hlog : LogPrivateApiLogSpec) (hfmt : formats e) :
    error.log_client_error (some l) e = ok () := by
  sorry

end Keystore2Verify.Error
