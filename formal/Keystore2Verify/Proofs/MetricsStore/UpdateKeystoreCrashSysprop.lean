import Keystore2Verify.Specs.Defs.MetricsStore

namespace Keystore2Verify.MetricsStore
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open rustutils.android.system_properties renaming
  read → readProperty, write → writeProperty, PropertyWatcherError → PropWatchErr

/-! `update_keystore_crash_sysprop` reads `keystore.crash_count` through `read_keystore_crash_count`
(a keystore2 function that the translation keeps opaque, used through its contract), computes the
new count and writes its decimal text back. The property store before and after the calls is
ambient state that the model does not represent (idealisation I9): each statement pins the outcome
of the one read and, where the property is written, the text written and the outcome of the one
write (idealisation I3). The log lines of the failure paths are not specified (idealisation I6). -/

/-- boundary(rustutils::android::system_properties::read, write): the statement pins the property
read and its outcome, and the text written and the outcome of the write; the property after the
write is ambient state.
conditional: if the read of `keystore.crash_count` gives `p`, which `read_keystore_crash_count`
makes the count `o` (`crashCountOf`: none for an absent property, `some c` for a text read as
`c`), the new count is `n = crashCountNext o` (0 when absent, `c + 1` otherwise), and the write of
the decimal text of `n` to `keystore.crash_count` returns `Ok`, then
`update_keystore_crash_sysprop` returns `()`. Hypotheses: the contract for
`read_keystore_crash_count`; the assumptions about `to_string` (the decimal text of an `i32`) and
`String::deref`; the outcome of the read; the outcome of the write of that text.
Intent: the doc comment metrics_store.rs:813-815 (absent: the property is set to 0; present: it
is incremented) and the caller keystore2_main.rs:75-79, which counts the restarts of keystore. -/
theorem update_keystore_crash_sysprop_written (root : anyhow.Error → ErrRoot)
    (hrc : ReadKeystoreCrashCountContract root) (hts : ExternalsMore.ToStringSpec)
    (hds : ExternalsMore.StringDerefSpec)
    (p : Option String) (o : Option Std.I32) (n : Std.I32)
    (hread : readProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY = ok (ROk p))
    (ho : crashCountOf p = some (o.map (·.val)))
    (hn : crashCountNext o = ok n)
    (hw : ∀ s1 : Str, s1.val = ExternalsMore.utf8Bytes (ExternalsMore.decimal n.val) →
      writeProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY s1 = ok (ROk ())) :
    metrics_store.update_keystore_crash_sysprop = ok () := by
  sorry

/-- boundary(rustutils::android::system_properties::read, write): the statement pins the property
read and its outcome, and the text written and the outcome of the write.
conditional: the same as `update_keystore_crash_sysprop_written`, but the write returns an error
`e`. The function returns `()`. In the Rust source this path logs the error, if the log level
allows it. Hypotheses: those of `update_keystore_crash_sysprop_written` with the failed write, and
the shared assumptions about the log calls (`max_level`, the `Level` comparison, `loc`, `log`).
Intent: metrics_store.rs:836-846 (a failed write is logged and the function returns). -/
theorem update_keystore_crash_sysprop_write_failed (root : anyhow.Error → ErrRoot)
    (hrc : ReadKeystoreCrashCountContract root) (hts : ExternalsMore.ToStringSpec)
    (hds : ExternalsMore.StringDerefSpec)
    (hmax : LogMaxLevelSpec) (hcmp : LogLevelPartialCmpSpec) (hloc : LogLocSpec)
    (hlog : LogPrivateApiLogSpec)
    (p : Option String) (o : Option Std.I32) (n : Std.I32) (e : PropWatchErr)
    (hread : readProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY = ok (ROk p))
    (ho : crashCountOf p = some (o.map (·.val)))
    (hn : crashCountNext o = ok n)
    (hw : ∀ s1 : Str, s1.val = ExternalsMore.utf8Bytes (ExternalsMore.decimal n.val) →
      writeProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY s1 =
        ok (RErr e : core.result.Result Unit PropWatchErr)) :
    metrics_store.update_keystore_crash_sysprop = ok () := by
  sorry

/-- boundary(rustutils::android::system_properties::read): the statement pins the property read
and its outcome.
conditional: if the read of `keystore.crash_count` fails, the function returns `()`. No hypothesis
is made about the write: it is not called, and the property is left as it is. In the Rust source
this path logs a warning, if the log level allows it. Hypotheses: the contract for
`read_keystore_crash_count`; the outcome of the read; the shared assumptions about the log calls.
Intent: metrics_store.rs:820-830 (a failed read is logged, "keystore crashes will not be
logged", and the function returns before the write). -/
theorem update_keystore_crash_sysprop_read_failed (root : anyhow.Error → ErrRoot)
    (hrc : ReadKeystoreCrashCountContract root)
    (hmax : LogMaxLevelSpec) (hcmp : LogLevelPartialCmpSpec) (hloc : LogLocSpec)
    (hlog : LogPrivateApiLogSpec) (x : PropWatchErr)
    (hread : readProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY = ok (RErr x)) :
    metrics_store.update_keystore_crash_sysprop = ok () := by
  sorry

/-- boundary(rustutils::android::system_properties::read): the statement pins the property read
and its outcome.
conditional: if `keystore.crash_count` holds a text that `str::parse::<i32>` rejects, the function
returns `()`. No hypothesis is made about the write: it is not called. In the Rust source this
path logs a warning, if the log level allows it. Hypotheses: the contract for
`read_keystore_crash_count`; the outcome of the read; the shared assumptions about the log calls.
Intent: metrics_store.rs:820-830 (an error of `read_keystore_crash_count`, here the parse error
of metrics_store.rs:852, is logged and the function returns before the write). -/
theorem update_keystore_crash_sysprop_unparsable (root : anyhow.Error → ErrRoot)
    (hrc : ReadKeystoreCrashCountContract root)
    (hmax : LogMaxLevelSpec) (hcmp : LogLevelPartialCmpSpec) (hloc : LogLocSpec)
    (hlog : LogPrivateApiLogSpec) (t : String)
    (hread : readProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY = ok (ROk (some t)))
    (hc : parseI32 t = none) :
    metrics_store.update_keystore_crash_sysprop = ok () := by
  sorry

/-- boundary(rustutils::android::system_properties::read): the statement pins the property read
and its outcome.
conditional: if `keystore.crash_count` holds a text that reads as `i32::MAX`, the increment
overflows and the function fails with an integer overflow (a panic in builds with overflow
checks). No hypothesis is made about the write: it is not called. Hypotheses: the contract for
`read_keystore_crash_count`; the outcome of the read.
Intent: metrics_store.rs:818 (`count + 1`, an `i32` addition). -/
theorem update_keystore_crash_sysprop_overflow (root : anyhow.Error → ErrRoot)
    (hrc : ReadKeystoreCrashCountContract root) (t : String)
    (hread : readProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY = ok (ROk (some t)))
    (hc : parseI32 t = some (2 ^ 31 - 1)) :
    metrics_store.update_keystore_crash_sysprop = fail Error.integerOverflow := by
  sorry

end Keystore2Verify.MetricsStore
