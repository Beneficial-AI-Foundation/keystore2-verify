import Keystore2Verify.Specs.Defs.MetricsStore

/-!
# Spec theorem for `keystore2::metrics_store::update_keystore_crash_sysprop`

`update_keystore_crash_sysprop` reads the system property `keystore.crash_count` and
writes it back: 0 when the property is absent, the old value plus one otherwise. It logs
an error and returns when the read or the write fails.

Source: "keystore2/src/metrics_store.rs"
-/

/-! `update_keystore_crash_sysprop` reads `keystore.crash_count` through `read_keystore_crash_count`
(a keystore2 function that the translation keeps opaque, used through its contract), computes the
new count and writes its decimal text back. The property store before and after the calls is
ambient state that the model does not represent (idealisation I9): each statement pins the outcome
of the one read and, where the property is written, the text written and the outcome of the one
write (idealisation I3). The log lines of the failure paths are not specified (idealisation I6). -/

namespace keystore2.metrics_store
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.MetricsStore
open rustutils.android.system_properties renaming
  read → readProperty, write → writeProperty, PropertyWatcherError → PropWatchErr

/-- **Spec theorem for `keystore2::metrics_store::update_keystore_crash_sysprop`**

boundary(rustutils::android::system_properties::read, write): on the paths that write, the
statement pins the property read and its outcome, and the text written and the outcome of the
write; the property after the write is ambient state.
boundary(rustutils::android::system_properties::read): on the paths that return before the write
(the read fails, or the property holds a text that `str::parse::<i32>` rejects), the statement
pins the property read and its outcome; these paths supply no write observation.
conditional: `update_keystore_crash_sysprop` returns `()` on every path that does not panic. If the
read of `keystore.crash_count` gives `p`, which `read_keystore_crash_count` makes the count `o`
(`crashCountOf`: none for an absent property, `some c` for a text read as `c`), the new count is
`n = crashCountNext o` (0 when absent, `c + 1` otherwise), and the function writes the decimal text
of `n` to `keystore.crash_count`; it returns `()` whether the write returns `Ok` or an error. If the
read fails, or the property holds a text that `str::parse::<i32>` rejects, the function returns
`()` without a write: the property is left as it is. In the Rust source a failed read, a rejected
text and a failed write are logged, if the log level allows it.
Hypotheses: the contract for `read_keystore_crash_count` and that the read returns. Only when the
read gives a count `o`: that `crashCountNext o` returns, so the count is not `i32::MAX`, whose
increment overflows (`update_keystore_crash_sysprop_overflow`). Only when, in addition,
`crashCountNext o` returns the new count `n`: the assumptions about `to_string` (the decimal text
of an `i32`) and `String::deref`, and that the write of the decimal text of `n` returns. Only on
the paths that log: the returning-log assumption `ExternalsMore.LogCallReturnsSpec` at target
`"keystore2::metrics_store"` (logging is disabled by the static or the runtime level, or it is
enabled and `loc` and `log` return), at level `Warn` for a failed read or a rejected text
(`h_warn`), and at level `Error` for a failed write (`h_error`).
Intent: the doc comment metrics_store.rs:813-815 (absent: the property is set to 0; present: it
is incremented) and the caller keystore2_main.rs:75-79, which counts the restarts of keystore.
Intent: metrics_store.rs:836-846 (a failed write is logged and the function returns).
Intent: metrics_store.rs:820-830 (a failed read is logged, "keystore crashes will not be
logged", and the function returns before the write).
Intent: metrics_store.rs:820-830 (an error of `read_keystore_crash_count`, here the parse error
of metrics_store.rs:852, is logged and the function returns before the write). -/
@[step]
theorem update_keystore_crash_sysprop_spec (root : anyhow.Error → ErrRoot)
    (hrc : ReadKeystoreCrashCountContract root)
    (h_read : readProperty KEYSTORE_CRASH_COUNT_PROPERTY ⦃ fun _ => True ⦄)
    (h_next : ∀ (p : Option String) (o : Option Std.I32),
      readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok p) →
      crashCountOf p = some (o.map (·.val)) → crashCountNext o ⦃ fun _ => True ⦄)
    (h_text : ∀ (p : Option String) (o : Option Std.I32) (n : Std.I32),
      readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok p) →
      crashCountOf p = some (o.map (·.val)) → crashCountNext o = ok n →
      ExternalsMore.ToStringSpec ∧ ExternalsMore.StringDerefSpec)
    (h_write : ∀ (p : Option String) (o : Option Std.I32) (n : Std.I32),
      readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok p) →
      crashCountOf p = some (o.map (·.val)) → crashCountNext o = ok n →
      ∀ s1 : Str, s1.val = ExternalsMore.utf8Bytes (ExternalsMore.decimal n.val) →
        writeProperty KEYSTORE_CRASH_COUNT_PROPERTY s1 ⦃ fun _ => True ⦄)
    (h_warn : (∃ x, readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Err x)) ∨
      (∃ (p : Option String), readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok p) ∧
        crashCountOf p = none) →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::metrics_store") log.Level.Warn)
    (h_error : (∃ (p : Option String) (o : Option Std.I32) (n : Std.I32) (s1 : Str)
        (e : PropWatchErr),
        readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok p) ∧
        crashCountOf p = some (o.map (·.val)) ∧ crashCountNext o = ok n ∧
        s1.val = ExternalsMore.utf8Bytes (ExternalsMore.decimal n.val) ∧
        writeProperty KEYSTORE_CRASH_COUNT_PROPERTY s1 = ok (.Err e)) →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::metrics_store") log.Level.Error) :
    update_keystore_crash_sysprop ⦃ (result : Unit) =>
      result = () ⦄ := by
  sorry

end keystore2.metrics_store

namespace Keystore2Verify.MetricsStore
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open rustutils.android.system_properties renaming
  read → readProperty, write → writeProperty, PropertyWatcherError → PropWatchErr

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
