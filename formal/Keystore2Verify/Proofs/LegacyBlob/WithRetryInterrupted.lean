import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open legacy_blob.LegacyBlobLoader

/-- conditional: if the closure returns `Ok v`, `with_retry_interrupted` returns `Ok v`. The
closure is dropped when the call returns, which is stated only for a closure type in `DropSafe`
(the closures that keystore2 passes capture `&PathBuf` or two of them: `DropSafe.pathBuf`,
`DropSafe.pathBufPair`). Hypothesis: the outcome of the call of the closure `f`.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call sites:
legacy_blob.rs:839, 994, 1015, 1170, 1233, 1349, 1352.
Intent: the callers of `with_retry_interrupted` (for example legacy_blob.rs:839-845, 1170-1173),
which use its result as the result of the file system call. -/
theorem with_retry_interrupted_ok {F T : Type}
    (inst : RetryFn F T) (hds : ExternalsMore.DropSafe F)
    (f : F) (v : T) (h : inst.call f () = ok (.Ok v)) :
    with_retry_interrupted inst f = ok (.Ok v) := by
  sorry

/-- conditional: if the closure returns `Err e` and the kind of `e` is not `Interrupted`,
`with_retry_interrupted` returns `Err e` after that one call. Hypotheses: the outcome of the call of
the closure `f`, the kind of the error, and that the closure type is in `DropSafe` (as in
`with_retry_interrupted_ok`). The case of the kind `Interrupted` has no statement: the Rust source
calls the closure again, and in the model a second call returns what the first returned
(idealisation I4).
Domain: first attempts that are final (`CallReturns`, idealisation I4); call sites:
legacy_blob.rs:839, 994, 1015, 1170, 1233, 1349, 1352.
Intent: the code legacy_blob.rs:1089-1095 (an error whose kind is not `Interrupted` is returned)
and its callers (legacy_blob.rs:839-845, 1170-1173), which look at the kind of the error. -/
theorem with_retry_interrupted_err {F T : Type}
    (inst : RetryFn F T) (hds : ExternalsMore.DropSafe F)
    (f : F) (e : IoError) (k : IoErrorKind)
    (h : inst.call f () = ok (.Err e)) (hk : ioErrorKind e = ok k)
    (hne : k ≠ ioInterrupted) :
    with_retry_interrupted inst f = ok (.Err e) := by
  sorry

end Keystore2Verify.LegacyBlob
