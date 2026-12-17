/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::with_retry_interrupted`

`with_retry_interrupted` calls a closure that does a file system call, and calls it again while it
fails with `Interrupted`. It returns the first result that is not an `Interrupted` error.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.LegacyBlob

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::with_retry_interrupted`**

conditional: if the closure `f` returns `r`, and `r` is `Ok` or an error whose kind is not
`Interrupted`, `with_retry_interrupted` returns `r` after that one call: `Ok v` for `Ok v`, and
`Err e` for `Err e`. The closure is dropped when the call returns, which is stated only for a
closure type in `DropSafe` (the closures that keystore2 passes capture `&PathBuf` or two of them:
`DropSafe.pathBuf`, `DropSafe.pathBufPair`). Hypotheses: the outcome of the call of the closure
`f`; on an error, its kind, taken only on that path because only that path reads the kind. The
case of the kind `Interrupted` has no statement: the Rust source calls the closure again, and in
the model a second call returns what the first returned (idealisation I4).
Domain: first attempts that are final (`CallReturns`, idealisation I4); call sites:
legacy_blob.rs:839, 994, 1015, 1170, 1233, 1349, 1352.
Intent: the callers of `with_retry_interrupted` (for example legacy_blob.rs:839-845, 1170-1173),
which use its result as the result of the file system call.
Intent: the code legacy_blob.rs:1089-1095 (an error whose kind is not `Interrupted` is returned)
and its callers (legacy_blob.rs:839-845, 1170-1173), which look at the kind of the error. -/
@[step]
theorem with_retry_interrupted_spec {F T : Type}
    (inst : RetryFn F T) (hds : ExternalsMore.DropSafe F)
    (f : F) (r : core.result.Result T IoError) (h : inst.call f () = ok r)
    (hk : ∀ e, r = .Err e → ∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted) :
    with_retry_interrupted inst f ⦃ (result : core.result.Result T core.io.error.Error) =>
      result = r ⦄ := by
  have _ := hds
  unfold with_retry_interrupted with_retry_interrupted_loop
  rw [loop]
  unfold with_retry_interrupted_loop.body
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h as ⟨r', hr'⟩
  subst hr'
  cases r' with
  | Ok v => step*
  | Err e =>
    obtain ⟨k, hek, hne⟩ := hk e rfl
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hek as ⟨ek, hek'⟩
    subst hek'
    cases ek <;> first
      | exact absurd rfl hne
      | step*

end keystore2.legacy_blob.LegacyBlobLoader
