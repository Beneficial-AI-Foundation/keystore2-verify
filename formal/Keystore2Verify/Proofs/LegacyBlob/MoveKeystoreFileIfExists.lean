/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.LegacyBlob.WithRetryInterrupted

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::move_keystore_file_if_exists`

`move_keystore_file_if_exists` moves a file from a source name to a destination name, and does
nothing when the source does not exist. Any other failure of the rename is an error.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open core.ops.function renaming Fn → functionFn

/-! `make_filename` is one of the two closures that `move_keystore_entry` passes
(`MakeFilenameClosure`: the file names of `make_blob_filename` or of `make_chr_filename` of the
loader `l`), and `src` and `dest` are its results for the source and the destination. -/

private lemma retry_ok {F T : Type}
    (inst : core.ops.function.Fn F Unit (core.result.Result T core.io.error.Error)) (f : F)
    (r : core.result.Result T core.io.error.Error) (hr : inst.call f () = ok r)
    (hk : ∀ e, r = .Err e → ∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted) :
    with_retry_interrupted inst f = ok r := by
  unfold with_retry_interrupted with_retry_interrupted_loop
  rw [loop]
  simp only [with_retry_interrupted_loop.body, hr, bind_ok]
  cases r with
  | Ok v => simp
  | Err e =>
    obtain ⟨k, hek, hne⟩ := hk e rfl
    have hek' : core.io.error.Error.kind e = ok k := hek
    simp only [hek', bind_ok]
    cases k <;> first
      | exact absurd rfl hne
      | simp

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::move_keystore_file_if_exists`**

boundary(std::fs::rename): the statement pins the source `src`, the destination `dest` and the
outcome `r` of `rename`; the move of the file, which replaces the destination, is file system
state that the model does not represent.
conditional: if the rename returns `Ok`, or returns an error `e` of kind `NotFound`,
`move_keystore_file_if_exists` returns `Ok ()`. If it returns an error `e` whose kind `k` is
neither `NotFound` nor `Interrupted`, it returns an error whose root cause is an `io::Error`
(class `other`). The Rust source computes the source name first and then the destination name.
Hypotheses: the outcomes of the two calls of `make_filename` and of the call `fs::rename` from
the source to the destination, which the retry loop makes; the `context` assumption for an
`io::Error`; and the message assumptions. Only on the error path: the kind `k`
(`k ≠ ioInterrupted`), the assumption about the comparison of kinds (`IoKindEqSpec`), and for kinds
other than `NotFound` the premise `IoRootSpec rootIo`: the `io::Error` `e` is returned by a
`std::fs` call (`IoFromFs`), so it has no source and its root cause is itself, of class `other`.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:1170.
Intent: the doc comment of `move_keystore_file_if_exists` (legacy_blob.rs:1153-1156): the file is
moved from the source name to the destination name, which is overwritten silently, and `NotFound`
returns `Ok ()`; the test `test_move_keystore_entry` (legacy_blob/tests.rs:639-690).
Intent: the Binder conversion at error.rs:277-288: an I/O failure from the OS is not a keystore2
error and reaches the caller as `SYSTEM_ERROR`. -/
@[step]
theorem move_keystore_file_if_exists_spec (root : anyhow.Error → ErrRoot)
    (hmsg : MessageSpecs) (rootIo : IoError → ErrRoot)
    (hctx : IoErrCtxSpec rootIo root Unit)
    (inst : functionFn legacy_blob.LegacyBlobLoader (utils.AppUid × Str × Str) std.path.PathBuf)
    (hmk : MakeFilenameClosure inst)
    (src_uid dest_uid : utils.AppUid) (src_alias dest_alias pre : Str)
    (l : legacy_blob.LegacyBlobLoader) (src dest : std.path.PathBuf)
    (hsrc : inst.call l (src_uid, src_alias, pre) = ok src)
    (hdest : inst.call l (dest_uid, dest_alias, pre) = ok dest)
    (r : core.result.Result Unit IoError) (hr : renameCall src dest = ok r)
    (hkeq : ∀ e, r = .Err e → IoKindEqSpec)
    (hk : ∀ e, r = .Err e → ∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted)
    (hroot : ∀ e k, r = .Err e → ioErrorKind e = ok k → k ≠ ioNotFound →
      ExternalsMore.IoRootSpec rootIo) :
    move_keystore_file_if_exists inst src_uid dest_uid src_alias dest_alias pre l
      ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok _ => r = .Ok () ∨ ∃ e, r = .Err e ∧ ioErrorKind e = ok ioNotFound
      | .Err e' =>
          (∃ e k, r = .Err e ∧ ioErrorKind e = ok k ∧ k ≠ ioNotFound) ∧
          root e' = ErrRoot.other ⦄ := by
  have _ := hmk
  obtain ⟨hfmt, hfrom⟩ := hmsg
  open move_keystore_file_if_exists.closure.Insts in
  have hcall : CoreOpsFunctionFnTupleResultTupleError.call
      inst (src, dest) () = ok r := hr
  unfold move_keystore_file_if_exists
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hsrc as ⟨src_path, hsp⟩
  subst src_path
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hdest as ⟨dest_path, hdp⟩
  subst dest_path
  step with with_retry_interrupted_spec
    (move_keystore_file_if_exists.closure.Insts.CoreOpsFunctionFnTupleResultTupleError inst)
    ExternalsMore.DropSafe.pathBufPair (src, dest) r hcall hk as ⟨r', hr'⟩
  subst r'
  cases r with
  | Ok u =>
    cases u
    have := fun s => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr
      (hctx.1 ExternalsMore.DropSafe.string () s)
    step*
  | Err e =>
    obtain ⟨k, hek, _⟩ := hk e rfl
    have hek0 : core.io.error.Error.kind e = ok k := hek
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hek0 as ⟨ek, hek'⟩
    subst ek
    by_cases hnf : k = ioNotFound
    · subst hnf
      obtain ⟨b, hb, hiff⟩ := hkeq e rfl ioNotFound ioNotFound
      have hbt : b = true := hiff.2 rfl
      subst hbt
      have hb0 : core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind.eq
          ioNotFound core.io.error.ErrorKind.NotFound = ok true := hb
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hb0 as ⟨b', hb'⟩
      subst b'
      simp only [↓reduceIte, WP.spec_ok]
      exact Or.inr ⟨e, rfl, hek⟩
    · obtain ⟨b, hb, hiff⟩ := hkeq e rfl k ioNotFound
      have hbf : b = false := by
        cases b
        · rfl
        · exact absurd (hiff.1 rfl) hnf
      subst hbf
      have hfs : ExternalsMore.IoFromFs e :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, hr⟩))))))
      have := fun s => (hctx.2 e s hfs).elim fun e' h =>
        Keystore2Verify.SpecStyle.spec_of_ok
          (p := fun res => ∃ e', res = core.result.Result.Err e' ∧ root e' = rootIo e)
          h.1 ⟨e', rfl, h.2⟩
      have hb0 : core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind.eq k
          core.io.error.ErrorKind.NotFound = ok false := hb
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hb0 as ⟨b', hb'⟩
      subst b'
      simp only [Bool.false_eq_true, ↓reduceIte]
      step*
      subst result
      exact ⟨⟨e, k, rfl, hek, hnf⟩, Eq.trans ‹_› (hroot e k rfl hek hnf e hfs).2⟩

end keystore2.legacy_blob.LegacyBlobLoader

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open legacy_blob.LegacyBlobLoader
open core.ops.function renaming Fn → functionFn

/-- boundary(std::fs::rename): pins the source and destination paths built by `inst` and a final
`NotFound` result of `rename`.
conditional: on a final `NotFound` error from `rename`, `move_keystore_file_if_exists` returns
`Ok ()`.
Domain: first attempts that are final (`CallReturns`, idealisation I4), at legacy_blob.rs:1170,
with source and destination in the same owning-user directory: `move_keystore_entry` rejects moves
across Android users (legacy_blob.rs:1189-1191), and both `make_blob_filename` and
`make_chr_filename` place the file directly under `user_<owning user>/`
(legacy_blob.rs:940-956, 964-967), so `NotFound` means the source does not exist.
Intent: legacy_blob.rs:1153-1156 specifies moving the file if it exists and returning `Ok(())`
with no side effect when the source does not exist. The test at legacy_blob/tests.rs:653-670
exercises the absent-source case. -/
theorem move_keystore_file_if_exists_not_found (hkeq : IoKindEqSpec)
    (inst : functionFn legacy_blob.LegacyBlobLoader (utils.AppUid × Str × Str) std.path.PathBuf)
    (src_uid dest_uid : utils.AppUid) (src_alias dest_alias pre : Str)
    (l : legacy_blob.LegacyBlobLoader) (src dest : std.path.PathBuf)
    (hsrc : inst.call l (src_uid, src_alias, pre) = ok src)
    (hdest : inst.call l (dest_uid, dest_alias, pre) = ok dest)
    (e : IoError) (hr : renameCall src dest = ok (.Err e))
    (hk : ioErrorKind e = ok ioNotFound) :
    move_keystore_file_if_exists inst src_uid dest_uid src_alias dest_alias pre l =
      ok (.Ok ()) := by
  open move_keystore_file_if_exists.closure.Insts in
  have hcall : CoreOpsFunctionFnTupleResultTupleError.call
      inst (src, dest) () = ok (.Err e) := by
    unfold CoreOpsFunctionFnTupleResultTupleError.call
    exact hr
  have hret := retry_ok
    (move_keystore_file_if_exists.closure.Insts.CoreOpsFunctionFnTupleResultTupleError inst)
    (src, dest) (.Err e) hcall (fun e' he' => by
      cases he'
      exact ⟨ioNotFound, hk, by intro h; cases h⟩)
  have hek' : core.io.error.Error.kind e = ok core.io.error.ErrorKind.NotFound := hk
  obtain ⟨b, hb, hiff⟩ := hkeq ioNotFound ioNotFound
  have hb' : core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind.eq
      core.io.error.ErrorKind.NotFound core.io.error.ErrorKind.NotFound = ok b := hb
  have hbt : b = true := hiff.2 rfl
  unfold move_keystore_file_if_exists
  simp only [hsrc, hdest, hret, hek', hb', hbt, bind_ok, ↓reduceIte]

end Keystore2Verify.LegacyBlob
