/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.LegacyBlob.MakeUserPathName
import Keystore2Verify.Proofs.LegacyBlob.WithRetryInterrupted

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::is_empty_user`

`is_empty_user` returns whether the directory of a user has no entry. A user whose directory does
not exist is empty, and an error of the directory read is returned.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError renaming
  next → readDirNextFn
open std.path.Path renaming is_dir → pathIsDir

private lemma is_empty_user_eq_make (self : legacy_blob.LegacyBlobLoader)
    (user : utils.AndroidUserId) :
    is_empty_user self user =
      (do
        let user_path1 ← make_user_path_name self user
        let p ← std.path.PathBuf.as_path user_path1
        let b ← std.path.Path.is_dir p
        if b then
          let r ← with_retry_interrupted
            is_empty_user.closure.Insts.CoreOpsFunctionFnTupleResultReadDirError user_path1
          let a ← core.fmt.Arguments.from_str_nonconst
            (toStr "keystore2/src/legacy_blob.rs:995: Failed to open legacy user dir.")
          let s2 ← alloc.fmt.format a
          let s3 ← core.hint.must_use s2
          let r1 ← core.result.Result.Insts.AnyhowContext.context
            (anyhow.context.ext.StdError.Blanket core.io.error.Error.Insts.CoreErrorError)
            alloc.string.String.Insts.CoreFmtDisplay r s3
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf with
          | .Continue dir =>
            let (o, _) ← readDirNextFn dir
            ok (core.result.Result.Ok (core.option.Option.is_none o))
          | .Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Bool (core.convert.FromSame anyhow.Error) residual
        else ok (core.result.Result.Ok true)) := by
  unfold is_empty_user make_user_path_name
  simp only [Std.bind_assoc]
  congr 1

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::is_empty_user`**

boundary(std::path::Path::is_dir, std::path::Path::read_dir): `is_empty_user` tests and reads the
directory `<root>/user_<user>`, the user in decimal (`userDirBytes`). Its bytes are pinned: a
hypothesis about a file system call holds for every path with those bytes. The statement pins the
outcome `b` of `is_dir`, the outcome `rd` of `read_dir` and the first result of `next`; whether a
directory exists and its entries are file system state that the model does not represent.
dropped effect: the directory handle `dir'` and the entry read from it are dropped, which closes
the directory (`closedir`); the drop of a directory handle asserts that `closedir` succeeds and can
panic. The translation has no function for this drop: idealisation I1 erases `Drop::drop`, so no
extracted call stands for it, and the premise `dropsDir dir'` is a drop-normality assumption that
the caller supplies at the Rust boundary; nothing is said of a run where the drop panics. It is
kept as in S1, so that the S1 statements follow from this one.
conditional: if that path is not a directory (`b` is `false`), `is_empty_user` returns `Ok true`;
in the Rust source this path returns before the directory is read. If it is a directory and
reading it returns `dir`, `is_empty_user` returns `Ok true` exactly when the first call of `next`
on `dir` returns `none`; an entry that is an `Err` counts as an entry. If reading it returns the
error `e`, whose kind is not `Interrupted`, `is_empty_user` returns an error whose root cause is an
`io::Error` (class `other`); no call of `next` is made.
Hypotheses: the outcome of `is_dir`; the paths are built by the external functions of `PathSpecs`,
and twice the bytes of the directory are at most `isize::MAX` bytes (idealisation I5). Only when
the path is a directory: the message assumptions, the `context` assumption for an `io::Error`,
and the outcome `rd` of `read_dir` (`hrd`), with, when `rd` is `Ok dir`, the first result of
`next` and the drop of the handle, and, when `rd` is `Err e`, the kind of `e` and the premise
`IoRootSpec rootIo`: the `io::Error` `e` is returned by a `std::fs` call (`IoFromFs`, which the
statement obtains from its hypothesis about that call), so it has no source and its root cause is
itself, of class `other`.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:994.
Intent: the doc comment of `is_empty_user` (legacy_blob.rs:986-987: the user is empty when there
is no entry under `user_<user>`) and its caller `remove_super_key` (legacy_blob.rs:1344-1346).
Intent: the doc comment of `is_empty_user` (legacy_blob.rs:986-987: the user is empty when the
directory has no entry).
Intent: the Binder conversion at error.rs:277-288: an I/O failure from the OS is not a keystore2
error and reaches the caller as `SYSTEM_ERROR`. -/
@[step]
theorem is_empty_user_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId) (b : Bool)
    (hdir : ∀ pb p, make_user_path_name self user = ok pb →
      std.path.PathBuf.as_path pb = ok p → pathIsDir p = ok b)
    (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (dropsDir : std.fs.ReadDir → Prop)
    (hmsg : b = true → MessageSpecs)
    (hctx : b = true → IoErrCtxSpec rootIo root std.fs.ReadDir)
    (hrd : b = true → ∃ rd,
      (∀ pb p, make_user_path_name self user = ok pb →
        std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref pb = ok p →
        pathReadDirCall p = ok rd) ∧
      (∀ dir, rd = .Ok dir → ∃ o dir', readDirNextFn dir = ok (o, dir') ∧ dropsDir dir') ∧
      (∀ e, rd = .Err e →
        (∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted) ∧ ExternalsMore.IoRootSpec rootIo)) :
    is_empty_user self user ⦃ (result : core.result.Result Bool anyhow.Error) =>
      match result with
      | .Ok v => (b = false ∧ v = true) ∨
          (b = true ∧ ∀ rd,
            (∀ pb p, make_user_path_name self user = ok pb →
              std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref pb = ok p →
              pathReadDirCall p = ok rd) →
            ∃ dir, rd = .Ok dir ∧ ∀ o dir', readDirNextFn dir = ok (o, dir') → v = o.isNone)
      | .Err e' => b = true ∧ root e' = ErrRoot.other ∧ ∀ rd,
          (∀ pb p, make_user_path_name self user = ok pb →
            std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref pb = ok p →
            pathReadDirCall p = ok rd) →
          ∃ e, rd = .Err e ⦄ := by
  have hderef := hps.2.2.2.1
  have has := hps.2.2.2.2.1
  obtain ⟨r, hr, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
    (make_user_path_name_spec pview view hps self user)
  obtain ⟨p, hp, _⟩ := has r
  have hb0 : std.path.Path.is_dir p = ok b := hdir r p hr hp
  rw [is_empty_user_eq_make, hr, bind_ok, hp, bind_ok, hb0, bind_ok]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.WP.spec_ok]
    exact Or.inl ⟨trivial, trivial⟩
  · simp only [↓reduceIte]
    obtain ⟨rd, hrd1, hrd2, hrd3⟩ := hrd rfl
    obtain ⟨hfmt, hfrom⟩ := hmsg rfl
    have hctx' := hctx rfl
    obtain ⟨pp2, hpp2, _⟩ := hderef r
    have hrc : pathReadDirCall pp2 = ok rd := hrd1 r pp2 hr hpp2
    have hcall : is_empty_user.closure.Insts.CoreOpsFunctionFnTupleResultReadDirError.call r ()
        = ok rd := by
      unfold is_empty_user.closure.Insts.CoreOpsFunctionFnTupleResultReadDirError.call
      simp only [hpp2, bind_ok]
      exact hrc
    step with with_retry_interrupted_spec
      is_empty_user.closure.Insts.CoreOpsFunctionFnTupleResultReadDirError
      ExternalsMore.DropSafe.pathBuf r rd hcall (fun e he => (hrd3 e he).1) as ⟨rd', hrd'⟩
    subst rd'
    cases rd with
    | Ok dir =>
      have := fun s => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr
        (hctx'.1 ExternalsMore.DropSafe.string dir s)
      obtain ⟨o, dir', hnext, -⟩ := hrd2 dir rfl
      have hnext_spec := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hnext
      step; step; step; step
      subst r1_post
      step; subst cf_post
      step with hnext_spec as ⟨o1, dir1, hnext1⟩
      subst o1
      refine Or.inr fun rd' hrd' => ⟨dir, ?_, ?_⟩
      · have h2 := hrd' r pp2 rfl hpp2
        rw [hrc] at h2
        simpa only [Std.Result.ok.injEq] using h2.symm
      · intro o' dir'' hn
        rw [hnext] at hn
        simp only [Std.Result.ok.injEq, Prod.mk.injEq] at hn
        rw [hn.1]
    | Err eio =>
      have hfs : ExternalsMore.IoFromFs eio :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pp2, hrc⟩))))
      have := fun s => (hctx'.2 eio s hfs).elim fun e' h =>
        Keystore2Verify.SpecStyle.spec_of_ok
          (p := fun res => ∃ e', res = core.result.Result.Err e' ∧ root e' = rootIo eio)
          h.1 ⟨e', rfl, h.2⟩
      step; step; step; step
      subst r1_post
      have hrootO : root e' = ErrRoot.other := r1_post1.trans ((hrd3 eio rfl).2 eio hfs).2
      step*
      subst result
      cases (by assumption : cf = _).symm.trans cf_post
      cases residual_post
      subst e_post
      refine ⟨hrootO, fun rd' hrd' => ⟨eio, ?_⟩⟩
      have h2 := hrd' r pp2 rfl hpp2
      rw [hrc] at h2
      simpa only [Std.Result.ok.injEq] using h2.symm

end keystore2.legacy_blob.LegacyBlobLoader
