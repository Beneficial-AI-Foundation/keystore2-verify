/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters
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

private lemma utf8Bytes_append' (a b : String) :
    Keystore2Verify.ExternalsMore.utf8Bytes (a ++ b) =
      Keystore2Verify.ExternalsMore.utf8Bytes a ++ Keystore2Verify.ExternalsMore.utf8Bytes b := by
  unfold Keystore2Verify.ExternalsMore.utf8Bytes
  simp [String.toByteArray_append]

private lemma hszM : Std.Isize.max ≤ Std.Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]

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
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (b : Bool) (hdir : ∀ p, pview p = userDirBytes (view self.path) user → pathIsDir p = ok b)
    (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (dropsDir : std.fs.ReadDir → Prop)
    (hmsg : b = true → MessageSpecs)
    (hctx : b = true → IoErrCtxSpec rootIo root std.fs.ReadDir)
    (hrd : b = true → ∃ rd,
      (∀ p, pview p = userDirBytes (view self.path) user → pathReadDirCall p = ok rd) ∧
      (∀ dir, rd = .Ok dir → ∃ o dir', readDirNextFn dir = ok (o, dir') ∧ dropsDir dir') ∧
      (∀ e, rd = .Err e →
        (∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted) ∧ ExternalsMore.IoRootSpec rootIo)) :
    is_empty_user self user ⦃ (result : core.result.Result Bool anyhow.Error) =>
      match result with
      | .Ok v => (b = false ∧ v = true) ∨
          (b = true ∧ ∀ rd,
            (∀ p, pview p = userDirBytes (view self.path) user → pathReadDirCall p = ok rd) →
            ∃ dir, rd = .Ok dir ∧ ∀ o dir', readDirNextFn dir = ok (o, dir') → v = o.isNone)
      | .Err e' => b = true ∧ root e' = ErrRoot.other ∧ ∀ rd,
          (∀ p, pview p = userDirBytes (view self.path) user → pathReadDirCall p = ok rd) →
          ∃ e, rd = .Err e ⦄ := by
  obtain ⟨hclone, hpushS, -, hderef, has, hto, hpstr, hsderef, hts⟩ := hps
  have hsz := hszM
  have hl : (Keystore2Verify.ExternalsMore.utf8Bytes
      (Keystore2Verify.ExternalsMore.decimal user.val)).length ≤ Std.Usize.max := by
    have h1 : (utf8Bytes ("user_" ++ Keystore2Verify.ExternalsMore.decimal user.val)).length ≤
        (userDirBytes (view self.path) user).length := by
      unfold userDirBytes pathPush
      split_ifs <;> first
        | exact le_rfl
        | (simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    have h2 := congrArg List.length
      (utf8Bytes_append' "user_" (Keystore2Verify.ExternalsMore.decimal user.val))
    simp only [List.length_append] at h2
    change (Keystore2Verify.ExternalsMore.utf8Bytes _).length ≤ _ at h1
    omega
  have hclone_spec : std.path.PathBuf.Insts.CoreCloneClone.clone self.path
      ⦃ (q : std.path.PathBuf) => view q = view self.path ⦄ :=
    Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hclone self.path)
  have hpush_spec : ∀ q s,
      std.path.PathBuf.push alloc.string.String.Insts.CoreConvertAsRefPath q s
        ⦃ (r : std.path.PathBuf) => view r = pathPush (view q) (utf8Bytes s) ⦄ :=
    fun q s => Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hpushS q s)
  have has_spec : ∀ r, std.path.PathBuf.as_path r ⦃ (p : std.path.Path) => pview p = view r ⦄ :=
    fun r => Keystore2Verify.SpecStyle.spec_iff_ok.mpr (has r)
  unfold is_empty_user
  step with hclone_spec as ⟨q, hvq⟩
  step as ⟨dir, hdir⟩
  subst dir
  step as ⟨s, hs⟩
  subst s
  step with StepAdapters.string_deref_spec hsderef _ hl as ⟨s1, hs1v⟩
  step with StepAdapters.string_push_str_spec hpstr "user_"
    (Keystore2Verify.ExternalsMore.decimal user.val) s1 hs1v.symm as ⟨dir1, hdir1⟩
  subst dir1
  step with hpush_spec q _ as ⟨r, hvr⟩
  have hvr' : view r = userDirBytes (view self.path) user := by
    rw [hvr, hvq]; rfl
  step with has_spec r as ⟨p, hvpp⟩
  have hb0 : std.path.Path.is_dir p = ok b := hdir p (by rw [hvpp, hvr'])
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hb0 as ⟨b', hb'⟩
  subst b'
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step*
  · simp only [↓reduceIte]
    obtain ⟨rd, hrd1, hrd2, hrd3⟩ := hrd rfl
    obtain ⟨hfmt, hfrom⟩ := hmsg rfl
    have hctx' := hctx rfl
    obtain ⟨pp2, hpp2, hvpp2⟩ := hderef r
    have hrc := hrd1 pp2 (by rw [hvpp2, hvr'])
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
      · have h2 := hrd' pp2 (by rw [hvpp2, hvr'])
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
      have h2 := hrd' pp2 (by rw [hvpp2, hvr'])
      rw [hrc] at h2
      simpa only [Std.Result.ok.injEq] using h2.symm

end keystore2.legacy_blob.LegacyBlobLoader
