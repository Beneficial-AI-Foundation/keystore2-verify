import Keystore2Verify.Specs.Defs.LegacyBlob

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

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::is_empty_user`**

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
  sorry

end keystore2.legacy_blob.LegacyBlobLoader
