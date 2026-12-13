import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open legacy_blob.LegacyBlobLoader
open std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError renaming
  next → readDirNextFn
open std.path.Path renaming is_dir → pathIsDir

/-! In each theorem `is_empty_user` tests and reads the directory `<root>/user_<user>`, the user in
decimal (`userDirBytes`). Its bytes are pinned: a hypothesis about a file system call holds for
every path with those bytes. The paths are built by the external functions of `PathSpecs`, and
twice the bytes of the directory are at most `isize::MAX` bytes (idealisation I5). -/

/-- boundary(std::path::Path::is_dir): the statement pins the path `<root>/user_<user>` and the
outcome `false` of `is_dir`; whether a directory exists is file system state that the model does
not represent.
conditional: if that path is not a directory, `is_empty_user` returns `Ok true`. In the Rust source
this path returns before the directory is read.
Intent: the doc comment of `is_empty_user` (legacy_blob.rs:986-987: the user is empty when there
is no entry under `user_<user>`) and its caller `remove_super_key` (legacy_blob.rs:1344-1346). -/
theorem is_empty_user_not_dir (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (hdir : ∀ p, pview p = userDirBytes (view self.path) user → pathIsDir p = ok false) :
    is_empty_user self user = ok (.Ok true) := by
  sorry

/-- boundary(std::path::Path::read_dir): the statement pins the path `<root>/user_<user>`, the
outcomes `true` of `is_dir`, `Ok dir` of `read_dir`, and the first result `o` of `next`; the
entries of a directory are file system state that the model does not represent.
dropped effect: the directory handle `dir'` and the entry read from it are dropped, which closes
the directory (`closedir`); the drop of a directory handle asserts that `closedir` succeeds and can
panic. The translation has no function for this drop (idealisation I1): the premise
`dropsDir dir'` states that it returns, and nothing is said of a run where it panics.
conditional: if that path is a directory and reading it returns `dir`, `is_empty_user` returns
`Ok true` exactly when the first call of `next` on `dir` returns `none`. An entry that is an `Err`
counts as an entry. Hypotheses: the outcomes of the file system calls; the `context` assumption
for an `io::Error`; and the message assumptions.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:994.
Intent: the doc comment of `is_empty_user` (legacy_blob.rs:986-987: the user is empty when the
directory has no entry). -/
theorem is_empty_user_dir (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (rootIo : IoError → ErrRoot) (hctx : IoErrCtxSpec rootIo root std.fs.ReadDir)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (hdir : ∀ p, pview p = userDirBytes (view self.path) user → pathIsDir p = ok true)
    (dir : std.fs.ReadDir)
    (hrd : ∀ p, pview p = userDirBytes (view self.path) user → pathReadDirCall p = ok (.Ok dir))
    (o : Option (core.result.Result std.fs.DirEntry IoError)) (dir' : std.fs.ReadDir)
    (hn : readDirNextFn dir = ok (o, dir')) (dropsDir : std.fs.ReadDir → Prop)
    (hdrop : dropsDir dir') :
    is_empty_user self user = ok (.Ok o.isNone) := by
  sorry

/-- boundary(std::path::Path::read_dir): the statement pins the path `<root>/user_<user>`, the
outcome `true` of `is_dir` and the error `e` of `read_dir`.
conditional: if that path is a directory and reading it returns the error `e`, whose kind is not
`Interrupted`, `is_empty_user` returns an error whose root cause is an `io::Error` (class `other`).
No call of `next` is made. Hypotheses: those of `is_empty_user_dir`, with the outcome `Err e` of
`read_dir`.
Premise `IoRootSpec rootIo`: the `io::Error` `e` is returned by a `std::fs` call (`IoFromFs`,
which the statement obtains from its hypothesis about that call), so it has no source and its
root cause is itself, of class `other`.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:994.
Intent: the Binder conversion at error.rs:277-288: an I/O failure from the OS is not a keystore2
error and reaches the caller as `SYSTEM_ERROR`. -/
theorem is_empty_user_read_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (rootIo : IoError → ErrRoot) (hctx : IoErrCtxSpec rootIo root std.fs.ReadDir)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (hdir : ∀ p, pview p = userDirBytes (view self.path) user → pathIsDir p = ok true)
    (e : IoError)
    (hrd : ∀ p, pview p = userDirBytes (view self.path) user → pathReadDirCall p = ok (.Err e))
    (k : IoErrorKind) (hk : ioErrorKind e = ok k) (hni : k ≠ ioInterrupted)
    (hroot : ExternalsMore.IoRootSpec rootIo) :
    ∃ e', is_empty_user self user = ok (.Err e') ∧ root e' = ErrRoot.other := by
  sorry

end Keystore2Verify.LegacyBlob
