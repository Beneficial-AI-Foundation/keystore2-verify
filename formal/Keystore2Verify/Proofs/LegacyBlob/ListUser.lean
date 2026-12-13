import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::list_user`

`list_user` lists the names of the entries in the directory of a user. A user without a directory
has no entries, an entry whose name is not valid UTF-8 is skipped, and a failure of the directory
read or of the read of an entry is an error.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open std.fs.ReadDir.Insts renaming
  CoreIterTraitsIteratorIteratorResultDirEntryError.next → readDirNext

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::list_user`**

boundary(std::fs::read_dir): `list_user` reads the directory `<root>/user_<user>`
(`userDirBytes`, built by `make_user_path_name`). Its bytes are pinned: the hypothesis about
`fs::read_dir` holds for every path with those bytes. The statement pins the outcome `rd` of
`read_dir` and the results of `next` up to the first item that is not an entry; the entries of a
directory are file system state that the model does not represent.
dropped effect: the directory handle is dropped when the loop ends, at its end or at an error,
which closes the directory (`closedir`); the drop asserts that `closedir` succeeds and can panic.
The translation has no function for this drop: idealisation I1 erases `Drop::drop`, so no
extracted call stands for it, and the premise `dropsDir dirEnd` is a drop-normality assumption
that the caller supplies at the Rust boundary. It is kept as in S1, so that the S1 statements
follow from this one.
conditional: if reading the directory returns `Ok dir` and its entries `pre` (none of them an
error) are followed by the end, `list_user` returns the names of the entries, in the order of
`next`, without the entries whose name is not valid UTF-8. `nm d` is the name that the calls on the
entry `d` return, `none` for a name that is not valid UTF-8. If the entries `pre` are followed by
an entry that is an error `e`, `list_user` returns an error whose root cause is an `io::Error`
(class `other`); the names read before the error are dropped, the function returns at the error,
so the iterator is not called again and nothing is assumed about what it would yield. If reading
the directory returns an error of the kind `NotFound`, `list_user` returns `Ok` of the empty list;
for an error of a kind other than `NotFound` and `Interrupted`, it returns an error whose root
cause is an `io::Error` (class `other`).
Hypotheses: the paths are built by the external functions of `PathSpecs`, and twice the bytes of
the directory are at most `isize::MAX` bytes (idealisation I5); the outcome `rd` of `fs::read_dir`
(`hrd`). When `rd` is an error: its kind, not `Interrupted`; for the kind `NotFound` the assumption
about `default` of a vector of strings; for another kind the assumption about `format`, the
`context` assumption for an `io::Error` and the premise `IoRootSpec rootIo`. When `rd` is `Ok dir`:
first the results of `next` (`NextPrefix` for the entries `pre`, then `last`, which is the end or
an error, from `dirLast`) and the drop of the handle; then, only when there is an item (`pre` is not
empty or `last` is an error), the message assumptions and the `context` assumption for an
`io::Error` that each item reaches; only when `pre` is not empty, the assumption about
`OsStr::to_str`; the calls that give the name of each entry of `pre`; only when some name is kept
(valid UTF-8), that the vector of names fits: it grows by doubling from 4 elements of `sz` bytes
each, and above `isize::MAX` bytes Rust panics with a capacity overflow (idealisation I5); at an
error entry, the premise `IoRootSpec rootIo`. The assumption about `to_string` of a `&str` is part
of `PathSpecs`.
Premise `IoRootSpec rootIo`: the `io::Error` `e` is returned by a `std::fs` call (`IoFromFs`,
which the statement obtains from its hypothesis about that call), so it has no source and its
root cause is itself, of class `other`.
The assumption about `OsStr::to_str` is exact for the bytes `osBytes` of a file name: a valid UTF-8
name is kept with its bytes and any other name gives `None`.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:1015.
Intent: doc comment legacy_blob.rs:1011-1012 (all entries of the user, the unchanged file names).
Intent: the Binder conversion at error.rs:277-288: a failure to read a directory entry is not a
keystore2 error and reaches the caller as `SYSTEM_ERROR`.
Intent: the test `list_non_existing_user` (legacy_blob/tests.rs:617-624): a user without a
directory has no entries.
Intent: the Binder conversion at error.rs:277-288: an I/O failure from the OS is not a keystore2
error and reaches the caller as `SYSTEM_ERROR`. -/
@[step]
theorem list_user_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (osBytes : std.ffi.os_str.OsStr → List Std.U8) (dropsDir : std.fs.ReadDir → Prop)
    (nm : std.fs.DirEntry → Option Str) (sz : Std.Usize)
    (hrd : ∃ rd, (∀ q, pview q = userDirBytes (view self.path) user → readDirCall q = ok rd) ∧
      (∀ e, rd = .Err e → ∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted ∧
        (k = ioNotFound → VecStringDefaultSpec) ∧
        (k ≠ ioNotFound → AllocFmtFormatSpec ∧
          IoErrCtxSpec rootIo root (alloc.vec.Vec String) ∧ ExternalsMore.IoRootSpec rootIo)) ∧
      (∀ dir, rd = .Ok dir → ∃ (pre : List std.fs.DirEntry) (dirLast : std.fs.ReadDir)
          (last : Option (core.result.Result std.fs.DirEntry IoError)) (dirEnd : std.fs.ReadDir),
          NextPrefix readDirNext dir (pre.map okEntry) dirLast ∧
          readDirNext dirLast = ok (last, dirEnd) ∧ dropsDir dirEnd ∧
          (last = none ∨ ∃ e, last = some (.Err e) ∧ ExternalsMore.IoRootSpec rootIo) ∧
          (pre ≠ [] ∨ last ≠ none → MessageSpecs ∧ IoErrCtxSpec rootIo root std.fs.DirEntry) ∧
          (pre ≠ [] → OsStrToStrSpec osBytes) ∧ (∀ d ∈ pre, FileNameIs d (nm d)) ∧
          (pre.filterMap nm ≠ [] → core.mem.size_of String = ok sz ∧ 0 < sz.val ∧
            max 4 (2 * (pre.filterMap nm).length) * sz.val ≤ Std.Isize.max))) :
    list_user self user ⦃ (result : core.result.Result (alloc.vec.Vec String) anyhow.Error) =>
      match result with
      | .Ok v => ∀ rd,
          (∀ q, pview q = userDirBytes (view self.path) user → readDirCall q = ok rd) →
          (∃ e, rd = .Err e ∧ ioErrorKind e = ok ioNotFound ∧ v.val = []) ∨
          ∃ dir, rd = .Ok dir ∧ ∀ (pre : List std.fs.DirEntry) dirLast last dirEnd,
            NextPrefix readDirNext dir (pre.map okEntry) dirLast →
            readDirNext dirLast = ok (last, dirEnd) → (∀ d, last ≠ some (.Ok d)) →
            last = none ∧ v.val.map utf8Bytes = (pre.filterMap nm).map (·.val)
      | .Err e' => root e' = ErrRoot.other ∧ ∀ rd,
          (∀ q, pview q = userDirBytes (view self.path) user → readDirCall q = ok rd) →
          (∃ e k, rd = .Err e ∧ ioErrorKind e = ok k ∧ k ≠ ioNotFound) ∨
          ∃ dir, rd = .Ok dir ∧ ∀ (pre : List std.fs.DirEntry) dirLast last dirEnd,
            NextPrefix readDirNext dir (pre.map okEntry) dirLast →
            readDirNext dirLast = ok (last, dirEnd) → (∀ d, last ≠ some (.Ok d)) →
            ∃ e, last = some (.Err e) ⦄ := by
  sorry

end keystore2.legacy_blob.LegacyBlobLoader
