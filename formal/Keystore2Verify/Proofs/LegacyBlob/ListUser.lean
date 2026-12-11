import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open legacy_blob.LegacyBlobLoader
open std.fs.ReadDir.Insts renaming
  CoreIterTraitsIteratorIteratorResultDirEntryError.next → readDirNext

/-! In each theorem `list_user` reads the directory `<root>/user_<user>` (`userDirBytes`, built by
`make_user_path_name`). Its bytes are pinned: a hypothesis about `fs::read_dir` holds for every
path with those bytes. The paths are built by the external functions of `PathSpecs`, and twice
the bytes of the directory are at most `isize::MAX` bytes (idealisation I5). -/

/-- boundary(std::fs::read_dir): the statement pins the path `<root>/user_<user>`, the outcome
`Ok dir` of `read_dir` and every result of `next`; the entries of a directory are file system
state that the model does not represent.
dropped effect: the directory handle is dropped when the loop ends, which closes the directory
(`closedir`); the drop asserts that `closedir` succeeds and can panic. The translation has no
function for this drop (idealisation I1): the premise `dropsDir dirEnd` states that it returns.
conditional: if the directory of the user is read and its entries are the directory entries
`entries` (none of them an error), `list_user` returns the names of the entries, in the order of
`next`, without the entries whose name is not valid UTF-8. `nm d` is the name that the calls on the
entry `d` return, `none` for a name that is not valid UTF-8. Hypotheses: the outcome of
`fs::read_dir`; the results of `next` (`NextPrefix` for the entries, then `none` from `dirEnd`);
the calls that give the name of each entry; the assumptions about `to_string` of a `&str` and
`OsStr::to_str`; the `context` assumption for an `io::Error`; the message assumptions; and that
the vector of names fits: it grows by doubling from 4 elements of `sz` bytes each, and above
`isize::MAX` bytes Rust panics with a capacity overflow (idealisation I5).
The assumption about `OsStr::to_str` is exact for the bytes `osBytes` of a file name: a valid UTF-8
name is kept with its bytes and any other name gives `None`.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:1015.
Intent: doc comment legacy_blob.rs:1011-1012 (all entries of the user, the unchanged file names). -/
theorem list_user_ok (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (rootIo : IoError → ErrRoot)
    (hctx : IoErrCtxSpec rootIo root std.fs.DirEntry) (hts : StrToStringSpec)
    (osBytes : std.ffi.os_str.OsStr → List Std.U8)
    (hto : OsStrToStrSpec osBytes)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (dir : std.fs.ReadDir)
    (hr : ∀ q, pview q = userDirBytes (view self.path) user → readDirCall q = ok (.Ok dir))
    (entries : List std.fs.DirEntry) (dirLast dirEnd : std.fs.ReadDir)
    (hrun : NextPrefix readDirNext dir (entries.map okEntry) dirLast)
    (hlast : readDirNext dirLast = ok (none, dirEnd))
    (dropsDir : std.fs.ReadDir → Prop) (hdrop : dropsDir dirEnd)
    (nm : std.fs.DirEntry → Option Str) (hnm : ∀ d ∈ entries, FileNameIs d (nm d))
    (sz : Std.Usize) (hsz : core.mem.size_of String = ok sz) (hpos : 0 < sz.val)
    (hcap : max 4 (2 * (entries.filterMap nm).length) * sz.val ≤ Std.Isize.max) :
    ∃ v, list_user self user = ok (.Ok v) ∧
      v.val.map utf8Bytes = (entries.filterMap nm).map (·.val) := by
  sorry

/-- boundary(std::fs::read_dir): the statement pins the path `<root>/user_<user>`, the outcome
`Ok dir` of `read_dir` and the results of `next` up to the error.
dropped effect: the directory handle `dir2` is dropped at the error, which closes the directory;
the premise `dropsDir dir2` states that the drop returns (idealisation I1, as in `list_user_ok`).
conditional: if the directory of the user is read, the entries `pre` (none of them an error) are
followed by an entry that is the error `e`, `list_user` returns an error whose root cause is an
`io::Error` (class `other`). The names read before the error are dropped. In the Rust source the
function returns at the error, so the iterator is not called again and nothing is assumed about
what it would yield. Hypotheses: those of `list_user_ok`, with the calls of `next` for `pre`
(`NextPrefix`, which leaves the iterator `dir1`), one call of `next` on `dir1` that returns `Err
e`, a call of each entry of `pre` that returns a name, and the bound on the vector of the names
read before the error.
Premise `IoRootSpec rootIo`: the `io::Error` `e` is returned by a `std::fs` call (`IoFromFs`,
which the statement obtains from its hypothesis about that call), so it has no source and its
root cause is itself, of class `other`.
The assumption about `OsStr::to_str` is exact for the bytes `osBytes` of a file name.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:1015.
Intent: the Binder conversion at error.rs:277-288: a failure to read a directory entry is not a
keystore2 error and reaches the caller as `SYSTEM_ERROR`. -/
theorem list_user_entry_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (rootIo : IoError → ErrRoot)
    (hctx : IoErrCtxSpec rootIo root std.fs.DirEntry) (hts : StrToStringSpec)
    (osBytes : std.ffi.os_str.OsStr → List Std.U8)
    (hto : OsStrToStrSpec osBytes)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (dir : std.fs.ReadDir)
    (hr : ∀ q, pview q = userDirBytes (view self.path) user → readDirCall q = ok (.Ok dir))
    (pre : List std.fs.DirEntry) (dir1 dir2 : std.fs.ReadDir) (e : IoError)
    (hpre : NextPrefix readDirNext dir (pre.map okEntry) dir1)
    (hn : readDirNext dir1 = ok (some (.Err e), dir2))
    (dropsDir : std.fs.ReadDir → Prop) (hdrop : dropsDir dir2)
    (hnm : ∀ d ∈ pre, ∃ o, FileNameIs d o)
    (sz : Std.Usize) (hsz : core.mem.size_of String = ok sz) (hpos : 0 < sz.val)
    (hcap : max 4 (2 * pre.length) * sz.val ≤ Std.Isize.max)
    (hroot : ExternalsMore.IoRootSpec rootIo) :
    ∃ e', list_user self user = ok (.Err e') ∧ root e' = ErrRoot.other := by
  sorry

/-- boundary(std::fs::read_dir): the statement pins the path `<root>/user_<user>` and the error
`e` of `read_dir`.
conditional: if reading the directory of the user returns an error `e` of the kind `NotFound`,
`list_user` returns `Ok` of the empty list. Hypotheses: the outcome of `fs::read_dir`; the kind of
`e` is `NotFound`; and the assumption about `default` of a vector of strings.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:1015.
Intent: the test `list_non_existing_user` (legacy_blob/tests.rs:617-624): a user without a
directory has no entries. -/
theorem list_user_not_found (hdef : VecStringDefaultSpec)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max) (e : IoError)
    (hr : ∀ q, pview q = userDirBytes (view self.path) user → readDirCall q = ok (.Err e))
    (hk : ioErrorKind e = ok ioNotFound) :
    ∃ v, list_user self user = ok (.Ok v) ∧ v.val = [] := by
  sorry

/-- boundary(std::fs::read_dir): the statement pins the path `<root>/user_<user>` and the error
`e` of `read_dir`.
conditional: if reading the directory of the user returns an error `e` of a kind other than
`NotFound` and `Interrupted`, `list_user` returns an error whose root cause is an `io::Error`
(class `other`). Hypotheses: the outcome of `fs::read_dir`; the kind `k` of `e`; the `context`
assumption for an `io::Error`; and the assumption about `format`.
Premise `IoRootSpec rootIo`: the `io::Error` `e` is returned by a `std::fs` call (`IoFromFs`,
which the statement obtains from its hypothesis about that call), so it has no source and its
root cause is itself, of class `other`.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:1015.
Intent: the Binder conversion at error.rs:277-288: an I/O failure from the OS is not a keystore2
error and reaches the caller as `SYSTEM_ERROR`. -/
theorem list_user_open_err (root : anyhow.Error → ErrRoot) (hfmt : AllocFmtFormatSpec)
    (rootIo : IoError → ErrRoot)
    (hctx : IoErrCtxSpec rootIo root (alloc.vec.Vec String))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max) (e : IoError)
    (hr : ∀ q, pview q = userDirBytes (view self.path) user → readDirCall q = ok (.Err e))
    (k : IoErrorKind) (hk : ioErrorKind e = ok k)
    (hne : k ≠ ioNotFound) (hni : k ≠ ioInterrupted)
    (hroot : ExternalsMore.IoRootSpec rootIo) :
    ∃ e', list_user self user = ok (.Err e') ∧ root e' = ErrRoot.other := by
  sorry

end Keystore2Verify.LegacyBlob
