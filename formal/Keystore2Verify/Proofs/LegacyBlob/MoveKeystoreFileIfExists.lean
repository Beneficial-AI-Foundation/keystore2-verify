import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open legacy_blob.LegacyBlobLoader
open core.ops.function renaming Fn → functionFn

/-! In each theorem `make_filename` is one of the two closures that `move_keystore_entry` passes
(`MakeFilenameClosure`: the file names of `make_blob_filename` or of `make_chr_filename` of the
loader `l`), and `src` and `dest` are its results for the source and the destination. -/

/-- boundary(std::fs::rename): the statement pins the source `src`, the destination `dest` and the
outcome `Ok` of `rename`; the move of the file, which replaces the destination, is file system
state that the model does not represent.
conditional: if the rename returns `Ok`, `move_keystore_file_if_exists` returns `Ok ()`. The Rust
source computes the source name first and then the destination name. Hypotheses: the outcomes of
the two calls of `make_filename` and of the call `fs::rename` from the source to the destination,
which the retry loop makes; the `context` assumption for an `io::Error`; and the message
assumptions.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:1170.
Intent: the doc comment of `move_keystore_file_if_exists` (legacy_blob.rs:1153-1156): the file is
moved from the source name to the destination name, which is overwritten silently; the test
`test_move_keystore_entry` (legacy_blob/tests.rs:639-690). -/
theorem move_keystore_file_if_exists_ok (root : anyhow.Error → ErrRoot)
    (hmsg : MessageSpecs) (rootIo : IoError → ErrRoot)
    (hctx : IoErrCtxLaw rootIo root Unit)
    (inst : functionFn legacy_blob.LegacyBlobLoader (utils.AppUid × Str × Str) std.path.PathBuf)
    (hmk : MakeFilenameClosure inst)
    (src_uid dest_uid : utils.AppUid) (src_alias dest_alias pre : Str)
    (l : legacy_blob.LegacyBlobLoader) (src dest : std.path.PathBuf)
    (hsrc : inst.call l (src_uid, src_alias, pre) = ok src)
    (hdest : inst.call l (dest_uid, dest_alias, pre) = ok dest)
    (hr : renameCall src dest = ok (.Ok ())) :
    move_keystore_file_if_exists inst src_uid dest_uid src_alias dest_alias pre l =
      ok (.Ok ()) := by
  sorry

/-- boundary(std::fs::rename): observe the source directory entry and the native result at the
rename of the two names returned by the production filename callback.
conditional: on a final `NotFound` result, an absent source gives success. With a present
source the caller receives the native I/O error with context.
open: verification of this intended behaviour is incomplete
Domain: first attempts that are final (`CallReturns`, idealisation I4), at legacy_blob.rs:1170.
Intent: legacy_blob.rs:1153-1156 specifies moving the file if it exists and successful completion
when the source is absent. The test at legacy_blob/tests.rs:653-670 exercises the absent-source
case with a temporary-directory callback. The production callbacks are at legacy_blob.rs:1202, 1216. -/
theorem move_keystore_file_if_exists_not_found (root : anyhow.Error → ErrRoot)
    (hmsg : MessageSpecs) (rootIo : IoError → ErrRoot) (hctx : IoErrCtxLaw rootIo root Unit)
    (hroot : ExternalsMore.IoRootSpec rootIo) (hkeq : IoKindEqSpec)
    (inst : functionFn legacy_blob.LegacyBlobLoader (utils.AppUid × Str × Str) std.path.PathBuf)
    (hmk : MakeFilenameClosure inst)
    (src_uid dest_uid : utils.AppUid) (src_alias dest_alias pre : Str)
    (l : legacy_blob.LegacyBlobLoader) (src dest : std.path.PathBuf)
    (hsrc : inst.call l (src_uid, src_alias, pre) = ok src)
    (hdest : inst.call l (dest_uid, dest_alias, pre) = ok dest)
    (e : IoError) (hr : renameCall src dest = ok (.Err e))
    (hk : ioErrorKind e = ok ioNotFound) (present : Bool)
    (hsource : sourcePresentAtRename src dest e = some present) :
    let moved := move_keystore_file_if_exists inst src_uid dest_uid src_alias dest_alias pre l
    match present with
    | false => moved = ok (.Ok ())
    | true => ∃ (msg : String) (wrapped : anyhow.Error),
        core.result.Result.Insts.AnyhowContext.context (T := Unit)
          (anyhow.context.ext.StdError.Blanket core.io.error.Error.Insts.CoreErrorError)
          alloc.string.String.Insts.CoreFmtDisplay (.Err e) msg = ok (.Err wrapped) ∧
        moved = ok (.Err wrapped) ∧ root wrapped = ErrRoot.other := by
  sorry

/-- boundary(std::fs::rename): the statement pins the source, the destination and the error `e` of
`rename`.
conditional: if the rename returns an error `e` whose kind `k` is neither `NotFound` nor
`Interrupted`, `move_keystore_file_if_exists` returns an error whose root cause is an
`io::Error` (class `other`). The hypotheses give the two filenames, the result of the rename,
the kind `k`, the `context` assumption for an `io::Error`, and the message assumptions.
Premise `IoRootSpec rootIo`: the `io::Error` `e` is returned by a `std::fs` call (`IoFromFs`,
which the statement obtains from its hypothesis about that call), so it has no source and its
root cause is itself, of class `other`.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:1170.
Intent: the Binder conversion at error.rs:277-288: an I/O failure from the OS is not a keystore2
error and reaches the caller as `SYSTEM_ERROR`. -/
theorem move_keystore_file_if_exists_err (root : anyhow.Error → ErrRoot)
    (hmsg : MessageSpecs) (rootIo : IoError → ErrRoot)
    (hctx : IoErrCtxLaw rootIo root Unit) (hkeq : IoKindEqSpec)
    (inst : functionFn legacy_blob.LegacyBlobLoader (utils.AppUid × Str × Str) std.path.PathBuf)
    (hmk : MakeFilenameClosure inst)
    (src_uid dest_uid : utils.AppUid) (src_alias dest_alias pre : Str)
    (l : legacy_blob.LegacyBlobLoader) (src dest : std.path.PathBuf)
    (hsrc : inst.call l (src_uid, src_alias, pre) = ok src)
    (hdest : inst.call l (dest_uid, dest_alias, pre) = ok dest)
    (e : IoError) (hr : renameCall src dest = ok (.Err e))
    (k : IoErrorKind) (hk : ioErrorKind e = ok k) (hne : k ≠ ioNotFound)
    (hni : k ≠ ioInterrupted)
    (hroot : ExternalsMore.IoRootSpec rootIo) :
    ∃ e', move_keystore_file_if_exists inst src_uid dest_uid src_alias dest_alias pre l =
      ok (.Err e') ∧ root e' = ErrRoot.other := by
  sorry

end Keystore2Verify.LegacyBlob
