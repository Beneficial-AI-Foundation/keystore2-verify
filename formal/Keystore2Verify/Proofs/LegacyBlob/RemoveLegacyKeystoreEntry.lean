import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open legacy_blob.LegacyBlobLoader

/-! In each theorem but the first, the alias does not start with one of the four prefixes of
Keystore 1.0, `owning_user` returns `user` for `uid`, and `remove_legacy_keystore_entry` removes
the file `<root>/user_<user>/<uid>_<encoded alias>` (`entryFileBytes`). Its bytes are pinned: the
hypothesis about `fs::remove_file` holds for every path with those bytes. The path is built by the
external functions of `PathSpecs` with the contracts for `is_keystore_alias` and `encode_alias`,
and twice its bytes are at most `isize::MAX` bytes (idealisation I5). Whether the file is removed is
file system state that the model does not represent. -/

/-- conditional: if the alias starts with one of the four prefixes (`hasKnownPrefix`),
`remove_legacy_keystore_entry` returns `Ok false`. In the Rust source this path logs a warning and
returns before any file is touched. Hypotheses: the contract for `is_keystore_alias` and the
assumptions about the logging calls.
Intent: the doc comment of `make_legacy_keystore_entry_filename` (legacy_blob.rs:918-920: "Legacy
blob file names must not use known keystore prefixes"). -/
theorem remove_legacy_keystore_entry_prefixed (hlog : LogSpecs) (hik : IsKeystoreAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (hpre : hasKnownPrefix al.val = true) :
    remove_legacy_keystore_entry self uid al = ok (.Ok false) := by
  sorry

/-- boundary(std::fs::remove_file): the statement pins the path of the entry and the outcome `Ok`
of `remove_file`.
conditional: if the file is removed and the empty-directory step succeeds,
`remove_legacy_keystore_entry` returns `Ok true`. Hypotheses: the outcome of `fs::remove_file`; the
outcome of `remove_user_dir_if_empty`; the string-context assumption; and the
assumption about `format`.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:839.
Intent: the doc comment legacy_blob.rs:832 ("Remove a legacy keystore entry by the name alias with
owner uid") and the caller legacykeystore/lib.rs:528-533, which deletes the entry after importing
it. -/
theorem remove_legacy_keystore_entry_removed (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (walks : anyhow.Error → Prop) (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Unit)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (hpre : hasKnownPrefix al.val = false) (user : utils.AndroidUserId)
    (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (r : Unit)
    (hrm : ∀ q, pview q = entryFileBytes (view self.path) user uid al.val →
      removeFileCall q = ok (.Ok r))
    (hdir : remove_user_dir_if_empty self user = ok (.Ok ())) :
    remove_legacy_keystore_entry self uid al = ok (.Ok true) := by
  sorry

/-- boundary(std::fs::remove_file): the statement pins the path of the entry and the outcome `Ok`
of `remove_file`.
conditional: if the file is removed and `remove_user_dir_if_empty` returns an error `e`,
`remove_legacy_keystore_entry` returns an error with the same root cause, although the file is
already removed. Hypotheses: those of `remove_legacy_keystore_entry_removed`, with the outcome
`Err e` of `remove_user_dir_if_empty`.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:839.
The cause chain of the observed error `e` returns the same root on every walk.
Intent: the code legacy_blob.rs:846-848 (the error of the clean-up is returned with a context) and
the doc comment of `remove_keystore_entry` (legacy_blob.rs:1099-1100), which counts the removal
of the user directory as part of the deletion. -/
theorem remove_legacy_keystore_entry_dir_err (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (walks : anyhow.Error → Prop) (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Unit)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (hpre : hasKnownPrefix al.val = false) (user : utils.AndroidUserId)
    (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (r : Unit)
    (hrm : ∀ q, pview q = entryFileBytes (view self.path) user uid al.val →
      removeFileCall q = ok (.Ok r))
    (e : anyhow.Error) (hwalk : walks e) (hdir : remove_user_dir_if_empty self user = ok (.Err e)) :
    ∃ e', remove_legacy_keystore_entry self uid al = ok (.Err e') ∧ root e' = root e := by
  sorry

/-- boundary(std::fs::remove_file): the statement pins the path of the entry and the error `e` of
`remove_file`.
conditional: if the removal fails with an error `e` of the kind `NotFound`,
`remove_legacy_keystore_entry` returns `Ok false`. In the Rust source this path does not touch the
user directory. Hypotheses: the outcome of `fs::remove_file`; the kind of `e` is `NotFound` (so
the retry loop does not repeat the call).
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:839.
Intent: the result type of `remove_legacy_keystore_entry` (legacy_blob.rs:833: `true` when an
entry was removed) and the code 840-842 (`NotFound` gives `Ok(false)`). -/
theorem remove_legacy_keystore_entry_not_found (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (hpre : hasKnownPrefix al.val = false) (user : utils.AndroidUserId)
    (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (e : IoError)
    (hrm : ∀ q, pview q = entryFileBytes (view self.path) user uid al.val →
      removeFileCall q = ok (.Err e))
    (hk : ioErrorKind e = ok ioNotFound) :
    remove_legacy_keystore_entry self uid al = ok (.Ok false) := by
  sorry

/-- boundary(std::fs::remove_file): the statement pins the path of the entry and the error `e` of
`remove_file`.
conditional: if the removal fails with an error `e` of a kind other than `NotFound` and
`Interrupted`, `remove_legacy_keystore_entry` returns an error whose root cause is an `io::Error`
(class `other`). In the Rust source this path does not touch the user directory. Hypotheses:
those of `remove_legacy_keystore_entry_not_found`, with the kind `k` of `e`; the `context`
assumption for an `io::Error`; and the message assumptions.
Premise `IoRootSpec rootIo`: the `io::Error` `e` is returned by a `std::fs` call (`IoFromFs`,
which the statement obtains from its hypothesis about that call), so it has no source and its
root cause is itself, of class `other`.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:839.
Intent: the Binder conversion at error.rs:277-288: an I/O failure from the OS is not a keystore2
error and reaches the caller as `SYSTEM_ERROR`. -/
theorem remove_legacy_keystore_entry_io_err (root : anyhow.Error → ErrRoot)
    (hmsg : MessageSpecs) (rootIo : IoError → ErrRoot)
    (hctx : IoErrCtxSpec rootIo root Bool)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view) (hik : IsKeystoreAliasContract) (henc : EncodeAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (hpre : hasKnownPrefix al.val = false) (user : utils.AndroidUserId)
    (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (e : IoError)
    (hrm : ∀ q, pview q = entryFileBytes (view self.path) user uid al.val →
      removeFileCall q = ok (.Err e))
    (k : IoErrorKind) (hk : ioErrorKind e = ok k) (hne : k ≠ ioNotFound) (hni : k ≠ ioInterrupted)
    (hroot : ExternalsMore.IoRootSpec rootIo) :
    ∃ e', remove_legacy_keystore_entry self uid al = ok (.Err e') ∧
      root e' = ErrRoot.other := by
  sorry

end Keystore2Verify.LegacyBlob
