import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::remove_legacy_keystore_entry`

`remove_legacy_keystore_entry` removes the file of an entry of Keystore 1.0 and then the user
directory when it is empty. It returns whether the file existed, and `Ok false` for an alias with
a known prefix.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::remove_legacy_keystore_entry`**

boundary(std::fs::remove_file): when the alias does not start with one of the four prefixes of
Keystore 1.0, `owning_user` returns `user` for `uid` and `remove_legacy_keystore_entry` removes the
file `<root>/user_<user>/<uid>_<encoded alias>` (`entryFileBytes`). Its bytes are pinned: the
hypothesis about `fs::remove_file` holds for every path with those bytes. The statement pins the
outcome `rm` of `remove_file` and the outcome `rdir` of `remove_user_dir_if_empty`. Whether the
file is removed is file system state that the model does not represent.
conditional: if the alias starts with one of the four prefixes (`hasKnownPrefix`),
`remove_legacy_keystore_entry` returns `Ok false`; in the Rust source this path logs a warning and
returns before any file is touched. Otherwise:
if the removal fails with an error of the kind `NotFound`, it returns `Ok false`, and if it fails
with an error of a kind other than `NotFound` and `Interrupted`, it returns an error whose root
cause is an `io::Error` (class `other`); in the Rust source these paths do not touch the user
directory;
if the file is removed and the empty-directory step returns `Ok`, it returns `Ok true`; if that
step returns an error `e`, it returns an error with the same root cause, although the file is
already removed; the cause chain of the observed error `e` returns the same root on every walk.
Hypotheses: the contract for `is_keystore_alias`. Only on the path of a known prefix: the
returning-log assumption `ExternalsMore.LogCallReturnsSpec` at the `warn!` of
`make_legacy_keystore_entry_filename` (legacy_blob.rs:924, target `keystore2::legacy_blob`, level
`Warn`): logging at `Warn` is disabled, or `loc` and `log` return for that record. Only on the
other path: the path is built by the external
functions of `PathSpecs` with the contract for `encode_alias`, and twice its bytes are at most
`isize::MAX` bytes (idealisation I5); the outcome of `owning_user`; the outcome `rm` of
`fs::remove_file`. On an error of `remove_file`: its kind, not `Interrupted` (so the retry loop does
not repeat the call), and for a kind other than `NotFound` the `context` assumption for an
`io::Error`, the message assumptions and the premise `IoRootSpec rootIo`: the `io::Error` `e` is
returned by a `std::fs` call (`IoFromFs`, which the statement obtains from its hypothesis about that
call), so it has no source and its root cause is itself, of class `other`. When the file is removed:
the outcome `rdir` of `remove_user_dir_if_empty`, the string-context assumption, the assumption
about `format`, and `walks e` for an error `e` of that step.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:839.
Intent: the doc comment of `make_legacy_keystore_entry_filename` (legacy_blob.rs:918-920: "Legacy
blob file names must not use known keystore prefixes").
Intent: the doc comment legacy_blob.rs:832 ("Remove a legacy keystore entry by the name alias with
owner uid") and the caller legacykeystore/lib.rs:528-533, which deletes the entry after importing
it.
Intent: the code legacy_blob.rs:846-848 (the error of the clean-up is returned with a context) and
the doc comment of `remove_keystore_entry` (legacy_blob.rs:1099-1100), which counts the removal
of the user directory as part of the deletion.
Intent: the result type of `remove_legacy_keystore_entry` (legacy_blob.rs:833: `true` when an
entry was removed) and the code 840-842 (`NotFound` gives `Ok(false)`).
Intent: the Binder conversion at error.rs:277-288: an I/O failure from the OS is not a keystore2
error and reaches the caller as `SYSTEM_ERROR`. -/
@[step]
theorem remove_legacy_keystore_entry_spec (hik : IsKeystoreAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (user : utils.AndroidUserId) (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (walks : anyhow.Error → Prop) (rm : core.result.Result Unit IoError)
    (rdir : core.result.Result Unit anyhow.Error)
    (hlog : hasKnownPrefix al.val = true →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Warn)
    (hps : hasKnownPrefix al.val = false → PathSpecs pview view)
    (henc : hasKnownPrefix al.val = false → EncodeAliasContract)
    (hu : hasKnownPrefix al.val = false → utils.AppUid.owning_user uid = ok user)
    (hlen : hasKnownPrefix al.val = false →
      2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (hrm : hasKnownPrefix al.val = false →
      ∀ q, pview q = entryFileBytes (view self.path) user uid al.val → removeFileCall q = ok rm)
    (hk : hasKnownPrefix al.val = false → ∀ e, rm = .Err e →
      ∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted ∧
        (k ≠ ioNotFound → MessageSpecs ∧ IoErrCtxSpec rootIo root Bool ∧
          ExternalsMore.IoRootSpec rootIo))
    (hdir : hasKnownPrefix al.val = false → rm = .Ok () →
      remove_user_dir_if_empty self user = ok rdir ∧ AllocFmtFormatSpec ∧
        ExternalsMore.AnyWalkedCtxSpec walks root Unit ∧ ∀ e, rdir = .Err e → walks e) :
    remove_legacy_keystore_entry self uid al
      ⦃ (result : core.result.Result Bool anyhow.Error) =>
      (hasKnownPrefix al.val = true → result = .Ok false) ∧
      (hasKnownPrefix al.val = false →
        (∀ e, rm = .Err e → ioErrorKind e = ok ioNotFound → result = .Ok false) ∧
        (∀ e k, rm = .Err e → ioErrorKind e = ok k → k ≠ ioNotFound →
          ∃ e', result = .Err e' ∧ root e' = ErrRoot.other) ∧
        (rm = .Ok () → rdir = .Ok () → result = .Ok true) ∧
        (rm = .Ok () → ∀ e, rdir = .Err e → ∃ e', result = .Err e' ∧ root e' = root e)) ⦄ := by
  sorry

end keystore2.legacy_blob.LegacyBlobLoader
