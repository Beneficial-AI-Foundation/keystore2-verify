import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open legacy_blob.LegacyBlobLoader
open std.path.PathBuf renaming as_path → pathBufAsPath

/-- boundary(std::fs::remove_dir): the statement pins the path `<root>/user_<user>`
(`userDirBytes`) and requires only that the removal returns (`CallReturns`); whether the directory
is removed is file system state that the model does not represent.
conditional: if the user directory is empty, `remove_user_dir_if_empty` tries to remove it and
returns `Ok ()`, whatever the removal returns. Hypotheses: `is_empty_user` returns `Ok true`; the
call `fs::remove_dir` that the retry loop makes returns, with `Ok` or with an error whose kind is
not `Interrupted`, on every path with the bytes of the directory; the assumptions about the
external functions that build and view paths (`PathSpecs`), with twice the bytes of the directory
at most `isize::MAX` bytes (idealisation I5); the `context` assumption for an `anyhow::Error`; and
the message assumptions.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:1233.
Intent: the doc comment of the caller `remove_keystore_entry` (legacy_blob.rs:1099-1100: "Also
removes the user_<uid> directory on the last migration"): an empty directory of the user is
removed, and a failed removal is not an error of the caller. -/
theorem remove_user_dir_if_empty_empty (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Bool) (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader)
    (user : utils.AndroidUserId) (his : is_empty_user self user = ok (.Ok true))
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (hr : ∀ q, pview q = userDirBytes (view self.path) user → CallReturns (removeDirCall q)) :
    remove_user_dir_if_empty self user = ok (.Ok ()) := by
  sorry

/-- conditional: if the directory iterator yields a first item, `remove_user_dir_if_empty` returns `Ok ()`. In
the Rust source this path returns before the directory is removed. Hypotheses: `is_empty_user`
returns `Ok false`; the `context` assumption for an `anyhow::Error`; and the message
assumptions.
Intent: legacy_blob.rs:1230-1235 skips removal and returns `Ok(())` when `is_empty_user` returns
`Ok false`. A first iterator item can be an entry or an error. Failure to open the directory
follows the separate error path (legacy_blob.rs:988-997). -/
theorem remove_user_dir_if_empty_not_empty (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Bool) (self : legacy_blob.LegacyBlobLoader)
    (user : utils.AndroidUserId) (his : is_empty_user self user = ok (.Ok false)) :
    remove_user_dir_if_empty self user = ok (.Ok ()) := by
  sorry

/-- conditional: if `is_empty_user` returns an error `e`, `remove_user_dir_if_empty` returns an
error with the same root cause. In the Rust source this path returns before the directory is
removed. The cause chain of the observed error `e` returns the same root on every walk.
Intent: legacy_blob.rs:1231-1233 propagates the directory-check error before attempting removal. -/
theorem remove_user_dir_if_empty_err (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Bool) (self : legacy_blob.LegacyBlobLoader)
    (user : utils.AndroidUserId) (e : anyhow.Error)
    (hwalk : walks e) (his : is_empty_user self user = ok (.Err e)) :
    ∃ e', remove_user_dir_if_empty self user = ok (.Err e') ∧ root e' = root e := by
  sorry

end Keystore2Verify.LegacyBlob
