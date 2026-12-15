import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::remove_super_key`

`remove_super_key` removes the super key file of a user and, when the user has no other entry,
the directory of the user. It ignores the errors of both removals and returns `()`.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

/-! `remove_super_key` removes the file `<root>/user_<user>/.masterkey` (`superKeyFileBytes`)
and may remove the directory `<root>/user_<user>` (`userDirBytes`). The paths are pinned: a
hypothesis about a file system call holds for every path with those bytes. They are built by the
external functions of `PathSpecs`, and twice the bytes of the longer path are at most `isize::MAX`
bytes (idealisation I5). Whether the file and the directory are removed is file system state that
the model does not represent. -/

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::remove_super_key`**

boundary(std::fs::remove_file): the statement pins the paths of the super key file and of the
directory of the user, and requires only that the removals return (`CallReturns`).
conditional: after the attempt to remove the super key file returns, `is_empty_user` returns `r`.
If the user directory is empty (`r` is `Ok true`), the Rust source also attempts to remove the
directory. If it is not empty (`Ok false`), or `is_empty_user` returns an error (treated as "not
empty"), the Rust source does not remove the directory. In each case `remove_super_key` returns
`()`, whatever the removals return. Hypotheses: the call `fs::remove_file` on the super key file
returns; the outcome of `is_empty_user`; only when `r` is `Ok true`, the call `fs::remove_dir` on
the directory of the user returns.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call sites:
legacy_blob.rs:1349, 1352.
Intent: the doc comment legacy_blob.rs:1344-1346 ("If this was the last entry in the user's
database, this function removes the user_<uid> directory as well").
Intent: the doc comment legacy_blob.rs:1344-1346 (the directory is removed only after the last
entry).
Intent: the signature of `remove_super_key` (legacy_blob.rs:1347: it returns `()`, so a failure to
check the directory is not reported) and its doc comment 1344-1346. -/
@[step]
theorem remove_super_key_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hr1 : ∀ q, pview q = superKeyFileBytes (view self.path) user →
      CallReturns (removeFileCall q))
    (r : core.result.Result Bool anyhow.Error) (his : is_empty_user self user = ok r)
    (hr2 : r = .Ok true →
      ∀ q, pview q = userDirBytes (view self.path) user → CallReturns (removeDirCall q)) :
    remove_super_key self user ⦃ (result : Unit) =>
      result = () ⦄ := by
  sorry

end keystore2.legacy_blob.LegacyBlobLoader
