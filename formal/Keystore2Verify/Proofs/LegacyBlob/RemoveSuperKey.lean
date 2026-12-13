import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open legacy_blob.LegacyBlobLoader

/-! In each theorem `remove_super_key` removes the file `<root>/user_<user>/.masterkey`
(`superKeyFileBytes`) and may remove the directory `<root>/user_<user>` (`userDirBytes`). The
paths are pinned: a hypothesis about a file system call holds for every path with those bytes.
They are built by the external functions of `PathSpecs`, and twice the bytes of the longer path
are at most `isize::MAX` bytes (idealisation I5). Whether the file and the directory are removed
is file system state that the model does not represent. -/

/-- boundary(std::fs::remove_file): the statement pins the paths of the super key file and of the
directory of the user, and requires only that both removals return (`CallReturns`).
conditional: if the user directory is empty after the attempt to remove the super key file
returns, the Rust source also attempts to remove the directory; `remove_super_key` returns `()`
whenever both attempts return a Rust result, including an error. Hypotheses: the call
`fs::remove_file` on the super key file returns; `is_empty_user` returns `Ok true`; the call
`fs::remove_dir` on the directory of the user returns.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call sites:
legacy_blob.rs:1349, 1352.
Intent: the doc comment legacy_blob.rs:1344-1346 ("If this was the last entry in the user's
database, this function removes the user_<uid> directory as well"). -/
theorem remove_super_key_empty (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hr1 : ∀ q, pview q = superKeyFileBytes (view self.path) user →
      CallReturns (removeFileCall q))
    (his : is_empty_user self user = ok (.Ok true))
    (hr2 : ∀ q, pview q = userDirBytes (view self.path) user → CallReturns (removeDirCall q)) :
    remove_super_key self user = ok () := by
  sorry

/-- boundary(std::fs::remove_file): the statement pins the path of the super key file and
requires only that its removal returns (`CallReturns`).
conditional: if the user directory is not empty after the attempt to remove the super key file
returns, `remove_super_key` returns `()`. In the Rust source this path does not remove the
directory. Hypotheses: the call `fs::remove_file` on the super key file returns; `is_empty_user`
returns `Ok false`.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:1349.
Intent: the doc comment legacy_blob.rs:1344-1346 (the directory is removed only after the last
entry). -/
theorem remove_super_key_not_empty (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hr1 : ∀ q, pview q = superKeyFileBytes (view self.path) user →
      CallReturns (removeFileCall q))
    (his : is_empty_user self user = ok (.Ok false)) :
    remove_super_key self user = ok () := by
  sorry

/-- boundary(std::fs::remove_file): the statement pins the path of the super key file and
requires only that its removal returns (`CallReturns`).
conditional: if `is_empty_user` returns an error, `remove_super_key` treats it as "not empty" and
returns `()`. In the Rust source this path does not remove the directory. Hypotheses: as for
`remove_super_key_not_empty`, with `is_empty_user` returning `Err e`.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:1349.
Intent: the signature of `remove_super_key` (legacy_blob.rs:1347: it returns `()`, so a failure to
check the directory is not reported) and its doc comment 1344-1346. -/
theorem remove_super_key_empty_err (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId) (e : anyhow.Error)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hr1 : ∀ q, pview q = superKeyFileBytes (view self.path) user →
      CallReturns (removeFileCall q))
    (his : is_empty_user self user = ok (.Err e)) :
    remove_super_key self user = ok () := by
  sorry

end Keystore2Verify.LegacyBlob
