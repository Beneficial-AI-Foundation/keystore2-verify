import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::make_legacy_keystore_entry_filename`

`make_legacy_keystore_entry_filename` returns `None` for an alias with a known prefix of Keystore
1.0, and the path `<root>/user_<user>/<uid>_<encoded alias>` of the entry otherwise.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::make_legacy_keystore_entry_filename`**

conditional: if the alias starts with one of the four prefixes of Keystore 1.0
(`hasKnownPrefix`), `make_legacy_keystore_entry_filename` returns `None`; in the Rust source this
path logs a warning and returns before the path is built. Otherwise, when `owning_user` returns
`user` for `uid`, it returns the path `<root>/user_<user>/<uid>_<encoded alias>`
(`entryFileBytes`). Hypotheses: the contract for `is_keystore_alias`. Only on the path of a known
prefix: the returning-log assumption `ExternalsMore.LogCallReturnsSpec` at the `warn!` of
legacy_blob.rs:924 (target `keystore2::legacy_blob`, level `Warn`): logging at `Warn` is disabled,
or `loc` and `log` return for that record. Only on the other path: the contract for
`encode_alias`; the outcome of `owning_user`; the assumptions about the external functions that
build and view paths (`PathSpecs`); and that twice the bytes of the result are at most
`isize::MAX` bytes (idealisation I5, as in `make_user_path_name_spec`).
Intent: the doc comment legacy_blob.rs:918-920 ("Legacy blob file names must not use known
keystore prefixes") and the comment at 922.
Intent: the doc comment legacy_blob.rs:918-920 ("user_<android user id>/<uid>_<alias>"). -/
@[step]
theorem make_legacy_keystore_entry_filename_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hik : IsKeystoreAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (user : utils.AndroidUserId)
    (hlog : hasKnownPrefix al.val = true →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Warn)
    (hps : hasKnownPrefix al.val = false → PathSpecs pview view)
    (henc : hasKnownPrefix al.val = false → EncodeAliasContract)
    (hu : hasKnownPrefix al.val = false → utils.AppUid.owning_user uid = ok user)
    (hlen : hasKnownPrefix al.val = false →
      2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max) :
    make_legacy_keystore_entry_filename self uid al ⦃ (result : Option std.path.PathBuf) =>
      (hasKnownPrefix al.val = true → result = none) ∧
      (hasKnownPrefix al.val = false → ∃ p, result = some p ∧
        view p = entryFileBytes (view self.path) user uid al.val) ⦄ := by
  sorry

end keystore2.legacy_blob.LegacyBlobLoader
