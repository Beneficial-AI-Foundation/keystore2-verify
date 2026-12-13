import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::make_chr_filename`

`make_chr_filename` returns the path of the characteristics file of a key:
`<root>/user_<user>/.<uid>_chr_<encoded prefix_alias>`.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::make_chr_filename`**

conditional: if `owning_user` returns `user` for `uid`, `make_chr_filename` returns the path
`<root>/user_<user>/.<uid>_chr_<encoded prefix_alias>` (`chrFileBytes`). The prefix and the alias
hold the texts `tp` and `ta`. Hypotheses: the outcome of `owning_user`; the assumptions about the
external functions that build and view paths (`PathSpecs`); the contract for `encode_alias`; and
that twice the bytes of the result are at most `isize::MAX` bytes (idealisation I5, as in
`make_user_path_name_spec`).
Intent: the doc comment legacy_blob.rs:948-949
("user_<android user id>/.<uid>_chr_<prefix>_<alias>") and the test `test_move_keystore_entry`
(legacy_blob/tests.rs:639-690). -/
@[step]
theorem make_chr_filename_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (henc : EncodeAliasContract) (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (al pre : Str) (ta tp : String) (hal : utf8Bytes ta = al.val)
    (hpre : utf8Bytes tp = pre.val)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤
      Std.Isize.max) :
    make_chr_filename self uid al pre ⦃ (result : std.path.PathBuf) =>
      view result = chrFileBytes (view self.path) user uid pre.val al.val ⦄ := by
  sorry

end keystore2.legacy_blob.LegacyBlobLoader
