import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::make_blob_filename`

`make_blob_filename` returns the path of the blob file of a key: `<root>/user_<user>/<uid>_<encoded
prefix_alias>`.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::make_blob_filename`**

conditional: if `owning_user` returns `user` for `uid`, `make_blob_filename` returns the path
`<root>/user_<user>/<uid>_<encoded prefix_alias>` (`blobFileBytes`): the prefix, `_` and the alias
are encoded by `encode_alias`. The prefix and the alias hold the texts `tp` and `ta` (a Rust `&str`
is UTF-8 text). Hypotheses: the outcome of `owning_user`; the assumptions about the external
functions that build and view paths (`PathSpecs`); the contract for `encode_alias`; and that twice
the bytes of the result are at most `isize::MAX` bytes (idealisation I5, as in
`make_user_path_name_spec`).
Intent: the doc comment legacy_blob.rs:938-939 ("user_<android user id>/<uid>_<prefix>_<alias>")
and the test `test_move_keystore_entry` (legacy_blob/tests.rs:639-690), which finds the moved
file under the name that `make_blob_filename` gives. -/
@[step]
theorem make_blob_filename_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (henc : EncodeAliasContract) (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (al pre : Str) (ta tp : String) (hal : utf8Bytes ta = al.val)
    (hpre : utf8Bytes tp = pre.val)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (blobFileBytes (view self.path) user uid pre.val al.val).length ≤
      Std.Isize.max) :
    make_blob_filename self uid al pre ⦃ (result : std.path.PathBuf) =>
      view result = blobFileBytes (view self.path) user uid pre.val al.val ⦄ := by
  sorry

end keystore2.legacy_blob.LegacyBlobLoader
