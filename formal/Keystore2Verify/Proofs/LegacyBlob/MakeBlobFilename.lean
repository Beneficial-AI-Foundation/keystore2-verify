import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open legacy_blob.LegacyBlobLoader

/-- conditional: if `owning_user` returns `user` for `uid`, `make_blob_filename` returns the path
`<root>/user_<user>/<uid>_<encoded prefix_alias>` (`blobFileBytes`): the prefix, `_` and the alias
are encoded by `encode_alias`. The prefix and the alias hold the texts `tp` and `ta` (a Rust `&str`
is UTF-8 text). Hypotheses: the outcome of `owning_user`; the assumptions about the external
functions that build and view paths (`PathSpecs`); the contract for `encode_alias`; and that twice
the bytes of the result are at most `isize::MAX` bytes (idealisation I5, as in
`make_user_path_name_ok`).
Intent: the doc comment legacy_blob.rs:938-939 ("user_<android user id>/<uid>_<prefix>_<alias>")
and the test `test_move_keystore_entry` (legacy_blob/tests.rs:639-690), which finds the moved
file under the name that `make_blob_filename` gives. -/
theorem make_blob_filename_ok (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (henc : EncodeAliasContract) (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (al pre : Str) (ta tp : String) (hal : utf8Bytes ta = al.val) (hpre : utf8Bytes tp = pre.val)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (blobFileBytes (view self.path) user uid pre.val al.val).length ≤
      Std.Isize.max) :
    ∃ p, make_blob_filename self uid al pre = ok p ∧
      view p = blobFileBytes (view self.path) user uid pre.val al.val := by
  sorry

end Keystore2Verify.LegacyBlob
