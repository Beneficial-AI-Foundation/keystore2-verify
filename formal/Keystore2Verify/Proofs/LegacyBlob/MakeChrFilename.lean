import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open legacy_blob.LegacyBlobLoader

/-- conditional: if `owning_user` returns `user` for `uid`, `make_chr_filename` returns the path
`<root>/user_<user>/.<uid>_chr_<encoded prefix_alias>` (`chrFileBytes`). The prefix and the alias
hold the texts `tp` and `ta`. Hypotheses: the outcome of `owning_user`; the assumptions about the
external functions that build and view paths (`PathSpecs`); the contract for `encode_alias`; and
that twice the bytes of the result are at most `isize::MAX` bytes (idealisation I5, as in
`make_user_path_name_ok`).
Intent: the doc comment legacy_blob.rs:948-949
("user_<android user id>/.<uid>_chr_<prefix>_<alias>") and the test `test_move_keystore_entry`
(legacy_blob/tests.rs:639-690). -/
theorem make_chr_filename_ok (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (henc : EncodeAliasContract) (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (al pre : Str) (ta tp : String) (hal : utf8Bytes ta = al.val) (hpre : utf8Bytes tp = pre.val)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤
      Std.Isize.max) :
    ∃ p, make_chr_filename self uid al pre = ok p ∧
      view p = chrFileBytes (view self.path) user uid pre.val al.val := by
  sorry

end Keystore2Verify.LegacyBlob
