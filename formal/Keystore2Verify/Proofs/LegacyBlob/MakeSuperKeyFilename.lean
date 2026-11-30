import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open legacy_blob.LegacyBlobLoader

/-- conditional: `make_super_key_filename` never fails. It returns the path
`<root>/user_<user>/.masterkey` (`superKeyFileBytes`). Hypotheses: the assumptions about the
external functions that build and view paths (`PathSpecs`), and that twice the bytes of the result
are at most `isize::MAX` bytes (idealisation I5, as in `make_user_path_name_ok`).
Intent: the code legacy_blob.rs:958-962 and the caller `has_super_key` (legacy_blob.rs:1308-1311:
"Returns true if the given user has a super key"): the super key of a user is the file
`.masterkey` in the directory of the user. -/
theorem make_super_key_filename_ok (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max) :
    ∃ p, make_super_key_filename self user = ok p ∧
      view p = superKeyFileBytes (view self.path) user := by
  sorry

end Keystore2Verify.LegacyBlob
