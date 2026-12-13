import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::make_super_key_filename`

`make_super_key_filename` never fails. It returns the path `<root>/user_<user>/.masterkey`.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::make_super_key_filename`**

conditional: `make_super_key_filename` never fails. It returns the path
`<root>/user_<user>/.masterkey` (`superKeyFileBytes`). Hypotheses: the assumptions about the
external functions that build and view paths (`PathSpecs`), and that twice the bytes of the result
are at most `isize::MAX` bytes (idealisation I5, as in `make_user_path_name_spec`).
Intent: the code legacy_blob.rs:958-962 and the caller `has_super_key` (legacy_blob.rs:1308-1311:
"Returns true if the given user has a super key"): the super key of a user is the file
`.masterkey` in the directory of the user. -/
@[step]
theorem make_super_key_filename_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max) :
    make_super_key_filename self user ⦃ (result : std.path.PathBuf) =>
      view result = superKeyFileBytes (view self.path) user ⦄ := by
  sorry

end keystore2.legacy_blob.LegacyBlobLoader
