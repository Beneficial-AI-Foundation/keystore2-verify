import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open legacy_blob.LegacyBlobLoader

/-- conditional: `make_user_path_name` never fails. It returns the path of the loader with the
component `user_<user>` pushed, the user in decimal: its bytes are `userDirBytes` of the bytes of
the root. Hypotheses: the assumptions about the external functions that build and view paths
(`PathSpecs`, with the observations `pview` and `view` of the bytes of paths), and that twice the
bytes of the result are at most `isize::MAX` bytes: `push` grows the clone of the root to at most
double its length, and above `isize::MAX` bytes Rust panics with a capacity overflow, which the
model does not represent (idealisation I5).
Intent: the doc comments of `make_legacy_keystore_entry_filename`, `make_blob_filename` and
`make_chr_filename` (legacy_blob.rs:918-919, 938-939, 948-949: the files of a user are in
`user_<android user id>`) and the test `test_move_keystore_entry` (legacy_blob/tests.rs:639-690),
which puts the files of user 0 in `user_0`. -/
theorem make_user_path_name_ok (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max) :
    ∃ p, make_user_path_name self user = ok p ∧ view p = userDirBytes (view self.path) user := by
  sorry

end Keystore2Verify.LegacyBlob
