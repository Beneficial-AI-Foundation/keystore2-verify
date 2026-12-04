import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open legacy_blob.LegacyBlobLoader
open std.path.Path renaming is_file → pathIsFile

/-- boundary(std::path::Path::is_file): the statement pins the path
`<root>/user_<user>/.masterkey` (`superKeyFileBytes`) and the outcome `b` of `is_file`; whether
the file exists is file system state that the model does not represent.
conditional: `has_super_key` returns what `is_file` returns on the super key file of the user: a
missing file gives `false`; there is no error case. Hypotheses: the outcome of `is_file` on every
path with those bytes; the assumptions about the external functions that build and view paths
(`PathSpecs`); and that twice the bytes of the path are at most `isize::MAX` bytes (idealisation
I5).
Intent: the doc comment legacy_blob.rs:1308 ("Returns true if the given user has a super key") and
the caller legacy_importer.rs:858-861. -/
theorem has_super_key_ok (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId) (b : Bool)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hf : ∀ p, pview p = superKeyFileBytes (view self.path) user → pathIsFile p = ok b) :
    has_super_key self user = ok b := by
  sorry

end Keystore2Verify.LegacyBlob
