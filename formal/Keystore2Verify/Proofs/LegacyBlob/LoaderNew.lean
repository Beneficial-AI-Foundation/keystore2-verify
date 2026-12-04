import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open legacy_blob.LegacyBlobLoader
open std.path.Path.Insts.AllocBorrowToOwnedPathBuf renaming to_owned → pathToOwned
/-- conditional: `new` never fails and returns a loader whose root has the bytes of `path`.
Hypothesis: the assumption about `Path::to_owned`, with the observations `pview` and `view` of
the bytes of paths.
Intent: doc comment legacy_blob.rs:291-292 (a loader with a root path of `path`). -/
theorem legacy_blob_loader_new_ok (path : std.path.Path)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hown : PathToOwnedSpec pview view) :
    ∃ pb, legacy_blob.LegacyBlobLoader.new path = ok { path := pb } ∧ view pb = pview path := by
  sorry

end Keystore2Verify.LegacyBlob
