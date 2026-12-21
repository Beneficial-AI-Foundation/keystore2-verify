/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::new`

`new` never fails. It returns a loader whose root is the path it is given.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::new`**

conditional: `new` never fails and returns a loader whose root has the bytes of `path`.
Hypothesis: the assumption about `Path::to_owned`, with the observations `pview` and `view` of
the bytes of paths.
Intent: doc comment legacy_blob.rs:291-292 (a loader with a root path of `path`). -/
@[step]
theorem new_spec (path : std.path.Path)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hown : PathToOwnedSpec pview view) :
    new path ⦃ (result : legacy_blob.LegacyBlobLoader) =>
      ∃ pb, result = { path := pb } ∧ view pb = pview path ⦄ := by
  have := Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hown path)
  unfold new
  step*

end keystore2.legacy_blob.LegacyBlobLoader
