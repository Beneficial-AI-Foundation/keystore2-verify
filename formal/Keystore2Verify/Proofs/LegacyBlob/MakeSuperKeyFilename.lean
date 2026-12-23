/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.LegacyBlob.MakeUserPathName
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::make_super_key_filename`

`make_super_key_filename` never fails. It returns the path `<root>/user_<user>/.masterkey`.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::make_super_key_filename`**

conditional: `make_super_key_filename` never fails. It returns the path
`<root>/user_<user>/.masterkey` (`superKeyFileBytes`). Hypotheses: the assumptions about the
external functions that build and view paths (`PathSpecs`).
Intent: the code legacy_blob.rs:958-962 and the caller `has_super_key` (legacy_blob.rs:1308-1311:
"Returns true if the given user has a super key"): the super key of a user is the file
`.masterkey` in the directory of the user. -/
@[step]
theorem make_super_key_filename_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId) :
    make_super_key_filename self user ⦃ (result : std.path.PathBuf) =>
      view result = superKeyFileBytes (view self.path) user ⦄ := by
  have hpushStr := hps.2.2.1
  have hv : (toStr ".masterkey").val = utf8Bytes ".masterkey" := by decide +kernel
  unfold make_super_key_filename
  step with make_user_path_name_spec pview view hps self user as ⟨path, hpath⟩
  step with Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hpushStr path (toStr ".masterkey"))
  rw [‹view _ = _›, hpath, hv]
  rfl

end keystore2.legacy_blob.LegacyBlobLoader
