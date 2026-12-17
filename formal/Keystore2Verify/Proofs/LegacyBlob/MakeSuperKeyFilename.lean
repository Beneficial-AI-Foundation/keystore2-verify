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
  have hne : (utf8Bytes ".masterkey").head? ≠ some 47#u8 := by decide +kernel
  have hlen1 : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max := by
    have : (userDirBytes (view self.path) user).length ≤
        (superKeyFileBytes (view self.path) user).length := by
      unfold superKeyFileBytes pathPush
      simp only [hne, ↓reduceIte]
      split_ifs <;> simp
    omega
  have hpushStr := hps.2.2.1
  have hv : (toStr ".masterkey").val = utf8Bytes ".masterkey" := by decide +kernel
  unfold make_super_key_filename
  step with make_user_path_name_spec pview view hps self user hlen1 as ⟨path, hpath⟩
  step with Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hpushStr path (toStr ".masterkey"))
  rw [‹view _ = _›, hpath, hv]
  rfl

end keystore2.legacy_blob.LegacyBlobLoader
