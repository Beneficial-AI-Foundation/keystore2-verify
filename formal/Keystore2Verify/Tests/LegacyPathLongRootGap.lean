/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.LegacyBlob.MakeUserPathName
import Keystore2Verify.Proofs.LegacyBlob.MakeSuperKeyFilename

/-!
# Regression test for `make_user_path_name_spec` and `make_super_key_filename_spec` root length

Verifies that removing the unnecessary root-length bound (`hlen`) covers loaders whose root path
bytes exceed `isize::MAX / 2` without any extra precondition.
-/

namespace Keystore2Verify.Tests.LegacyPathLongRootGap
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.LegacyBlob

private lemma utf8Bytes_append_local (a b : String) :
    Keystore2Verify.ExternalsMore.utf8Bytes (a ++ b) =
      Keystore2Verify.ExternalsMore.utf8Bytes a ++ Keystore2Verify.ExternalsMore.utf8Bytes b := by
  unfold Keystore2Verify.ExternalsMore.utf8Bytes
  simp [String.toByteArray_append]

/-- A root path whose byte length exceeds `Isize.max / 2` violates the previous `hlen` guard for
`make_user_path_name_spec`. -/
theorem old_pre_rejected_user_dir (base : List Std.U8) (user : utils.AndroidUserId)
    (hbig : Std.Isize.max < 2 * base.length) :
    ¬ (2 * (userDirBytes base user).length ≤ Std.Isize.max) := by
  have hne : (utf8Bytes ("user_" ++ Keystore2Verify.ExternalsMore.decimal user.val)).head? ≠
      some 47#u8 := by
    change (Keystore2Verify.ExternalsMore.utf8Bytes
      ("user_" ++ Keystore2Verify.ExternalsMore.decimal user.val)).head? ≠ some 47#u8
    rw [utf8Bytes_append_local]
    have hu : Keystore2Verify.ExternalsMore.utf8Bytes "user_" =
        [117#u8, 115#u8, 101#u8, 114#u8, 95#u8] := by decide +kernel
    rw [hu]
    simp
  have hle : base.length ≤ (userDirBytes base user).length := by
    unfold userDirBytes pathPush
    simp only [hne, ↓reduceIte]
    split_ifs <;> simp
  omega

/-- A root path whose byte length exceeds `Isize.max / 2` violates the previous `hlen` guard for
`make_super_key_filename_spec`. -/
theorem old_pre_rejected_super_key (base : List Std.U8) (user : utils.AndroidUserId)
    (hbig : Std.Isize.max < 2 * base.length) :
    ¬ (2 * (superKeyFileBytes base user).length ≤ Std.Isize.max) := by
  have h1 := old_pre_rejected_user_dir base user hbig
  have hne : (utf8Bytes ".masterkey").head? ≠ some 47#u8 := by decide +kernel
  have hle : (userDirBytes base user).length ≤ (superKeyFileBytes base user).length := by
    unfold superKeyFileBytes pathPush
    simp only [hne, ↓reduceIte]
    split_ifs <;> simp
  omega

/-- Under the tightened specs, `make_user_path_name_spec` and `make_super_key_filename_spec`
require only `PathSpecs` with no root-length bound. -/
theorem new_pre_accepted (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId) :
    legacy_blob.LegacyBlobLoader.make_user_path_name self user
      ⦃ (result : std.path.PathBuf) => view result = userDirBytes (view self.path) user ⦄ ∧
    legacy_blob.LegacyBlobLoader.make_super_key_filename self user
      ⦃ (result : std.path.PathBuf) => view result = superKeyFileBytes (view self.path) user ⦄ :=
  ⟨legacy_blob.LegacyBlobLoader.make_user_path_name_spec pview view hps self user,
   legacy_blob.LegacyBlobLoader.make_super_key_filename_spec pview view hps self user⟩

/-- Concrete witness that root byte lists exceeding `Isize.max / 2` exist. -/
theorem premises_satisfiable :
    ∃ base : List Std.U8, Std.Isize.max < 2 * base.length :=
  ⟨List.replicate (Std.Isize.max.toNat / 2 + 1) 97#u8, by
    have hm : 0 ≤ Std.Isize.max := by
      rcases System.Platform.numBits_eq with h | h <;> simp [Isize.max, Isize.numBits, h]
    simp only [List.length_replicate]
    omega⟩

end Keystore2Verify.Tests.LegacyPathLongRootGap
