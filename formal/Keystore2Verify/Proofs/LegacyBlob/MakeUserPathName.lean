/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::make_user_path_name`

`make_user_path_name` never fails. It returns the path `<root>/user_<user>` of the directory of a
user.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

private lemma utf8Bytes_append (a b : String) :
    Keystore2Verify.ExternalsMore.utf8Bytes (a ++ b) =
      Keystore2Verify.ExternalsMore.utf8Bytes a ++ Keystore2Verify.ExternalsMore.utf8Bytes b := by
  unfold Keystore2Verify.ExternalsMore.utf8Bytes
  simp [String.toByteArray_append]

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::make_user_path_name`**

conditional: `make_user_path_name` never fails. It returns the path of the loader with the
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
@[step]
theorem make_user_path_name_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max) :
    make_user_path_name self user ⦃ (result : std.path.PathBuf) =>
      view result = userDirBytes (view self.path) user ⦄ := by
  obtain ⟨hclone, hpushS, -, -, -, hto, hpstr, hsderef, hts⟩ := hps
  have hsz : Std.Isize.max ≤ Std.Usize.max := by
    rcases System.Platform.numBits_eq with h | h <;>
      simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]
  have hl : (Keystore2Verify.ExternalsMore.utf8Bytes
      (Keystore2Verify.ExternalsMore.decimal user.val)).length ≤ Std.Usize.max := by
    have h1 : (utf8Bytes ("user_" ++ Keystore2Verify.ExternalsMore.decimal user.val)).length ≤
        (userDirBytes (view self.path) user).length := by
      unfold userDirBytes pathPush
      split_ifs <;> simp
      omega
    have h2 := utf8Bytes_append "user_" (Keystore2Verify.ExternalsMore.decimal user.val)
    have h3 := congrArg List.length h2
    simp only [List.length_append] at h3
    change (Keystore2Verify.ExternalsMore.utf8Bytes _).length ≤ _ at h1
    omega
  have := Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hclone self.path)
  have := fun p s => Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hpushS p s)
  unfold make_user_path_name
  step*
  step with Keystore2Verify.StepAdapters.string_push_str_spec hpstr dir
    (Keystore2Verify.ExternalsMore.decimal user.val) s1 (by rw [s1_post, s_post])
  step*
  rw [result_post, path_post, dir1_post, dir_post]
  rfl

end keystore2.legacy_blob.LegacyBlobLoader
