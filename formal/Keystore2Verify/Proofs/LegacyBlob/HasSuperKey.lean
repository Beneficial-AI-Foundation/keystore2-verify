import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.LegacyBlob.MakeSuperKeyFilename

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::has_super_key`

`has_super_key` returns whether the super key file of a user is a file.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open std.path.Path renaming is_file → pathIsFile

private lemma utf8Bytes_append' (a b : String) :
    Keystore2Verify.ExternalsMore.utf8Bytes (a ++ b) =
      Keystore2Verify.ExternalsMore.utf8Bytes a ++ Keystore2Verify.ExternalsMore.utf8Bytes b := by
  unfold Keystore2Verify.ExternalsMore.utf8Bytes
  simp [String.toByteArray_append]

private lemma userPath_ok (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max) :
    ∃ r, make_user_path_name self user = ok r ∧ view r = userDirBytes (view self.path) user := by
  obtain ⟨hclone, hpushS, -, -, -, hto, hpstr, hsderef, hts⟩ := hps
  obtain ⟨q, hq, hvq⟩ := hclone self.path
  have hd := hto (toStr "user_") "user_" (by decide +kernel)
  have hdec := hts.2.1 user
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
    have h2 := utf8Bytes_append' "user_" (Keystore2Verify.ExternalsMore.decimal user.val)
    have h3 := congrArg List.length h2
    simp only [List.length_append] at h3
    change (Keystore2Verify.ExternalsMore.utf8Bytes _).length ≤ _ at h1
    omega
  obtain ⟨t, ht, htv⟩ := hsderef _ hl
  have hp := hpstr "user_" (Keystore2Verify.ExternalsMore.decimal user.val) t htv.symm
  obtain ⟨r, hr, hvr⟩ := hpushS q ("user_" ++ Keystore2Verify.ExternalsMore.decimal user.val)
  refine ⟨r, ?_, by rw [hvr, hvq]; rfl⟩
  unfold make_user_path_name
  simp only [hq, hd, hdec, ht, hp, hr, bind_ok]

private lemma superKey_ok (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max) :
    ∃ r, make_super_key_filename self user = ok r ∧
      view r = superKeyFileBytes (view self.path) user := by
  have hne : (utf8Bytes ".masterkey").head? ≠ some 47#u8 := by decide +kernel
  have hlen1 : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max := by
    have : (userDirBytes (view self.path) user).length ≤
        (superKeyFileBytes (view self.path) user).length := by
      unfold superKeyFileBytes pathPush
      simp only [hne, ↓reduceIte]
      split_ifs <;> simp
    omega
  obtain ⟨r, hr, hvr⟩ := userPath_ok pview view hps self user hlen1
  obtain ⟨-, hpushS, hpushStr, -, -, -, -, -, -⟩ := hps
  obtain ⟨q, hq, hvq⟩ := hpushStr r (toStr ".masterkey")
  have hv : (toStr ".masterkey").val = utf8Bytes ".masterkey" := by decide +kernel
  refine ⟨q, ?_, ?_⟩
  · unfold make_super_key_filename
    simp only [hr, hq, bind_ok]
  · rw [hvq, hvr]
    simp only [hv]
    rfl

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::has_super_key`**

boundary(std::path::Path::is_file): the statement pins the path
`<root>/user_<user>/.masterkey` (`superKeyFileBytes`) and the outcome `b` of `is_file`; whether
the file exists is file system state that the model does not represent.
conditional: `has_super_key` returns what `is_file` returns on the super key file of the user: a
missing file gives `false`; there is no error case. Hypotheses: the outcome of `is_file` on every
path with those bytes; the assumptions about the external functions that build and view paths
(`PathSpecs`); and that twice the bytes of the path are at most `isize::MAX` bytes (idealisation
I5).
Intent: the doc comment legacy_blob.rs:1308 ("Returns true if the given user has a super key") and
the caller legacy_importer.rs:858-861. -/
@[step]
theorem has_super_key_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId) (b : Bool)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hf : ∀ p, pview p = superKeyFileBytes (view self.path) user → pathIsFile p = ok b) :
    has_super_key self user ⦃ (result : Bool) =>
      result = b ⦄ := by
  obtain ⟨r, hr, hvr⟩ := superKey_ok pview view hps self user hlen
  obtain ⟨-, -, -, hderef, -, -, -, -, -⟩ := hps
  obtain ⟨p, hp, hvp⟩ := hderef r
  unfold has_super_key
  simp only [hr, hp, bind_ok]
  rw [hf p (by rw [hvp, hvr]), Aeneas.Std.WP.spec_ok]

end keystore2.legacy_blob.LegacyBlobLoader
