/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.LegacyBlob.MakeUserPathName
import Keystore2Verify.Proofs.Utils.AppUid

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::make_chr_filename`

`make_chr_filename` returns the path of the characteristics file of a key:
`<root>/user_<user>/.<uid>_chr_<encoded prefix_alias>`.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.LegacyBlob

private lemma utf8Bytes_append' (a b : String) :
    Keystore2Verify.ExternalsMore.utf8Bytes (a ++ b) =
      Keystore2Verify.ExternalsMore.utf8Bytes a ++ Keystore2Verify.ExternalsMore.utf8Bytes b := by
  unfold Keystore2Verify.ExternalsMore.utf8Bytes
  simp [String.toByteArray_append]

private lemma pathPush_len (base s : List Std.U8) : s.length ≤ (pathPush base s).length := by
  unfold pathPush
  split_ifs <;> simp
  omega

private lemma pathPush_len' (base s : List Std.U8) (h : s.head? ≠ some 47#u8) :
    base.length ≤ (pathPush base s).length := by
  unfold pathPush
  simp only [h, ↓reduceIte]
  split_ifs <;> simp

private lemma hszM : Std.Isize.max ≤ Std.Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]

private lemma enc_len (bs : List Std.U8) : bs.length ≤ (encodeAlias bs).length := by
  induction bs with
  | nil => simp [encodeAlias]
  | cons b bs ih =>
    have h : encodeAlias (b :: bs) = encodeByte b ++ encodeAlias bs := by
      simp [encodeAlias]
    rw [h, List.length_append]
    have : 1 ≤ (encodeByte b).length := by
      unfold encodeByte; split_ifs <;> simp
    simp only [List.length_cons]
    omega

private lemma dot_head (t : String) (u : List Std.U8) :
    (Keystore2Verify.ExternalsMore.utf8Bytes ("." ++ t) ++ u).head? ≠ some 47#u8 := by
  have hdot : Keystore2Verify.ExternalsMore.utf8Bytes "." = [46#u8] := by decide +kernel
  rw [utf8Bytes_append', hdot]
  simp

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::make_chr_filename`**

conditional: if `owning_user` returns `user` for `uid`, `make_chr_filename` returns the path
`<root>/user_<user>/.<uid>_chr_<encoded prefix_alias>` (`chrFileBytes`). The prefix and the alias
hold the texts `tp` and `ta`. Hypotheses: the outcome of `owning_user`; the assumptions about the
external functions that build and view paths (`PathSpecs`); the contract for `encode_alias`; and
that twice the bytes of the result are at most `isize::MAX` bytes (idealisation I5, as in
`make_user_path_name_spec`).
Intent: the doc comment legacy_blob.rs:948-949
("user_<android user id>/.<uid>_chr_<prefix>_<alias>") and the test `test_move_keystore_entry`
(legacy_blob/tests.rs:639-690). -/
@[step]
theorem make_chr_filename_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (henc : EncodeAliasContract) (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (al pre : Str) (ta tp : String) (hal : utf8Bytes ta = al.val)
    (hpre : utf8Bytes tp = pre.val)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (chrFileBytes (view self.path) user uid pre.val al.val).length ≤
      Std.Isize.max) :
    make_chr_filename self uid al pre ⦃ (result : std.path.PathBuf) =>
      view result = chrFileBytes (view self.path) user uid pre.val al.val ⦄ := by
  have hsz := hszM
  have hs : (utf8Bytes ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val ++ "_chr_") ++
      encodeAlias (pre.val ++ utf8Bytes "_" ++ al.val)).head? ≠ some 47#u8 := by
    rw [String.append_assoc]
    exact dot_head _ _
  have hlenD : (Keystore2Verify.ExternalsMore.utf8Bytes
      (Keystore2Verify.ExternalsMore.decimal uid.val)).length ≤
      (chrFileBytes (view self.path) user uid pre.val al.val).length := by
    have := pathPush_len (userDirBytes (view self.path) user)
      (utf8Bytes ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val ++ "_chr_") ++
        encodeAlias (pre.val ++ utf8Bytes "_" ++ al.val))
    have h4 : (utf8Bytes ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val ++ "_chr_")).length =
        (utf8Bytes ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val)).length +
          (utf8Bytes "_chr_").length :=
      (congrArg List.length (utf8Bytes_append' _ _)).trans List.length_append
    have h5 : (utf8Bytes ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val)).length =
        (utf8Bytes ".").length +
          (Keystore2Verify.ExternalsMore.utf8Bytes
            (Keystore2Verify.ExternalsMore.decimal uid.val)).length :=
      (congrArg List.length (utf8Bytes_append' _ _)).trans List.length_append
    simp only [List.length_append] at this
    unfold chrFileBytes
    omega
  have hlenU : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max := by
    have := pathPush_len' (userDirBytes (view self.path) user) _ hs
    unfold chrFileBytes at hlen
    omega
  have hlenE : (encodeAlias (pre.val ++ utf8Bytes "_" ++ al.val)).length ≤
      (chrFileBytes (view self.path) user uid pre.val al.val).length := by
    have := pathPush_len (userDirBytes (view self.path) user)
      (utf8Bytes ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val ++ "_chr_") ++
        encodeAlias (pre.val ++ utf8Bytes "_" ++ al.val))
    unfold chrFileBytes
    simp only [List.length_append] at this ⊢
    omega
  obtain ⟨-, hpushS, -, -, -, hto, hpstr, hsderef, hts⟩ := id hps
  have hpre' : Keystore2Verify.ExternalsMore.utf8Bytes tp = pre.val := hpre
  have hal' : Keystore2Verify.ExternalsMore.utf8Bytes ta = al.val := hal
  have hv3 : Keystore2Verify.ExternalsMore.utf8Bytes (tp ++ "_" ++ ta) =
      pre.val ++ utf8Bytes "_" ++ al.val := by
    rw [utf8Bytes_append', utf8Bytes_append', hpre', hal']
  have hl3 := enc_len (pre.val ++ utf8Bytes "_" ++ al.val)
  have hpush_spec : ∀ q s,
      std.path.PathBuf.push alloc.string.String.Insts.CoreConvertAsRefPath q s
        ⦃ (r : std.path.PathBuf) => view r = pathPush (view q) (utf8Bytes s) ⦄ :=
    fun q s => Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hpushS q s)
  have henc_spec : ∀ s : Str, 2 * (encodeAlias s.val).length ≤ Std.Isize.max →
      encode_alias s ⦃ (r : String) => utf8Bytes r = encodeAlias s.val ⦄ :=
    fun s h => Keystore2Verify.SpecStyle.spec_iff_ok.mpr (henc s h)
  unfold make_chr_filename
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hu as ⟨user', huser'⟩
  subst user'
  step with StepAdapters.str_to_owned_spec hto pre tp hpre as ⟨prefixed, hprefixed⟩
  subst prefixed
  step as ⟨prefixed1, hprefixed1⟩
  subst prefixed1
  step with StepAdapters.string_push_str_spec hpstr (tp ++ "_") ta al hal
    as ⟨prefixed2, hprefixed2⟩
  subst prefixed2
  step with StepAdapters.string_deref_spec hsderef (tp ++ "_" ++ ta) (by rw [hv3]; omega)
    as ⟨s, hsv⟩
  have hsv' : s.val = pre.val ++ utf8Bytes "_" ++ al.val := hsv.trans hv3
  step with henc_spec s (by rw [hsv']; omega) as ⟨enc, hencv⟩
  have hencv' : Keystore2Verify.ExternalsMore.utf8Bytes enc =
      encodeAlias (pre.val ++ utf8Bytes "_" ++ al.val) := hencv.trans (by rw [hsv'])
  step with make_user_path_name_spec pview view hps self user hlenU as ⟨path, hvpath⟩
  step as ⟨nm, hnm⟩
  subst nm
  step as ⟨s1, hs1⟩
  subst s1
  step with StepAdapters.string_deref_spec hsderef
    (Keystore2Verify.ExternalsMore.decimal uid.val) (by omega) as ⟨s2, hs2v⟩
  step with StepAdapters.string_push_str_spec hpstr "."
    (Keystore2Verify.ExternalsMore.decimal uid.val) s2 hs2v.symm as ⟨nm1, hnm1⟩
  subst nm1
  step as ⟨nm2, hnm2⟩
  subst nm2
  step with StepAdapters.string_deref_spec hsderef enc (by rw [hencv']; omega) as ⟨s3, hs3v⟩
  step with StepAdapters.string_push_str_spec hpstr
    ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val ++ "_chr_") enc s3 hs3v.symm
    as ⟨nm3, hnm3⟩
  subst nm3
  step with hpush_spec path _ as ⟨r, hvr⟩
  rw [hvr, hvpath]
  unfold chrFileBytes
  exact congrArg _ (by
    change Keystore2Verify.ExternalsMore.utf8Bytes _ = _
    rw [utf8Bytes_append', hencv'])

end keystore2.legacy_blob.LegacyBlobLoader
