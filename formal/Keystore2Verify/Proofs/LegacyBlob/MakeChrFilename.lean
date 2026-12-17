import Keystore2Verify.Specs.Defs.LegacyBlob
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
open Keystore2Verify.LegacyBlob

private lemma utf8Bytes_append' (a b : String) :
    Keystore2Verify.ExternalsMore.utf8Bytes (a ++ b) =
      Keystore2Verify.ExternalsMore.utf8Bytes a ++ Keystore2Verify.ExternalsMore.utf8Bytes b := by
  unfold Keystore2Verify.ExternalsMore.utf8Bytes
  simp [String.toByteArray_append]

private lemma ub_dec (c : Char) (h : c = '-' ∨ c.isDigit = true) :
    (Keystore2Verify.ExternalsMore.utf8Bytes (String.singleton c)).length = 1 ∧
    (Keystore2Verify.ExternalsMore.utf8Bytes (String.singleton c)).head? ≠ some 47#u8 := by
  have key : ∀ n, n < 58 → (n = 45 ∨ 48 ≤ n) →
      (Keystore2Verify.ExternalsMore.utf8Bytes (String.singleton (Char.ofNat n))).length = 1 ∧
      (Keystore2Verify.ExternalsMore.utf8Bytes (String.singleton (Char.ofNat n))).head? ≠
        some 47#u8 := by
    decide +kernel
  have hn : c.toNat < 58 ∧ (c.toNat = 45 ∨ 48 ≤ c.toNat) := by
    rcases h with rfl | h
    · decide
    · simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := h
      simp only [ge_iff_le, UInt32.le_iff_toNat_le] at h1 h2
      have e0 : '0'.val.toNat = 48 := by decide +kernel
      have e9 : '9'.val.toNat = 57 := by decide +kernel
      simp only [Char.toNat]
      omega
  have := key c.toNat hn.1 hn.2
  rwa [Char.ofNat_toNat] at this

private lemma decimal_first (n : Int) :
    ∃ c cs, (Keystore2Verify.ExternalsMore.decimal n).toList = c :: cs ∧
      (c = '-' ∨ c.isDigit = true) := by
  unfold Keystore2Verify.ExternalsMore.decimal
  cases n with
  | ofNat m =>
    have h1 : toString (Int.ofNat m) = Nat.repr m := rfl
    rw [h1, Nat.toList_repr]
    obtain ⟨c, cs, h⟩ := List.exists_cons_of_ne_nil (Nat.toDigits_ne_nil (n := m) (b := 10))
    exact ⟨c, cs, h, Or.inr (Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) (by rw [h]; simp))⟩
  | negSucc m =>
    have h1 : toString (Int.negSucc m) = "-" ++ Nat.repr (m + 1) := rfl
    rw [h1]
    simp

private lemma decimal_head (n : Int) (t : String) (u : List Std.U8) :
    (Keystore2Verify.ExternalsMore.utf8Bytes (Keystore2Verify.ExternalsMore.decimal n ++ t) ++
      u).head? ≠ some 47#u8 := by
  obtain ⟨c, cs, h, hc⟩ := decimal_first n
  have hd : Keystore2Verify.ExternalsMore.decimal n =
      String.singleton c ++ String.ofList cs := by
    apply String.ext
    simp [h]
  obtain ⟨hl, hh⟩ := ub_dec c hc
  rw [hd, String.append_assoc, utf8Bytes_append']
  generalize Keystore2Verify.ExternalsMore.utf8Bytes (String.singleton c) = l at hl hh ⊢
  match l, hl with
  | [b], _ => simpa using hh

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

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::make_chr_filename`**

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
  obtain ⟨path, hpath, hvpath⟩ := userPath_ok pview view hps self user hlenU
  obtain ⟨-, hpushS, -, -, -, hto, hpstr, hsderef, hts⟩ := hps
  have hpre' : Keystore2Verify.ExternalsMore.utf8Bytes tp = pre.val := hpre
  have hal' : Keystore2Verify.ExternalsMore.utf8Bytes ta = al.val := hal
  have h1 := hto pre tp hpre
  have h2 := hpstr tp "_" (toStr "_") (by decide +kernel)
  have h3 := hpstr (tp ++ "_") ta al hal
  have hv3 : Keystore2Verify.ExternalsMore.utf8Bytes (tp ++ "_" ++ ta) =
      pre.val ++ utf8Bytes "_" ++ al.val := by
    rw [utf8Bytes_append', utf8Bytes_append', hpre', hal']
  have hl3 := enc_len (pre.val ++ utf8Bytes "_" ++ al.val)
  obtain ⟨s, hs3, hsv⟩ := hsderef (tp ++ "_" ++ ta) (by rw [hv3]; omega)
  have hsv' : s.val = pre.val ++ utf8Bytes "_" ++ al.val := hsv.trans hv3
  obtain ⟨enc, hen, hencv⟩ := henc s (by rw [hsv']; omega)
  have hencv' : Keystore2Verify.ExternalsMore.utf8Bytes enc =
      encodeAlias (pre.val ++ utf8Bytes "_" ++ al.val) := hencv.trans (by rw [hsv'])
  have h0 := hto (toStr ".") "." (by decide +kernel)
  have h4 := hts.2.2.1 uid
  obtain ⟨s2, hs2, hs2v⟩ := hsderef (Keystore2Verify.ExternalsMore.decimal uid.val) (by omega)
  have h5 := hpstr "." (Keystore2Verify.ExternalsMore.decimal uid.val) s2 hs2v.symm
  have h6 := hpstr ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val) "_chr_"
    (toStr "_chr_") (by decide +kernel)
  obtain ⟨s1, hs1, hs1v⟩ := hsderef enc (by rw [hencv']; omega)
  have h7 := hpstr ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val ++ "_chr_") enc s1
    hs1v.symm
  obtain ⟨r, hr, hvr⟩ := hpushS path
    ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val ++ "_chr_" ++ enc)
  have hfin : Keystore2Verify.ExternalsMore.utf8Bytes
      ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val ++ "_chr_" ++ enc) =
      utf8Bytes ("." ++ Keystore2Verify.ExternalsMore.decimal uid.val ++ "_chr_") ++
        encodeAlias (pre.val ++ utf8Bytes "_" ++ al.val) := by
    rw [utf8Bytes_append', hencv']
  unfold make_chr_filename
  simp only [hu, h1, h2, h3, hs3, hen, hpath, h0, h4, hs2, h5, h6, hs1, h7, hr, bind_ok]
  rw [Aeneas.Std.WP.spec_ok, hvr, hvpath]
  unfold chrFileBytes
  exact congrArg _ hfin

end keystore2.legacy_blob.LegacyBlobLoader
