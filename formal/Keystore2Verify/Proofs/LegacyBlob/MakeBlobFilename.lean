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
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::make_blob_filename`

`make_blob_filename` returns the path of the blob file of a key: `<root>/user_<user>/<uid>_<encoded
prefix_alias>`.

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
    exact ⟨c, cs, h, Or.inr
      (Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) (by rw [h]; simp))⟩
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

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::make_blob_filename`**

conditional: if `owning_user` returns `user` for `uid`, `make_blob_filename` returns the path
`<root>/user_<user>/<uid>_<encoded prefix_alias>` (`blobFileBytes`): the prefix, `_` and the alias
are encoded by `encode_alias`. The prefix and the alias hold the texts `tp` and `ta` (a Rust `&str`
is UTF-8 text). Hypotheses: the outcome of `owning_user`; the assumptions about the external
functions that build and view paths (`PathSpecs`); the contract for `encode_alias`; and that twice
the bytes of the result are at most `isize::MAX` bytes (idealisation I5, as in
`make_user_path_name_spec`).
Intent: the doc comment legacy_blob.rs:938-939 ("user_<android user id>/<uid>_<prefix>_<alias>")
and the test `test_move_keystore_entry` (legacy_blob/tests.rs:639-690), which finds the moved
file under the name that `make_blob_filename` gives. -/
@[step]
theorem make_blob_filename_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (henc : EncodeAliasContract) (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid)
    (al pre : Str) (ta tp : String) (hal : utf8Bytes ta = al.val)
    (hpre : utf8Bytes tp = pre.val)
    (user : utils.AndroidUserId) (hu : utils.AppUid.owning_user uid = ok user)
    (hlen : 2 * (blobFileBytes (view self.path) user uid pre.val al.val).length ≤
      Std.Isize.max) :
    make_blob_filename self uid al pre ⦃ (result : std.path.PathBuf) =>
      view result = blobFileBytes (view self.path) user uid pre.val al.val ⦄ := by
  have hsz := hszM
  have hs : (utf8Bytes (Keystore2Verify.ExternalsMore.decimal uid.val ++ "_") ++
      encodeAlias (pre.val ++ utf8Bytes "_" ++ al.val)).head? ≠ some 47#u8 :=
    decimal_head uid.val "_" _
  have hlenU : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max := by
    have := pathPush_len' (userDirBytes (view self.path) user) _ hs
    unfold blobFileBytes at hlen
    omega
  have hlenE : (encodeAlias (pre.val ++ utf8Bytes "_" ++ al.val)).length ≤
      (blobFileBytes (view self.path) user uid pre.val al.val).length := by
    have := pathPush_len (userDirBytes (view self.path) user)
      (utf8Bytes (Keystore2Verify.ExternalsMore.decimal uid.val ++ "_") ++
        encodeAlias (pre.val ++ utf8Bytes "_" ++ al.val))
    unfold blobFileBytes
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
  unfold make_blob_filename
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
  step as ⟨nm1, hnm1⟩
  subst nm1
  step with StepAdapters.string_deref_spec hsderef enc (by rw [hencv']; omega) as ⟨s1, hs1v⟩
  step with StepAdapters.string_push_str_spec hpstr
    (Keystore2Verify.ExternalsMore.decimal uid.val ++ "_") enc s1 hs1v.symm as ⟨nm2, hnm2⟩
  subst nm2
  step with hpush_spec path _ as ⟨r, hvr⟩
  rw [hvr, hvpath]
  unfold blobFileBytes
  exact congrArg _ (by
    change Keystore2Verify.ExternalsMore.utf8Bytes _ = _
    rw [utf8Bytes_append', hencv'])

end keystore2.legacy_blob.LegacyBlobLoader
