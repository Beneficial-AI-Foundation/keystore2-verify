import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Utils.AppUid

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::make_legacy_keystore_entry_filename`

`make_legacy_keystore_entry_filename` returns `None` for an alias with a known prefix of Keystore
1.0, and the path `<root>/user_<user>/<uid>_<encoded alias>` of the entry otherwise.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob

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

private lemma userPath_facts (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max) :
    ∃ q t r, std.path.PathBuf.Insts.CoreCloneClone.clone self.path = ok q ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
        (Keystore2Verify.ExternalsMore.decimal user.val) = ok t ∧
      alloc.string.String.push_str "user_" t =
        ok ("user_" ++ Keystore2Verify.ExternalsMore.decimal user.val) ∧
      std.path.PathBuf.push alloc.string.String.Insts.CoreConvertAsRefPath q
        ("user_" ++ Keystore2Verify.ExternalsMore.decimal user.val) = ok r ∧
      view r = userDirBytes (view self.path) user := by
  obtain ⟨hclone, hpushS, -, -, -, hto, hpstr, hsderef, hts⟩ := hps
  obtain ⟨q, hq, hvq⟩ := hclone self.path
  have hsz := hszM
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
  exact ⟨q, t, r, hq, ht, hp, hr, by rw [hvr, hvq]; rfl⟩

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::make_legacy_keystore_entry_filename`**

conditional: if the alias starts with one of the four prefixes of Keystore 1.0
(`hasKnownPrefix`), `make_legacy_keystore_entry_filename` returns `None`; in the Rust source this
path logs a warning and returns before the path is built. Otherwise, when `owning_user` returns
`user` for `uid`, it returns the path `<root>/user_<user>/<uid>_<encoded alias>`
(`entryFileBytes`). Hypotheses: the contract for `is_keystore_alias`. Only on the path of a known
prefix: the returning-log assumption `ExternalsMore.LogCallReturnsSpec` at the `warn!` of
legacy_blob.rs:924 (target `keystore2::legacy_blob`, level `Warn`): logging at `Warn` is disabled,
or `loc` and `log` return for that record. Only on the other path: the contract for
`encode_alias`; the outcome of `owning_user`; the assumptions about the external functions that
build and view paths (`PathSpecs`); and that twice the bytes of the result are at most
`isize::MAX` bytes (idealisation I5, as in `make_user_path_name_spec`).
Intent: the doc comment legacy_blob.rs:918-920 ("Legacy blob file names must not use known
keystore prefixes") and the comment at 922.
Intent: the doc comment legacy_blob.rs:918-920 ("user_<android user id>/<uid>_<alias>"). -/
@[step]
theorem make_legacy_keystore_entry_filename_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hik : IsKeystoreAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (user : utils.AndroidUserId)
    (hlog : hasKnownPrefix al.val = true →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Warn)
    (hps : hasKnownPrefix al.val = false → PathSpecs pview view)
    (henc : hasKnownPrefix al.val = false → EncodeAliasContract)
    (hu : hasKnownPrefix al.val = false → utils.AppUid.owning_user uid = ok user)
    (hlen : hasKnownPrefix al.val = false →
      2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max) :
    make_legacy_keystore_entry_filename self uid al ⦃ (result : Option std.path.PathBuf) =>
      (hasKnownPrefix al.val = true → result = none) ∧
      (hasKnownPrefix al.val = false → ∃ p, result = some p ∧
        view p = entryFileBytes (view self.path) user uid al.val) ⦄ := by
  unfold make_legacy_keystore_entry_filename
  rw [hik al]
  cases hk : hasKnownPrefix al.val
  · have hps' := hps hk
    have henc' := henc hk
    have hu' := hu hk
    have hlen' := hlen hk
    have hsz := hszM
    have hs : (utf8Bytes (Keystore2Verify.ExternalsMore.decimal uid.val ++ "_") ++
        encodeAlias al.val).head? ≠ some 47#u8 := decimal_head uid.val "_" _
    have hlenU : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max := by
      have := pathPush_len' (userDirBytes (view self.path) user) _ hs
      unfold entryFileBytes at hlen'
      omega
    have hlenE : (encodeAlias al.val).length ≤
        (entryFileBytes (view self.path) user uid al.val).length := by
      have := pathPush_len (userDirBytes (view self.path) user)
        (utf8Bytes (Keystore2Verify.ExternalsMore.decimal uid.val ++ "_") ++
          encodeAlias al.val)
      unfold entryFileBytes
      simp only [List.length_append] at this ⊢
      omega
    obtain ⟨q, t, path1, hq, ht, hp, hr, hvr⟩ := userPath_facts pview view hps' self user hlenU
    obtain ⟨-, hpushS, -, -, -, hto, hpstr, hsderef, hts⟩ := hps'
    obtain ⟨enc, hen, hencv0⟩ := henc' al (by omega)
    have hencv : Keystore2Verify.ExternalsMore.utf8Bytes enc = encodeAlias al.val := hencv0
    have hd := hto (toStr "user_") "user_" (by decide +kernel)
    have hdecU := hts.2.1 user
    have h4 := hts.2.2.1 uid
    have h5 := hpstr (Keystore2Verify.ExternalsMore.decimal uid.val) "_" (toStr "_")
      (by decide +kernel)
    obtain ⟨s2, hs2, hs2v⟩ := hsderef enc (by
      rw [hencv]; omega)
    have h6 := hpstr (Keystore2Verify.ExternalsMore.decimal uid.val ++ "_") enc s2 hs2v.symm
    obtain ⟨r2, hr2, hvr2⟩ := hpushS path1
      (Keystore2Verify.ExternalsMore.decimal uid.val ++ "_" ++ enc)
    have hfin : Keystore2Verify.ExternalsMore.utf8Bytes
        (Keystore2Verify.ExternalsMore.decimal uid.val ++ "_" ++ enc) =
        utf8Bytes (Keystore2Verify.ExternalsMore.decimal uid.val ++ "_") ++
          encodeAlias al.val := by
      rw [utf8Bytes_append', hencv]
    simp only [Bool.false_eq_true, ↓reduceIte, hq, hu', hen, hd, hdecU, ht, hp, hr, h4, h5,
      hs2, h6, hr2, bind_ok]
    rw [Aeneas.Std.WP.spec_ok]
    refine ⟨by simp, fun _ => ⟨r2, rfl, ?_⟩⟩
    rw [hvr2, hvr]
    unfold entryFileBytes
    exact congrArg _ hfin
  · have hl := hlog hk
    unfold Keystore2Verify.ExternalsMore.LogCallReturnsSpec
      Keystore2Verify.ExternalsMore.LogCallReturnsAssumption at hl
    rcases hl with (hl | hl) | hl
    · simp [hl, Aeneas.Std.WP.spec_ok]
    · obtain ⟨h1, lf, h2, h3⟩ := hl
      simp [h1, h2, h3, Aeneas.Std.WP.spec_ok]
    · obtain ⟨h1, ⟨lf, h2, h3⟩, l, h4, h5⟩ := hl
      have hfrom : core.fmt.Arguments.from_str (toStr
          "Known keystore prefixes cannot be used with legacy keystore -> ignoring request.") =
          ok () := rfl
      have h5' := h5 () ()
      simp only [h1, ↓reduceIte, h2, h3, bind_ok, hfrom, h4]
      erw [Std.bind_ok]
      rw [h5', bind_ok, Aeneas.Std.WP.spec_ok]
      simp

end keystore2.legacy_blob.LegacyBlobLoader
