/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters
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

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::
make_legacy_keystore_entry_filename`**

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
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hik al) as ⟨b, hb⟩
  subst b
  cases hk : hasKnownPrefix al.val
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hclone, hpushS, -, -, -, hto, hpstr, hsderef, hts⟩ := hps hk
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
    have hlenD : (Keystore2Verify.ExternalsMore.utf8Bytes
        (Keystore2Verify.ExternalsMore.decimal user.val)).length ≤ Std.Usize.max := by
      have h1 : (utf8Bytes ("user_" ++ Keystore2Verify.ExternalsMore.decimal user.val)).length ≤
          (userDirBytes (view self.path) user).length := by
        unfold userDirBytes; exact pathPush_len _ _
      have h2 := congrArg List.length
        (utf8Bytes_append' "user_" (Keystore2Verify.ExternalsMore.decimal user.val))
      simp only [List.length_append] at h2
      change (Keystore2Verify.ExternalsMore.utf8Bytes _).length ≤ _ at h1
      omega
    have hlenE : (encodeAlias al.val).length ≤
        (entryFileBytes (view self.path) user uid al.val).length := by
      have := pathPush_len (userDirBytes (view self.path) user)
        (utf8Bytes (Keystore2Verify.ExternalsMore.decimal uid.val ++ "_") ++ encodeAlias al.val)
      unfold entryFileBytes
      simp only [List.length_append] at this ⊢
      omega
    have hclone_spec : std.path.PathBuf.Insts.CoreCloneClone.clone self.path
        ⦃ (q : std.path.PathBuf) => view q = view self.path ⦄ :=
      Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hclone self.path)
    have hpush_spec : ∀ q s,
        std.path.PathBuf.push alloc.string.String.Insts.CoreConvertAsRefPath q s
          ⦃ (r : std.path.PathBuf) => view r = pathPush (view q) (utf8Bytes s) ⦄ :=
      fun q s => Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hpushS q s)
    have henc_spec : encode_alias al ⦃ (r : String) => utf8Bytes r = encodeAlias al.val ⦄ :=
      Keystore2Verify.SpecStyle.spec_iff_ok.mpr (henc' al (by omega))
    step with hclone_spec as ⟨q, hvq⟩
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hu' as ⟨user', huser'⟩
    subst user'
    step with henc_spec as ⟨enc, hencv⟩
    have hencv' : Keystore2Verify.ExternalsMore.utf8Bytes enc = encodeAlias al.val := hencv
    step as ⟨dir, hdir⟩
    subst dir
    step as ⟨s, hs⟩
    subst s
    step with StepAdapters.string_deref_spec hsderef _ hlenD as ⟨s1, hs1v⟩
    step with StepAdapters.string_push_str_spec hpstr "user_"
      (Keystore2Verify.ExternalsMore.decimal user.val) s1 hs1v.symm as ⟨dir1, hdir1⟩
    subst dir1
    step with hpush_spec q _ as ⟨path1, hvp1⟩
    step as ⟨nm, hnm⟩
    subst nm
    step as ⟨nm1, hnm1⟩
    subst nm1
    step with StepAdapters.string_deref_spec hsderef enc (by rw [hencv']; omega) as ⟨s2, hs2v⟩
    step with StepAdapters.string_push_str_spec hpstr
      (Keystore2Verify.ExternalsMore.decimal uid.val ++ "_") enc s2 hs2v.symm as ⟨nm2, hnm2⟩
    subst nm2
    step with hpush_spec path1 _ as ⟨path2, hvp2⟩
    refine ⟨fun h => absurd h (by decide), ⟨path2, rfl, ?_⟩⟩
    rw [hvp2, hvp1, hvq]
    unfold entryFileBytes userDirBytes
    exact congrArg _ (by
      change Keystore2Verify.ExternalsMore.utf8Bytes _ = _
      rw [utf8Bytes_append', hencv'])
  · simp only [↓reduceIte]
    have hl := hlog hk
    unfold Keystore2Verify.ExternalsMore.LogCallReturnsSpec
      Keystore2Verify.ExternalsMore.LogCallReturnsAssumption at hl
    rcases hl with (h1 | ⟨h1, lf, h2, h3⟩) | ⟨h1, ⟨lf, h2, h3⟩, l, h4, h5⟩
    · step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h1 as ⟨b1, hb1⟩
      subst b1
      simp only [Bool.false_eq_true, ↓reduceIte]
      step*
    · step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h1 as ⟨b1, hb1⟩
      subst b1
      simp only [↓reduceIte]
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h2 as ⟨lf', hlf'⟩
      subst lf'
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h3 as ⟨b2, hb2⟩
      subst b2
      simp only [Bool.false_eq_true, ↓reduceIte]
      step*
    · step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h1 as ⟨b1, hb1⟩
      subst b1
      simp only [↓reduceIte]
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h2 as ⟨lf', hlf'⟩
      subst lf'
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h3 as ⟨b2, hb2⟩
      subst b2
      simp only [↓reduceIte]
      have hloc : log.__private_api.loc ⦃ (r : core.panic.location.Location) => r = l ⦄ :=
        Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h4
      have hlog' : ∀ a u,
          log.__private_api.log Tuple.Insts.Log__private_apiSealedKVs
            log.__private_api.GlobalLogger.Insts.LogLog () a log.Level.Warn
            (toStr "keystore2::legacy_blob", toStr "keystore2::legacy_blob", l) u
            ⦃ _ => True ⦄ :=
        fun a u => Keystore2Verify.SpecStyle.spec_of_ok (h5 a u) trivial
      step; step; subst l_post; step*

end keystore2.legacy_blob.LegacyBlobLoader
