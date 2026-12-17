import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.LegacyBlob.IsEmptyUser
import Keystore2Verify.Proofs.LegacyBlob.MakeSuperKeyFilename
import Keystore2Verify.Proofs.LegacyBlob.MakeUserPathName
import Keystore2Verify.Proofs.LegacyBlob.WithRetryInterrupted

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::remove_super_key`

`remove_super_key` removes the super key file of a user and, when the user has no other entry,
the directory of the user. It ignores the errors of both removals and returns `()`.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

/-! `remove_super_key` removes the file `<root>/user_<user>/.masterkey` (`superKeyFileBytes`)
and may remove the directory `<root>/user_<user>` (`userDirBytes`). The paths are pinned: a
hypothesis about a file system call holds for every path with those bytes. They are built by the
external functions of `PathSpecs`, and twice the bytes of the longer path are at most `isize::MAX`
bytes (idealisation I5). Whether the file and the directory are removed is file system state that
the model does not represent. -/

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

private lemma pathPush_len' (base s : List Std.U8) (h : s.head? ≠ some 47#u8) :
    base.length ≤ (pathPush base s).length := by
  unfold pathPush
  simp only [h, ↓reduceIte]
  split_ifs <;> simp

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

private lemma retry_exists {F T : Type}
    (inst : core.ops.function.Fn F Unit (core.result.Result T core.io.error.Error)) (f : F)
    (h : ∃ r, inst.call f () = ok r ∧
      ∀ e, r = .Err e → ∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted) :
    ∃ r, with_retry_interrupted inst f = ok r := by
  obtain ⟨r, hr, hk⟩ := h
  refine ⟨r, ?_⟩
  unfold with_retry_interrupted with_retry_interrupted_loop
  rw [loop]
  simp only [with_retry_interrupted_loop.body, hr, bind_ok]
  cases r with
  | Ok v => simp
  | Err e =>
    obtain ⟨k, hek, hne⟩ := hk e rfl
    have hek' : core.io.error.Error.kind e = ok k := hek
    simp only [hek', bind_ok]
    cases k <;> first
      | exact absurd rfl hne
      | simp

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::remove_super_key`**

boundary(std::fs::remove_file): the statement pins the paths of the super key file and of the
directory of the user, and requires only that the removals return (`CallReturns`).
conditional: after the attempt to remove the super key file returns, `is_empty_user` returns `r`.
If the user directory is empty (`r` is `Ok true`), the Rust source also attempts to remove the
directory. If it is not empty (`Ok false`), or `is_empty_user` returns an error (treated as "not
empty"), the Rust source does not remove the directory. In each case `remove_super_key` returns
`()`, whatever the removals return. Hypotheses: the call `fs::remove_file` on the super key file
returns; the outcome of `is_empty_user`; only when `r` is `Ok true`, the call `fs::remove_dir` on
the directory of the user returns.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call sites:
legacy_blob.rs:1349, 1352.
Intent: the doc comment legacy_blob.rs:1344-1346 ("If this was the last entry in the user's
database, this function removes the user_<uid> directory as well").
Intent: the doc comment legacy_blob.rs:1344-1346 (the directory is removed only after the last
entry).
Intent: the signature of `remove_super_key` (legacy_blob.rs:1347: it returns `()`, so a failure to
check the directory is not reported) and its doc comment 1344-1346. -/
@[step]
theorem remove_super_key_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hr1 : ∀ q, pview q = superKeyFileBytes (view self.path) user →
      CallReturns (removeFileCall q))
    (r : core.result.Result Bool anyhow.Error) (his : is_empty_user self user = ok r)
    (hr2 : r = .Ok true →
      ∀ q, pview q = userDirBytes (view self.path) user → CallReturns (removeDirCall q)) :
    remove_super_key self user ⦃ (result : Unit) =>
      result = () ⦄ := by
  obtain ⟨p, hp, hvp⟩ := superKey_ok pview view hps self user hlen
  have hne : (utf8Bytes ".masterkey").head? ≠ some 47#u8 := by decide +kernel
  have hlenU : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max := by
    have := pathPush_len' (userDirBytes (view self.path) user) _ hne
    unfold superKeyFileBytes at hlen
    omega
  have has := hps.2.2.2.2.1
  obtain ⟨pp, hpp, hvpp⟩ := has p
  have hcr := hr1 pp (by rw [hvpp, hvp])
  have hex1 : ∃ r, remove_super_key.closure.Insts.CoreOpsFunctionFnTupleResultTupleError.call p
      () = ok r ∧ ∀ e, r = .Err e → ∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted := by
    rcases hcr with ⟨v, hv⟩ | ⟨e, k, hv, hk, hne⟩
    · refine ⟨.Ok v, ?_, by simp⟩
      unfold remove_super_key.closure.Insts.CoreOpsFunctionFnTupleResultTupleError.call
      simp only [hpp, bind_ok]
      exact hv
    · refine ⟨.Err e, ?_, fun e' he' => ?_⟩
      · unfold remove_super_key.closure.Insts.CoreOpsFunctionFnTupleResultTupleError.call
        simp only [hpp, bind_ok]
        exact hv
      · cases he'
        exact ⟨k, hk, hne⟩
  obtain ⟨r1, hr1'⟩ := retry_exists remove_super_key.closure.Insts.CoreOpsFunctionFnTupleResultTupleError p hex1
  unfold remove_super_key
  simp only [hp, hr1', his, bind_ok]
  cases r with
  | Err _ => simp [Aeneas.Std.WP.spec_ok]
  | Ok b =>
    cases b
    · simp [Aeneas.Std.WP.spec_ok]
    · obtain ⟨path1, hpath1, hvpath1⟩ := userPath_ok pview view hps self user hlenU
      obtain ⟨pp2, hpp2, hvpp2⟩ := has path1
      have hcr2 := hr2 rfl pp2 (by rw [hvpp2, hvpath1])
      have hex2 : ∃ r, remove_super_key.closure_1.Insts.CoreOpsFunctionFnTupleResultTupleError.call
          path1 () = ok r ∧
          ∀ e, r = .Err e → ∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted := by
        rcases hcr2 with ⟨v, hv⟩ | ⟨e, k, hv, hk, hne⟩
        · refine ⟨.Ok v, ?_, by simp⟩
          unfold remove_super_key.closure_1.Insts.CoreOpsFunctionFnTupleResultTupleError.call
          simp only [hpp2, bind_ok]
          exact hv
        · refine ⟨.Err e, ?_, fun e' he' => ?_⟩
          · unfold remove_super_key.closure_1.Insts.CoreOpsFunctionFnTupleResultTupleError.call
            simp only [hpp2, bind_ok]
            exact hv
          · cases he'
            exact ⟨k, hk, hne⟩
      obtain ⟨r2, hr2'⟩ := retry_exists remove_super_key.closure_1.Insts.CoreOpsFunctionFnTupleResultTupleError path1
        hex2
      simp [hpath1, hr2', Aeneas.Std.WP.spec_ok]

end keystore2.legacy_blob.LegacyBlobLoader
