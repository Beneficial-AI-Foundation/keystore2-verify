import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.LegacyBlob.IsEmptyUser
import Keystore2Verify.Proofs.LegacyBlob.MakeUserPathName
import Keystore2Verify.Proofs.LegacyBlob.WithRetryInterrupted

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::remove_user_dir_if_empty`

`remove_user_dir_if_empty` removes the directory of a user when it is empty. It returns an error
when the test for an empty directory fails.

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

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::remove_user_dir_if_empty`**

boundary(std::fs::remove_dir): the statement pins the path `<root>/user_<user>`
(`userDirBytes`) and requires only that the removal returns (`CallReturns`); whether the directory
is removed is file system state that the model does not represent.
conditional: `is_empty_user` returns `r`. If the user directory is empty (`r` is `Ok true`),
`remove_user_dir_if_empty` tries to remove it and returns `Ok ()`, whatever the removal returns.
If the directory is not empty (`Ok false`: a first iterator item, which can be an entry or an
error), it returns `Ok ()` before the directory is removed. If `is_empty_user` returns an error
`e`, it returns an error with the same root cause, before the directory is removed; the cause
chain of the observed error `e` returns the same root on every walk.
Hypotheses: the outcome of `is_empty_user`; the `context` assumption for an `anyhow::Error`; and
the message assumptions. Only on the path of an empty directory: the call `fs::remove_dir` that
the retry loop makes returns, with `Ok` or with an error whose kind is not `Interrupted`, on every
path with the bytes of the directory; the assumptions about the external functions that build and
view paths (`PathSpecs`), with twice the bytes of the directory at most `isize::MAX` bytes
(idealisation I5). Only on the error path: `walks e`.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:1233.
Intent: the doc comment of the caller `remove_keystore_entry` (legacy_blob.rs:1099-1100: "Also
removes the user_<uid> directory on the last migration"): an empty directory of the user is
removed, and a failed removal is not an error of the caller.
Intent: legacy_blob.rs:1230-1235 skips removal and returns `Ok(())` when `is_empty_user` returns
`Ok false`. A first iterator item can be an entry or an error. Failure to open the directory
follows the separate error path (legacy_blob.rs:988-997).
Intent: legacy_blob.rs:1231-1233 propagates the directory-check error before attempting removal. -/
@[step]
theorem remove_user_dir_if_empty_spec (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Bool)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (r : core.result.Result Bool anyhow.Error) (his : is_empty_user self user = ok r)
    (hwalk : ∀ e, r = .Err e → walks e)
    (hps : r = .Ok true → PathSpecs pview view)
    (hlen : r = .Ok true → 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (hr : r = .Ok true →
      ∀ q, pview q = userDirBytes (view self.path) user → CallReturns (removeDirCall q)) :
    remove_user_dir_if_empty self user ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok _ => ∃ b, r = .Ok b
      | .Err e' => ∃ e, r = .Err e ∧ root e' = root e ⦄ := by
  obtain ⟨a, ha⟩ := hmsg.2 (toStr "keystore2/src/legacy_blob.rs:1231: Trying to check for empty user dir.")
  obtain ⟨s, hs⟩ := hmsg.1 a
  unfold remove_user_dir_if_empty
  simp only [his, ha, hs, core.hint.must_use, bind_ok]
  cases r with
  | Err x =>
    obtain ⟨e, he, hroot⟩ := hctx.2 x s (hwalk x rfl)
    simp [he, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Aeneas.Std.WP.spec_ok, hroot]
  | Ok b =>
    have hc := hctx.1 (Or.inl rfl) b s
    cases b
    · simp [hc, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.WP.spec_ok]
    · obtain ⟨path, hpath, hvpath⟩ := userPath_ok pview view (hps rfl) self user (hlen rfl)
      have has := (hps rfl).2.2.2.2.1
      obtain ⟨pp, hpp, hvpp⟩ := has path
      have hcr := hr rfl pp (by rw [hvpp, hvpath])
      have hex : ∃ r,
          remove_user_dir_if_empty.closure.Insts.CoreOpsFunctionFnTupleResultTupleError.call
            path () = ok r ∧
          ∀ e, r = .Err e → ∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted := by
        rcases hcr with ⟨v, hv⟩ | ⟨e, k, hv, hk, hne⟩
        · refine ⟨.Ok v, ?_, by simp⟩
          unfold remove_user_dir_if_empty.closure.Insts.CoreOpsFunctionFnTupleResultTupleError.call
          simp only [hpp, bind_ok]
          exact hv
        · refine ⟨.Err e, ?_, fun e' he' => ?_⟩
          · unfold remove_user_dir_if_empty.closure.Insts.CoreOpsFunctionFnTupleResultTupleError.call
            simp only [hpp, bind_ok]
            exact hv
          · cases he'
            exact ⟨k, hk, hne⟩
      obtain ⟨r2, hr2'⟩ := retry_exists
        remove_user_dir_if_empty.closure.Insts.CoreOpsFunctionFnTupleResultTupleError path hex
      simp [hc, core.result.Result.Insts.CoreOpsTry.branch, hpath, hr2', Aeneas.Std.WP.spec_ok]

end keystore2.legacy_blob.LegacyBlobLoader
