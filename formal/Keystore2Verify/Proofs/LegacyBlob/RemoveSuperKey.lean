/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters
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
open Keystore2Verify Keystore2Verify.LegacyBlob

/-! `remove_super_key` removes the file `<root>/user_<user>/.masterkey` (`superKeyFileBytes`)
and may remove the directory `<root>/user_<user>` (`userDirBytes`). The paths are pinned: a
hypothesis about a file system call holds for every path with those bytes. They are built by the
external functions of `PathSpecs`, and twice the bytes of the longer path are at most `isize::MAX`
bytes (idealisation I5). Whether the file and the directory are removed is file system state that
the model does not represent. -/

private lemma pathPush_len' (base s : List Std.U8) (h : s.head? ≠ some 47#u8) :
    base.length ≤ (pathPush base s).length := by
  unfold pathPush
  simp only [h, ↓reduceIte]
  split_ifs <;> simp

private lemma retry_callReturns_spec {F T : Type}
    (inst : RetryFn F T) (hds : ExternalsMore.DropSafe F) (f : F)
    (h : CallReturns (inst.call f ())) :
    with_retry_interrupted inst f ⦃ _ => True ⦄ := by
  rcases h with ⟨v, hv⟩ | ⟨e, k, hv, hk, hne⟩
  · exact Aeneas.Std.WP.spec_mono
      (with_retry_interrupted_spec inst hds f (.Ok v) hv (fun _ h => by cases h))
      (fun _ _ => trivial)
  · exact Aeneas.Std.WP.spec_mono
      (with_retry_interrupted_spec inst hds f (.Err e) hv
        (fun e' he' => by cases he'; exact ⟨k, hk, hne⟩))
      (fun _ _ => trivial)

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::remove_super_key`**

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
  have hne : (utf8Bytes ".masterkey").head? ≠ some 47#u8 := by decide +kernel
  have hlenU : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max := by
    have := pathPush_len' (userDirBytes (view self.path) user) _ hne
    unfold superKeyFileBytes at hlen
    omega
  unfold remove_super_key
  step with make_super_key_filename_spec pview view hps self user hlen as ⟨p, hvp⟩
  obtain ⟨pp, hpp, hvpp⟩ := hps.2.2.2.2.1 p
  have hcr1 : CallReturns
      (remove_super_key.closure.Insts.CoreOpsFunctionFnTupleResultTupleError.call p ()) := by
    unfold remove_super_key.closure.Insts.CoreOpsFunctionFnTupleResultTupleError.call
    simp only [hpp, bind_ok]
    exact hr1 pp (by rw [hvpp, hvp])
  step with retry_callReturns_spec
    remove_super_key.closure.Insts.CoreOpsFunctionFnTupleResultTupleError
    ExternalsMore.DropSafe.pathBuf p hcr1
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr his as ⟨r', hr'⟩
  subst r'
  cases r with
  | Err _ => step*
  | Ok b =>
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step*
    · simp only [↓reduceIte, bind_ok]
      step with make_user_path_name_spec pview view hps self user hlenU as ⟨path1, hvpath1⟩
      obtain ⟨pp2, hpp2, hvpp2⟩ := hps.2.2.2.2.1 path1
      have hcr2 : CallReturns
          (remove_super_key.closure_1.Insts.CoreOpsFunctionFnTupleResultTupleError.call
            path1 ()) := by
        unfold remove_super_key.closure_1.Insts.CoreOpsFunctionFnTupleResultTupleError.call
        simp only [hpp2, bind_ok]
        exact hr2 rfl pp2 (by rw [hvpp2, hvpath1])
      step with retry_callReturns_spec
        remove_super_key.closure_1.Insts.CoreOpsFunctionFnTupleResultTupleError
        ExternalsMore.DropSafe.pathBuf path1 hcr2

end keystore2.legacy_blob.LegacyBlobLoader
