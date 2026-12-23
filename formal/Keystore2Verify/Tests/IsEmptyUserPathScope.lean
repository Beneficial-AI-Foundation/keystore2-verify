/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.LegacyBlob.IsEmptyUser

/-!
# Regression test for `is_empty_user_spec` path-scoping

Verifies that scoping `hdir` to the exact `Path` returned by `make_user_path_name` + `as_path`
covers models where distinct `Path` values share the same byte view (`pview`).
-/

namespace Keystore2Verify.Tests.IsEmptyUserPathScope
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.LegacyBlob
open std.path.Path renaming is_dir → pathIsDir

/-- Two distinct `Path` values with equal `pview` and disagreeing `is_dir` outcomes violate the
previous byte-quantified `hdir` precondition. -/
theorem old_pre_rejected
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (p1 p2 : std.path.Path)
    (hv1 : pview p1 = userDirBytes (view self.path) user)
    (hv2 : pview p2 = userDirBytes (view self.path) user)
    (hd1 : pathIsDir p1 = ok false) (hd2 : pathIsDir p2 = ok true) :
    ∀ b : Bool,
      ¬ (∀ p, pview p = userDirBytes (view self.path) user → pathIsDir p = ok b) := by
  intro b hall
  have h1 := hall p1 hv1; rw [hd1] at h1
  have h2 := hall p2 hv2; rw [hd2] at h2
  have hb1 : false = b := Result.ok_injective h1
  have hb2 : true = b := Result.ok_injective h2
  rw [← hb1] at hb2; cases hb2

/-- Under the tightened `is_empty_user_spec`, only the `Path` returned by `make_user_path_name`
followed by `as_path` is constrained. -/
theorem new_pre_accepted
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pb0 : std.path.PathBuf) (p1 : std.path.Path)
    (hmk : legacy_blob.LegacyBlobLoader.make_user_path_name self user = ok pb0)
    (has : std.path.PathBuf.as_path pb0 = ok p1)
    (hd1 : pathIsDir p1 = ok false) :
    ∀ pb p, legacy_blob.LegacyBlobLoader.make_user_path_name self user = ok pb →
      std.path.PathBuf.as_path pb = ok p → pathIsDir p = ok false := by
  intro pb p hpb hp
  rw [hmk] at hpb; cases Result.ok_injective hpb
  rw [has] at hp; cases Result.ok_injective hp
  exact hd1

/-- Concrete witness on `List U8 × Bool` where two paths share `pview` while `as_path` yields
`(_, false)`. -/
theorem premises_satisfiable :
    let bytes := userDirBytes (utf8Bytes "/base") 0#i32
    let pview : (List Std.U8 × Bool) → List Std.U8 := Prod.fst
    let asPath : List Std.U8 → Result (List Std.U8 × Bool) := fun pb => ok (pb, false)
    let isDir : (List Std.U8 × Bool) → Result Bool := fun p => ok p.2
    pview (bytes, false) = bytes ∧ pview (bytes, true) = bytes ∧
    asPath bytes = ok (bytes, false) ∧ isDir (bytes, false) = ok false ∧
    isDir (bytes, true) = ok true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Keystore2Verify.Tests.IsEmptyUserPathScope
