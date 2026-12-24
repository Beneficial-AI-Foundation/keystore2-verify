/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.LegacyBlob.RemoveLegacyKeystoreEntry

/-!
# Regression test for `remove_legacy_keystore_entry_spec` path-scoping

Verifies that scoping `hrm` to the exact `Path` returned by `make_legacy_keystore_entry_filename`
+ `as_path` covers models where distinct `Path` values share the same byte view (`pview`).
-/

namespace Keystore2Verify.Tests.RemoveLegacyEntryPathScope
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.LegacyBlob

/-- Two distinct `Path` values with equal `pview` and disagreeing `remove_file` outcomes violate
the previous byte-quantified `hrm` precondition. -/
theorem old_pre_rejected
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (user : utils.AndroidUserId) (q1 q2 : std.path.Path) (e : IoError)
    (hv1 : pview q1 = entryFileBytes (view self.path) user uid al.val)
    (hv2 : pview q2 = entryFileBytes (view self.path) user uid al.val)
    (hr1 : removeFileCall q1 = ok (.Ok ())) (hr2 : removeFileCall q2 = ok (.Err e)) :
    ∀ rm : core.result.Result Unit IoError,
      ¬ (∀ q, pview q = entryFileBytes (view self.path) user uid al.val →
          removeFileCall q = ok rm) := by
  intro rm hall
  have h1 := hall q1 hv1; rw [hr1] at h1
  have h2 := hall q2 hv2; rw [hr2] at h2
  have heq : (core.result.Result.Ok () : core.result.Result Unit IoError) = .Err e :=
    (Result.ok_injective h1).trans (Result.ok_injective h2).symm
  cases heq

/-- Under the tightened `remove_legacy_keystore_entry_spec`, only the `Path` returned by
`make_legacy_keystore_entry_filename` followed by `as_path` is constrained. -/
theorem new_pre_accepted
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (pb0 : std.path.PathBuf) (q1 : std.path.Path)
    (hmk : legacy_blob.LegacyBlobLoader.make_legacy_keystore_entry_filename self uid al =
      ok (some pb0))
    (has : std.path.PathBuf.as_path pb0 = ok q1)
    (hr1 : removeFileCall q1 = ok (.Ok ())) :
    ∀ pb q,
      legacy_blob.LegacyBlobLoader.make_legacy_keystore_entry_filename self uid al = ok (some pb) →
      std.path.PathBuf.as_path pb = ok q → removeFileCall q = ok (.Ok ()) := by
  intro pb q hpb hq
  rw [hmk] at hpb
  have hpb_eq : pb = pb0 := Option.some.inj (Result.ok_injective hpb).symm
  subst hpb_eq
  rw [has] at hq
  cases Result.ok_injective hq
  exact hr1

/-- Concrete witness on `List U8 × Bool` where two paths share `pview` while `as_path` yields
`(_, true)`. -/
theorem premises_satisfiable :
    let bytes := entryFileBytes (utf8Bytes "/db") 0#i32 42#i64 (utf8Bytes "a")
    let pview : (List Std.U8 × Bool) → List Std.U8 := Prod.fst
    let asPath : List Std.U8 → Result (List Std.U8 × Bool) := fun pb => ok (pb, true)
    let rmFile : (List Std.U8 × Bool) → Result (core.result.Result Unit IoErrorKind) :=
      fun p => if p.2 then ok (.Ok ()) else ok (.Err .NotFound)
    pview (bytes, true) = bytes ∧ pview (bytes, false) = bytes ∧
    asPath bytes = ok (bytes, true) ∧ rmFile (bytes, true) = ok (.Ok ()) ∧
    rmFile (bytes, false) = ok (.Err .NotFound) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Keystore2Verify.Tests.RemoveLegacyEntryPathScope
