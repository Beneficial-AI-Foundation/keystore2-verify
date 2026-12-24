/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.LegacyBlob.HasSuperKey

/-!
# Regression test for `has_super_key_spec` path-scoping

Verifies that scoping `hf` to the exact `Path` returned by `make_super_key_filename` + `deref`
covers models where distinct `Path` values share the same byte view (`pview`).
-/

namespace Keystore2Verify.Tests.HasSuperKeyPathScope
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.LegacyBlob
open std.path.Path renaming is_file → pathIsFile

/-- Two distinct `Path` values with equal `pview` and disagreeing `is_file` outcomes violate the
previous byte-quantified `hf` precondition. -/
theorem old_pre_rejected
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (p1 p2 : std.path.Path)
    (hv1 : pview p1 = superKeyFileBytes (view self.path) user)
    (hv2 : pview p2 = superKeyFileBytes (view self.path) user)
    (hf1 : pathIsFile p1 = ok true) (hf2 : pathIsFile p2 = ok false) :
    ∀ b : Bool,
      ¬ (∀ p, pview p = superKeyFileBytes (view self.path) user → pathIsFile p = ok b) := by
  intro b hall
  have h1 := hall p1 hv1; rw [hf1] at h1
  have h2 := hall p2 hv2; rw [hf2] at h2
  have hb1 : true = b := Result.ok_injective h1
  have hb2 : false = b := Result.ok_injective h2
  rw [← hb1] at hb2; cases hb2

/-- Under the tightened `has_super_key_spec`, only the `Path` returned by `make_super_key_filename`
followed by `deref` is constrained. -/
theorem new_pre_accepted
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pb0 : std.path.PathBuf) (p1 : std.path.Path)
    (hmk : legacy_blob.LegacyBlobLoader.make_super_key_filename self user = ok pb0)
    (hderef : std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref pb0 = ok p1)
    (hf1 : pathIsFile p1 = ok true) :
    ∀ pb p, legacy_blob.LegacyBlobLoader.make_super_key_filename self user = ok pb →
      std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref pb = ok p → pathIsFile p = ok true := by
  intro pb p hpb hp
  rw [hmk] at hpb; cases Result.ok_injective hpb
  rw [hderef] at hp; cases Result.ok_injective hp
  exact hf1

/-- Concrete witness on `List U8 × Bool` where two paths share `pview` while `deref` only yields
`(_, true)` and `is_file` reads the tag bit. -/
theorem premises_satisfiable :
    let bytes := superKeyFileBytes (utf8Bytes "/base") 4#i32
    let pview : (List Std.U8 × Bool) → List Std.U8 := Prod.fst
    let deref : List Std.U8 → Result (List Std.U8 × Bool) := fun pb => ok (pb, true)
    let isFile : (List Std.U8 × Bool) → Result Bool := fun p => ok p.2
    pview (bytes, true) = bytes ∧ pview (bytes, false) = bytes ∧
    deref bytes = ok (bytes, true) ∧ isFile (bytes, true) = ok true ∧
    isFile (bytes, false) = ok false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Keystore2Verify.Tests.HasSuperKeyPathScope
