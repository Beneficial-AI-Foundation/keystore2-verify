/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Regression test for `ReadGenericBlobDecryptWithAssumption` return converse

Verifies that adding the top-level converse (`rgbd p f = ok y → ∃ fr, file (pview p) = some fr`)
rejects models where `read_generic_blob_decrypt_with` returns `ok` on an unmapped path.
-/

namespace Keystore2Verify.Tests.ReadGenericBlobDecryptWithNoneMapGap
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.LegacyBlob

/-- Under the strengthened `ReadGenericBlobDecryptWithAssumption`, returning `ok (.Ok none)` on an
unmapped path (`file _ = none`) is rejected. -/
theorem new_assumption_rejects_unmapped_return (h64 : System.Platform.numBits = 64)
    (pview : std.path.Path → List Std.U8) (zconv : ZVecConv) (p : std.path.Path)
    (inst : core.ops.function.FnOnce Unit DecryptArgs
      (core.result.Result keystore2_crypto.zvec.ZVec Unit)) :
    ¬ ReadGenericBlobDecryptWithAssumption h64 inst pview (fun _ => none)
        (fun _ : Unit => ErrRoot.other) (fun _ => .unknown) (fun _ => True) (fun _ => True)
        zconv (fun _ _ => false) (fun _ _ => ok (.Ok none)) := by
  intro hnew
  obtain ⟨_, hfr⟩ := hnew.2 p () (.Ok none) rfl
  cases hfr

/-- Satisfiability witness: returning `fail .panic` on unmapped paths satisfies both the forward
clauses and the return converse of `ReadGenericBlobDecryptWithAssumption`. -/
theorem premises_satisfiable (h64 : System.Platform.numBits = 64)
    (pview : std.path.Path → List Std.U8) (zconv : ZVecConv)
    (inst : core.ops.function.FnOnce Unit DecryptArgs
      (core.result.Result keystore2_crypto.zvec.ZVec Unit)) :
    ReadGenericBlobDecryptWithAssumption h64 inst pview (fun _ => none)
      (fun _ : Unit => ErrRoot.other) (fun _ => .unknown) (fun _ => True) (fun _ => True)
      zconv (fun _ _ => false) (fun _ _ => fail .panic) :=
  ⟨fun _ _ =>
    ⟨fun _ h => (by cases h),
     fun _ => ⟨fun h => (by cases h), fun h => (by cases h), fun _ h => (by cases h)⟩,
     fun _ _ _ _ h => (by cases h),
     fun _ _ _ _ h => (by cases h),
     fun _ _ _ _ _ _ h => (by cases h)⟩,
   fun _ _ _ h => (by simp at h)⟩

end Keystore2Verify.Tests.ReadGenericBlobDecryptWithNoneMapGap
