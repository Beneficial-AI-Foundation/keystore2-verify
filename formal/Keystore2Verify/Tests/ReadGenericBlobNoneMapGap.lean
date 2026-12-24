/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Regression test for `ReadGenericBlobAssumption` return converse

Verifies that adding the top-level converse (`rgb p = ok y → ∃ fr, file (pview p) = some fr`)
rejects models where `read_generic_blob` returns `ok` on a path with `file (pview p) = none`.
-/

namespace Keystore2Verify.Tests.ReadGenericBlobNoneMapGap
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.LegacyBlob

/-- Previous forward-only shape of `ReadGenericBlobAssumption` (without the return converse). -/
private def OldAssumption {Err : Type} (h64 : System.Platform.numBits = 64)
    (pview : std.path.Path → List Std.U8) (file : List Std.U8 → Option FileRead)
    (zconv : ZVecConv) (root : Err → ErrRoot) (walks : Err → Prop)
    (rgb : std.path.Path → Result (core.result.Result (Option legacy_blob.Blob) Err)) : Prop :=
  ∀ p, (file (pview p) = some .absent → rgb p = ok (.Ok none)) ∧
    (file (pview p) = some .failed →
      ∃ e, rgb p = ok (.Err e) ∧ root e = ErrRoot.other ∧ walks e) ∧
    (∀ bs, file (pview p) = some (.bytes bs) → BlobBytesRead h64 zconv root walks bs (rgb p))

/-- Under the previous forward-only contract, an unmapped path (`file _ = none`) could still
return `ok (.Ok none)`. -/
theorem old_assumption_accepts_unmapped_return (h64 : System.Platform.numBits = 64)
    (pview : std.path.Path → List Std.U8) (zconv : ZVecConv) :
    OldAssumption h64 pview (fun _ => none) zconv
      (fun _ : Unit => ErrRoot.other) (fun _ => True) (fun _ => ok (.Ok none)) :=
  fun _ => ⟨fun h => (by cases h), fun h => (by cases h), fun _ h => (by cases h)⟩

/-- The forward-only clauses are the previous shape of `ReadGenericBlobAssumption`, so they accept
an unmapped returning path as `OldAssumption` does. -/
theorem forward_assumption_is_old : @ReadGenericBlobForwardAssumption = @OldAssumption := rfl

theorem forward_assumption_accepts_unmapped_return (h64 : System.Platform.numBits = 64)
    (pview : std.path.Path → List Std.U8) (zconv : ZVecConv) :
    ReadGenericBlobForwardAssumption h64 pview (fun _ => none) zconv
      (fun _ : Unit => ErrRoot.other) (fun _ => True) (fun _ => ok (.Ok none)) :=
  old_assumption_accepts_unmapped_return h64 pview zconv

/-- Under the strengthened `ReadGenericBlobAssumption`, returning `ok (.Ok none)` on an unmapped
path (`file _ = none`) is rejected. -/
theorem new_assumption_rejects_unmapped_return (h64 : System.Platform.numBits = 64)
    (pview : std.path.Path → List Std.U8) (zconv : ZVecConv) (p : std.path.Path) :
    ¬ ReadGenericBlobAssumption h64 pview (fun _ => none) zconv
        (fun _ : Unit => ErrRoot.other) (fun _ => True) (fun _ => ok (.Ok none)) := by
  intro hnew
  obtain ⟨_, hfr⟩ := hnew.2 p (.Ok none) rfl
  cases hfr

/-- Satisfiability witness: returning `fail .panic` on unmapped paths satisfies the strengthened
`ReadGenericBlobAssumption`. -/
theorem premises_satisfiable (h64 : System.Platform.numBits = 64)
    (pview : std.path.Path → List Std.U8) (zconv : ZVecConv) :
    ReadGenericBlobAssumption h64 pview (fun _ => none) zconv
      (fun _ : Unit => ErrRoot.other) (fun _ => True) (fun _ => fail .panic) :=
  ⟨fun _ => ⟨fun h => (by cases h), fun h => (by cases h), fun _ h => (by cases h)⟩,
   fun _ _ h => (by simp at h)⟩

end Keystore2Verify.Tests.ReadGenericBlobNoneMapGap
