/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyImporter
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `LegacyImporterState::check_empty`

`check_empty` asks the legacy blob loader whether the legacy database is empty. It returns
`STATE_EMPTY` if the loader says so, and `STATE_READY` if the loader says the database is not empty
or fails. It never returns `STATE_UNINITIALIZED`.

Source: "keystore2/src/legacy_importer.rs"
-/

namespace keystore2.legacy_importer.LegacyImporterState
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::legacy_importer::{keystore2::legacy_importer::LegacyImporterState}::check_empty`**

boundary(Arc::deref, LegacyBlobLoader::is_empty): the statement pins the loader `lbl` that the `Arc`
gives and the outcome `r` of `is_empty` on it; the directory of the legacy database that `is_empty`
reads is file system state that the model does not represent (BD-121).
conditional: `Arc::deref` on the loader returns `lbl` and `LegacyBlobLoader::is_empty lbl` returns
`r`. If the loader reports that the database is empty (`r` is `Ok true`), `check_empty` returns
`STATE_EMPTY` (2). If it reports that the database is not empty (`Ok false`), or fails (`Err`),
`check_empty` returns `STATE_READY` (1). The state `STATE_UNINITIALIZED` is never returned.
Hypotheses: the calls of `Arc::deref` on the loader and of `LegacyBlobLoader::is_empty` (a file
system read) on the loader it returns return. -/
@[step]
theorem check_empty_spec (self : legacy_importer.LegacyImporterState)
    (hderef : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global self.legacy_loader
      ⦃ fun _ => True ⦄)
    (h : ∀ lbl, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global
      self.legacy_loader = ok lbl → legacy_blob.LegacyBlobLoader.is_empty lbl ⦃ fun _ => True ⦄) :
    check_empty self ⦃ (result : Std.U8) =>
      ∃ lbl r, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global
          self.legacy_loader = ok lbl ∧
        legacy_blob.LegacyBlobLoader.is_empty lbl = ok r ∧
        (r = .Ok true → result = legacy_importer.LegacyImporter.STATE_EMPTY ∧
          legacy_importer.LegacyImporter.STATE_EMPTY = 2#u8) ∧
        (r ≠ .Ok true → result = legacy_importer.LegacyImporter.STATE_READY ∧
          legacy_importer.LegacyImporter.STATE_READY = 1#u8) ⦄ := by
  have h2 : legacy_importer.LegacyImporter.STATE_EMPTY = 2#u8 := by
    unfold legacy_importer.LegacyImporter.STATE_EMPTY; rfl
  have h1 : legacy_importer.LegacyImporter.STATE_READY = 1#u8 := by
    unfold legacy_importer.LegacyImporter.STATE_READY; rfl
  unfold check_empty
  step with Keystore2Verify.StepAdapters.spec_with_eq hderef as ⟨lbl, hl⟩
  step with Keystore2Verify.StepAdapters.spec_with_eq (h lbl hl) as ⟨r, hr⟩
  step*
  · refine ⟨lbl, r, hl, hr, ?_⟩
    cases r <;> simp_all [core.result.Result.unwrap_or]
  · refine ⟨lbl, r, hl, hr, ?_⟩
    cases r <;> simp_all [core.result.Result.unwrap_or]
end keystore2.legacy_importer.LegacyImporterState
