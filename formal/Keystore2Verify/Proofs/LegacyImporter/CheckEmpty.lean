import Keystore2Verify.Specs.Defs.LegacyImporter
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorem for `LegacyImporterState::check_empty`

`check_empty` asks the legacy blob loader whether the legacy database is empty. It returns
`STATE_EMPTY` if the loader says so, and `STATE_READY` if the loader says the database is not empty
or fails. It never returns `STATE_UNINITIALIZED`.

Source: "keystore2/src/legacy_importer.rs"
-/

namespace keystore2.legacy_importer.LegacyImporterState
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::legacy_importer::{keystore2::legacy_importer::LegacyImporterState}::check_empty`**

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
  obtain ⟨lbl, hl, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.1 hderef
  obtain ⟨r, hr, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.1 (h lbl hl)
  have h2 : legacy_importer.LegacyImporter.STATE_EMPTY = 2#u8 := by
    unfold legacy_importer.LegacyImporter.STATE_EMPTY; rfl
  have h1 : legacy_importer.LegacyImporter.STATE_READY = 1#u8 := by
    unfold legacy_importer.LegacyImporter.STATE_READY; rfl
  cases r with
  | Ok b =>
    cases b with
    | true =>
      refine Keystore2Verify.SpecStyle.spec_of_ok
        (v := legacy_importer.LegacyImporter.STATE_EMPTY) ?_ ⟨lbl, _, hl, hr, ?_, ?_⟩
      · unfold check_empty
        simp [hl, hr, lift, core.result.Result.unwrap_or]
      · intro _; exact ⟨rfl, h2⟩
      · intro hne; exact absurd rfl hne
    | false =>
      refine Keystore2Verify.SpecStyle.spec_of_ok
        (v := legacy_importer.LegacyImporter.STATE_READY) ?_ ⟨lbl, _, hl, hr, ?_, ?_⟩
      · unfold check_empty
        simp [hl, hr, lift, core.result.Result.unwrap_or]
      · intro h; cases h
      · intro _; exact ⟨rfl, h1⟩
  | Err e =>
    refine Keystore2Verify.SpecStyle.spec_of_ok
      (v := legacy_importer.LegacyImporter.STATE_READY) ?_ ⟨lbl, _, hl, hr, ?_, ?_⟩
    · unfold check_empty
      simp [hl, hr, lift, core.result.Result.unwrap_or]
    · intro h; cases h
    · intro _; exact ⟨rfl, h1⟩

end keystore2.legacy_importer.LegacyImporterState
