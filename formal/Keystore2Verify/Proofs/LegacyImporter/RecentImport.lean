/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyImporter
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.Utils.AppUid

/-!
# Spec theorems for `RecentImport`

The derived `PartialEq`, `Ord`, `PartialOrd` and `Clone` of `RecentImport` (a legacy import's uid
and alias). `eq` and `cmp` look at the uid first and at the alias only if the uids are equal;
`partial_cmp` is `Some` of `cmp`, and `clone` copies both fields.

Source: "keystore2/src/legacy_importer.rs"
-/

namespace keystore2.legacy_importer.RecentImport.Insts.CoreCmpPartialEqRecentImport
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter

/-- **Spec theorem for `keystore2::legacy_importer::{impl
core::cmp::PartialEq<keystore2::legacy_importer::RecentImport> for
keystore2::legacy_importer::RecentImport}::eq`**

exact: if the two uids differ, `eq` returns `false`. In the Rust source the aliases are then
not compared.
conditional: `eq self other` returns `true` exactly when the two `uid` are equal and the two
`alias` are equal. It never fails. Hypothesis: the assumption about `String::eq`
(`StringEqSpec`), taken only when the two `uid` are equal, because only that path compares the
aliases. -/
@[step]
theorem eq_spec (self other : legacy_importer.RecentImport)
    (hs : self.uid = other.uid → StringEqSpec) :
    eq self other ⦃ (result : Bool) =>
      (result = true ↔ self.uid = other.uid ∧ self.alias = other.alias) ⦄ := by
  unfold eq
  by_cases hu : self.uid = other.uid
  · have := fun a b => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hs hu a b)
    step*
  · step*

end keystore2.legacy_importer.RecentImport.Insts.CoreCmpPartialEqRecentImport

namespace keystore2.legacy_importer.RecentImport.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter

/-- **Spec theorem for `keystore2::legacy_importer::{impl core::cmp::Ord for
keystore2::legacy_importer::RecentImport}::cmp`**

exact: if the uid of `self` is less than the uid of `other`, `cmp self other` is `Less`; if it is
greater, `cmp self other` is `Greater`.
conditional: `cmp self other` is the lexicographic order of `(uid, alias)`: the order of the two
`uid`, and the order of the two `alias` if the `uid` are equal. It never fails. Hypothesis: the
assumption about `String::cmp` (`StringCmpSpec`), taken only when the two `uid` are equal, because
only that path compares the aliases. -/
@[step]
theorem cmp_spec (self other : legacy_importer.RecentImport)
    (hs : self.uid.val = other.uid.val → StringCmpSpec) :
    cmp self other ⦃ (result : Ordering) =>
      result = recentImportOrd self other ⦄ := by
  unfold cmp recentImportOrd
  step as ⟨o, ho⟩
  split
  · step*
    rw [← ho]
    rfl
  · have hu : self.uid.val = other.uid.val := compare_eq_iff_eq.1 ho.symm
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hs hu self.alias other.alias)
    rw [← ho, result_post]
    rfl
  · step*
    rw [← ho]
    rfl

end keystore2.legacy_importer.RecentImport.Insts.CoreCmpOrd

namespace keystore2.legacy_importer.RecentImport.Insts.CoreCmpPartialOrdRecentImport
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::legacy_importer::{impl
core::cmp::PartialOrd<keystore2::legacy_importer::RecentImport> for
keystore2::legacy_importer::RecentImport}::partial_cmp`**

conditional: if `cmp self other` returns `o`, `partial_cmp self other` returns `Some o`. With the
spec of `cmp` (`CoreCmpOrd.cmp_spec`) this is `Some` of the lexicographic order of `(uid, alias)`
(`recentImportOrd`). Hypothesis: the call of `cmp` returns. If `cmp` fails, so does
`partial_cmp`. -/
@[step]
theorem partial_cmp_spec (self other : legacy_importer.RecentImport)
    (h : CoreCmpOrd.cmp self other ⦃ fun _ => True ⦄) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      ∃ o, CoreCmpOrd.cmp self other = ok o ∧ result = some o ⦄ := by
  unfold partial_cmp
  step with Keystore2Verify.StepAdapters.spec_with_eq h as ⟨o, ho⟩
  exact ⟨o, ho, rfl⟩

end keystore2.legacy_importer.RecentImport.Insts.CoreCmpPartialOrdRecentImport

namespace keystore2.legacy_importer.RecentImport.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter

/-- **Spec theorem for `keystore2::legacy_importer::{impl core::clone::Clone for
keystore2::legacy_importer::RecentImport}::clone`**

conditional: `clone self` returns a copy of `self`: the same `uid` and the same `alias`.
Hypothesis: the assumption about `String::clone` (`StringCloneSpec`). -/
@[step]
theorem clone_spec (self : legacy_importer.RecentImport) (hs : StringCloneSpec) :
    clone self ⦃ (result : legacy_importer.RecentImport) =>
      result = self ⦄ := by
  unfold clone
  have := fun a => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hs a)
  step*
  cases self
  simp_all

end keystore2.legacy_importer.RecentImport.Insts.CoreCloneClone
