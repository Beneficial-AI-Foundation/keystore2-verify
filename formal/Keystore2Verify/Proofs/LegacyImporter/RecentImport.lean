import Keystore2Verify.Specs.Defs.LegacyImporter
import Keystore2Verify.Proofs.Lemmas.SpecStyle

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

/-- **Spec theorem for `keystore2::legacy_importer::{impl core::cmp::PartialEq<keystore2::legacy_importer::RecentImport> for keystore2::legacy_importer::RecentImport}::eq`**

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
  · have he := hs hu self.alias other.alias
    simp [utils.AppUid.Insts.CoreCmpPartialEqAppUid.eq, hu, he]
  · simp [utils.AppUid.Insts.CoreCmpPartialEqAppUid.eq, hu]

end keystore2.legacy_importer.RecentImport.Insts.CoreCmpPartialEqRecentImport

namespace keystore2.legacy_importer.RecentImport.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter

/-- **Spec theorem for `keystore2::legacy_importer::{impl core::cmp::Ord for keystore2::legacy_importer::RecentImport}::cmp`**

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
  simp [utils.AppUid.Insts.CoreCmpOrd.cmp]
  generalize hc : compare self.uid.val other.uid.val = c
  cases c with
  | lt => exact Keystore2Verify.SpecStyle.spec_of_ok rfl rfl
  | gt => exact Keystore2Verify.SpecStyle.spec_of_ok rfl rfl
  | eq =>
    have hu : self.uid.val = other.uid.val := compare_eq_iff_eq.1 hc
    exact Keystore2Verify.SpecStyle.spec_of_ok (v := compare self.alias other.alias)
      (hs hu self.alias other.alias) rfl

end keystore2.legacy_importer.RecentImport.Insts.CoreCmpOrd

namespace keystore2.legacy_importer.RecentImport.Insts.CoreCmpPartialOrdRecentImport
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::legacy_importer::{impl core::cmp::PartialOrd<keystore2::legacy_importer::RecentImport> for keystore2::legacy_importer::RecentImport}::partial_cmp`**

conditional: if `cmp self other` returns `o`, `partial_cmp self other` returns `Some o`. With the
spec of `cmp` (`CoreCmpOrd.cmp_spec`) this is `Some` of the lexicographic order of `(uid, alias)`
(`recentImportOrd`). Hypothesis: the call of `cmp` returns. If `cmp` fails, so does
`partial_cmp`. -/
@[step]
theorem partial_cmp_spec (self other : legacy_importer.RecentImport)
    (h : CoreCmpOrd.cmp self other ⦃ fun _ => True ⦄) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      ∃ o, CoreCmpOrd.cmp self other = ok o ∧ result = some o ⦄ := by
  obtain ⟨o, ho, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.1 h
  refine Keystore2Verify.SpecStyle.spec_of_ok (v := some o) ?_ ⟨o, ho, rfl⟩
  unfold partial_cmp
  simp [ho]

end keystore2.legacy_importer.RecentImport.Insts.CoreCmpPartialOrdRecentImport

namespace keystore2.legacy_importer.RecentImport.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter

/-- **Spec theorem for `keystore2::legacy_importer::{impl core::clone::Clone for keystore2::legacy_importer::RecentImport}::clone`**

conditional: `clone self` returns a copy of `self`: the same `uid` and the same `alias`.
Hypothesis: the assumption about `String::clone` (`StringCloneSpec`). -/
@[step]
theorem clone_spec (self : legacy_importer.RecentImport) (hs : StringCloneSpec) :
    clone self ⦃ (result : legacy_importer.RecentImport) =>
      result = self ⦄ := by
  refine Keystore2Verify.SpecStyle.spec_of_ok (v := self) ?_ rfl
  unfold clone
  simp [hs self.alias, utils.AppUid.Insts.CoreCloneClone.clone]

end keystore2.legacy_importer.RecentImport.Insts.CoreCloneClone

namespace Keystore2Verify.LegacyImporter
open Aeneas Aeneas.Std Result keystore2
open legacy_importer.RecentImport.Insts

/-- exact: if the two uids are equal, `eq` returns what `String::eq` returns for the two
aliases. -/
theorem recent_import_eq_uid_same (x y : legacy_importer.RecentImport) (h : x.uid = y.uid) :
    CoreCmpPartialEqRecentImport.eq x y =
      alloc.string.String.Insts.CoreCmpPartialEqString.eq x.alias y.alias := by
  unfold CoreCmpPartialEqRecentImport.eq
  simp [utils.AppUid.Insts.CoreCmpPartialEqAppUid.eq, h]

/-- exact: if the two uids are equal, `cmp` returns what `String::cmp` returns for the two
aliases. -/
theorem recent_import_cmp_uid_same (x y : legacy_importer.RecentImport) (h : x.uid = y.uid) :
    CoreCmpOrd.cmp x y = alloc.string.String.Insts.CoreCmpOrd.cmp x.alias y.alias := by
  unfold CoreCmpOrd.cmp
  simp [utils.AppUid.Insts.CoreCmpOrd.cmp, h]

end Keystore2Verify.LegacyImporter
