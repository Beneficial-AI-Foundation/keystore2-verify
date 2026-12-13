import Keystore2Verify.Proofs.LegacyImporter.RecentImport
import Keystore2Verify.Proofs.LegacyImporter.CheckEmpty
import Keystore2Verify.Proofs.LegacyImporter.AugmentLegacyCharacteristics

namespace keystore2.legacy_importer.RecentImport.Insts.CoreCmpPartialEqRecentImport
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter

recall eq_spec (self other : legacy_importer.RecentImport)
    (hs : self.uid = other.uid → StringEqSpec) :
    eq self other ⦃ (result : Bool) =>
      (result = true ↔ self.uid = other.uid ∧ self.alias = other.alias) ⦄

end keystore2.legacy_importer.RecentImport.Insts.CoreCmpPartialEqRecentImport

namespace keystore2.legacy_importer.RecentImport.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter

recall cmp_spec (self other : legacy_importer.RecentImport)
    (hs : self.uid.val = other.uid.val → StringCmpSpec) :
    cmp self other ⦃ (result : Ordering) =>
      result = recentImportOrd self other ⦄

end keystore2.legacy_importer.RecentImport.Insts.CoreCmpOrd

namespace keystore2.legacy_importer.RecentImport.Insts.CoreCmpPartialOrdRecentImport
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : legacy_importer.RecentImport)
    (h : CoreCmpOrd.cmp self other ⦃ fun _ => True ⦄) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      ∃ o, CoreCmpOrd.cmp self other = ok o ∧ result = some o ⦄

end keystore2.legacy_importer.RecentImport.Insts.CoreCmpPartialOrdRecentImport

namespace keystore2.legacy_importer.RecentImport.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter

recall clone_spec (self : legacy_importer.RecentImport) (hs : StringCloneSpec) :
    clone self ⦃ (result : legacy_importer.RecentImport) =>
      result = self ⦄

end keystore2.legacy_importer.RecentImport.Insts.CoreCloneClone

namespace keystore2.legacy_importer.LegacyImporterState
open Aeneas Aeneas.Std Result

recall check_empty_spec (self : legacy_importer.LegacyImporterState)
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
          legacy_importer.LegacyImporter.STATE_READY = 1#u8) ⦄

end keystore2.legacy_importer.LegacyImporterState

namespace keystore2.legacy_importer
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter Keystore2Verify.RemoteProvisioning
open key_parameter.KeyParameterValue.Insts
  renaming CoreCmpPartialEqKeyParameterValue → valueEqInst
open augment_legacy_characteristics_file_with_key_characteristics.closure.Insts
  renaming CoreOpsFunctionFnMutTupleShared0KeyParameterBool → augClosure

recall augment_legacy_characteristics_file_with_key_characteristics_spec
    (eqv : key_parameter.KeyParameterValue → key_parameter.KeyParameterValue → Bool)
    (heq : ∀ a b, valueEqInst.eq a b = ok (eqv a b))
    (hany : CoreSliceIterAnySpec
      (augClosure (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter)))
    (from_km legacy : alloc.vec.Vec key_parameter.KeyParameter)
    (sz : Std.Usize) (hsz : core.mem.size_of key_parameter.KeyParameter = ok sz)
    (hpos : 0 < sz.val)
    (hcap : max 4 (2 * (augmentList eqv from_km.val legacy.val).length) * sz.val ≤
      Std.Isize.max) :
    augment_legacy_characteristics_file_with_key_characteristics
        (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter) from_km legacy
      ⦃ (result : alloc.vec.Vec key_parameter.KeyParameter) =>
      result.val = augmentList eqv from_km.val legacy.val ⦄

end keystore2.legacy_importer

namespace Keystore2Verify.LegacyImporter
open Aeneas Aeneas.Std Result keystore2
open legacy_importer.RecentImport.Insts

recall recent_import_eq_uid_same (x y : legacy_importer.RecentImport) (h : x.uid = y.uid) :
    CoreCmpPartialEqRecentImport.eq x y =
      alloc.string.String.Insts.CoreCmpPartialEqString.eq x.alias y.alias

recall recent_import_cmp_uid_same (x y : legacy_importer.RecentImport) (h : x.uid = y.uid) :
    CoreCmpOrd.cmp x y = alloc.string.String.Insts.CoreCmpOrd.cmp x.alias y.alias

end Keystore2Verify.LegacyImporter
