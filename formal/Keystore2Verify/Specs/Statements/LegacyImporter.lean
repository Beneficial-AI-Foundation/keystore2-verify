/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.LegacyImporter.RecentImport
import Keystore2Verify.Proofs.LegacyImporter.CheckEmpty
import Keystore2Verify.Proofs.LegacyImporter.AugmentLegacyCharacteristics

/-!
# Exported statements for `LegacyImporter`

The statements of `Proofs/LegacyImporter/`, restated with `recall`.
-/

namespace keystore2.legacy_importer.RecentImport.Insts.CoreCmpPartialEqRecentImport
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter

recall eq_spec (self other : legacy_importer.RecentImport)
    (hs : self.uid = other.uid → StringEqSpec) :
    eq self other ⦃ (result : Bool) =>
      (result = true ↔ self.uid = other.uid ∧ self.alias = other.alias) ⦄

/-- info: 'keystore2.legacy_importer.RecentImport.Insts.CoreCmpPartialEqRecentImport.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.string.String.Insts.CoreCmpPartialEqString.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.legacy_importer.RecentImport.Insts.CoreCmpPartialEqRecentImport

namespace keystore2.legacy_importer.RecentImport.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter

recall cmp_spec (self other : legacy_importer.RecentImport)
    (hs : self.uid.val = other.uid.val → StringCmpSpec) :
    cmp self other ⦃ (result : Ordering) =>
      result = recentImportOrd self other ⦄

/-- info: 'keystore2.legacy_importer.RecentImport.Insts.CoreCmpOrd.cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.string.String.Insts.CoreCmpOrd.cmp] -/
#guard_msgs (whitespace := lax) in
#print axioms cmp_spec

end keystore2.legacy_importer.RecentImport.Insts.CoreCmpOrd

namespace keystore2.legacy_importer.RecentImport.Insts.CoreCmpPartialOrdRecentImport
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : legacy_importer.RecentImport)
    (h : CoreCmpOrd.cmp self other ⦃ fun _ => True ⦄) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      ∃ o, CoreCmpOrd.cmp self other = ok o ∧ result = some o ⦄

/-- info: 'keystore2.legacy_importer.RecentImport.Insts.CoreCmpPartialOrdRecentImport.partial_cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.string.String.Insts.CoreCmpOrd.cmp] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_cmp_spec

end keystore2.legacy_importer.RecentImport.Insts.CoreCmpPartialOrdRecentImport

namespace keystore2.legacy_importer.RecentImport.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter

recall clone_spec (self : legacy_importer.RecentImport) (hs : StringCloneSpec) :
    clone self ⦃ (result : legacy_importer.RecentImport) =>
      result = self ⦄

/-- info: 'keystore2.legacy_importer.RecentImport.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.string.String.Insts.CoreCloneClone.clone] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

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

/-- info: 'keystore2.legacy_importer.LegacyImporterState.check_empty_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 async_task.AsyncTaskState,
 rusqlite.Connection,
 alloc.sync.Arc,
 legacy_blob.LegacyBlobLoader.is_empty,
 std.path.PathBuf,
 core.sync.atomic.Atomic,
 std.hash.random.RandomState,
 core.sync.atomic.private.Align1,
 std.collections.hash.map.HashMap,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.rwlock.RwLock,
 alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms check_empty_spec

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
    (hany : CoreSliceIterAnySpec
      (augClosure (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter)))
    (from_km legacy : alloc.vec.Vec key_parameter.KeyParameter)
    (heq : ∀ (j : Nat) (hj : j < legacy.val.length),
      ∀ y ∈ augmentList eqv from_km.val (legacy.val.take j),
        valueEqInst.eq y.value legacy.val[j].value = ok (eqv y.value legacy.val[j].value))
    (hcap :
      from_km.val.length < (augmentList eqv from_km.val legacy.val).length →
        ∃ sz : Std.Usize,
          core.mem.size_of key_parameter.KeyParameter = ok sz ∧
          0 < sz.val ∧
          max 4 (2 * (augmentList eqv from_km.val legacy.val).length) * sz.val ≤
            Std.Isize.max) :
    augment_legacy_characteristics_file_with_key_characteristics
        (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter) from_km legacy
      ⦃ (result : alloc.vec.Vec key_parameter.KeyParameter) =>
      result.val = augmentList eqv from_km.val legacy.val ⦄

/-- info: 'keystore2.legacy_importer.augment_legacy_characteristics_file_with_key_characteristics_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.mem.size_of,
 std.path.PathBuf,
 std.time.SystemTime,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Algorithm.Algorithm.Insts.CoreCmpPartialEqAlgorithm.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.BlockMode.BlockMode.Insts.CoreCmpPartialEqBlockMode.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Digest.Digest.Insts.CoreCmpPartialEqDigest.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.EcCurve.EcCurve.Insts.CoreCmpPartialEqEcCurve.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpPartialEqHardwareAuthenticatorType.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyOrigin.KeyOrigin.Insts.CoreCmpPartialEqKeyOrigin.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyPurpose.KeyPurpose.Insts.CoreCmpPartialEqKeyPurpose.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.MlDsaVariant.MlDsaVariant.Insts.CoreCmpPartialEqMlDsaVariant.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.PaddingMode.PaddingMode.Insts.CoreCmpPartialEqPaddingMode.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms augment_legacy_characteristics_file_with_key_characteristics_spec

end keystore2.legacy_importer
