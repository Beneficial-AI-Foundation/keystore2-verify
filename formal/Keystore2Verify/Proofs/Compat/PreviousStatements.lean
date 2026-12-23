/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Utils.KeyCharacteristicsToInternal
import Keystore2Verify.Proofs.Enforcements.IsGivenTimePassed
import Keystore2Verify.Proofs.Operation.OperationDbGet
import Keystore2Verify.Proofs.DatabaseKeystoreDb.StoreNewCertificate
import Keystore2Verify.Proofs.DatabaseKeystoreDb.StoreNewKey
import Keystore2Verify.Proofs.DatabaseKeystoreDb.GetStorageStat
import Keystore2Verify.Proofs.LegacyBlob.BlobEq
import Keystore2Verify.Proofs.LegacyBlob.MoveKeystoreFileIfExists
import Keystore2Verify.Proofs.LegacyBlob.LegacyKeyCharacteristics
import Keystore2Verify.Proofs.LegacyImporter.AugmentLegacyCharacteristics

/-!
# Backward-compatibility derivations for strengthened specification theorems

Each theorem in this module restates the previous (weaker) version of a tightened specification
theorem and derives it directly from the strengthened version without unfolding the extracted
function body. This mechanically witnesses that every tightening is strictly stronger than the
statement it replaced.
-/

namespace Keystore2Verify.Compat.PreviousStatements

section UtilsKeyCharacteristicsToInternal
open Aeneas Aeneas.Std Result
open keystore2 keystore2.utils
open Keystore2Verify.Utils
open utils.key_characteristics_to_internal
open core.iter.adapters
open alloc.vec
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open closure.closure.Insts renaming CoreOpsFunctionFnMutTupleKeyParameterKeyParameter → innerFnMut

/-- Previous statement of `keystore2.utils.key_characteristics_to_internal_spec` (with the
unconditional `size_of` / capacity triple), derived directly from the tightened statement whose
capacity guard applies only when the flattened authorizations are non-empty. -/
theorem key_characteristics_to_internal_spec_prev
    (key_characteristics : Vec KeyCharacteristics.KeyCharacteristics)
    (srcI : KcInner → into_iter.IntoIter KeyParameter.KeyParameter)
    (fnI : KcInner → closure.closure)
    (src : KcFlatMap → into_iter.IntoIter KeyCharacteristics.KeyCharacteristics)
    (fn : KcFlatMap → closure) (front : KcFlatMap → Option KcInner) (valid : KcFlatMap → Prop)
    (hmapDef : MapDefaultSpec innerFnMut srcI fnI) (hmapNext : MapNextSpec innerFnMut srcI fnI)
    (hflatDef : FlatMapDefaultSpec src fn front valid)
    (hflatNext : FlatMapNextSpec src fn front valid)
    (hconv : Keystore2Verify.KeyParameter.ValueFromKmParamContract)
    (sz : Std.Usize) (hsz : core.mem.size_of key_parameter.KeyParameter = ok sz)
    (hpos : 0 < sz.val)
    (hbound :
      max 4 (2 * (key_characteristics.val.flatMap (fun kc => kc.authorizations.val)).length) *
        sz.val ≤ Std.Isize.max) :
    key_characteristics_to_internal key_characteristics
      ⦃ (result : Vec key_parameter.KeyParameter) =>
      List.Forall₂ (fun (ckp : KeyCharacteristics.KeyCharacteristics × KeyParameter.KeyParameter)
          (r : key_parameter.KeyParameter) =>
        Keystore2Verify.KeyParameter.DecodesTo ckp.2 r.value ∧
          r.security_level = ckp.1.securityLevel)
        (key_characteristics.val.flatMap
          (fun kc => (kc.authorizations).val.map (fun kp => (kc, kp)))) result.val ⦄ :=
  key_characteristics_to_internal_spec key_characteristics srcI fnI src fn front valid
    hmapDef hmapNext hflatDef hflatNext hconv (fun _ => ⟨sz, hsz, hpos, hbound⟩)

end UtilsKeyCharacteristicsToInternal

section EnforcementsIsGivenTimePassed
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify std.time core.time Keystore2Verify.Enforcements

/-- Previous pre-epoch-only statement of `is_given_time_passed_spec`, derived from the
full-domain replacement. -/
theorem is_given_time_passed_spec_prev (nanos : SystemTime → Int)
    (dnanos : Duration → Nat) (hep : Database.UnixEpochSpec nanos)
    (hds : Database.DurationSinceSpec nanos dnanos)
    (given_time : Std.I64) (is_given_time_inclusive : Bool) (st : SystemTime)
    (hnow : SystemTime.now = ok st) (hneg : nanos st < 0) :
    enforcements.Enforcements.is_given_time_passed given_time is_given_time_inclusive
      ⦃ (result : Bool) => result = false ⦄ := by
  have hasm : ∀ ep d, SystemTime.UNIX_EPOCH = ok ep →
      SystemTime.duration_since st ep = ok (.Ok d) →
      ∃ ts, Duration.as_millis d = ok ts := by
    intro ep d hep' hd'
    obtain ⟨ep0, hep0_ok, hep0⟩ := hep
    rw [hep0_ok] at hep'; obtain rfl := Result.ok_injective hep'
    obtain ⟨e, herr⟩ := (hds st ep0).2 (by omega)
    rw [herr] at hd'; exact nomatch (Result.ok_injective hd')
  exact WP.spec_mono
    (enforcements.Enforcements.is_given_time_passed_spec nanos dnanos hep hds
      given_time is_given_time_inclusive st hnow hasm)
    fun r hr => by simpa [hneg] using hr

end EnforcementsIsGivenTimePassed

section OperationDbGet
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Operation std.sync.poison.mutex

/-- Previous out-of-range-only statement of `OperationDb.get_spec`, derived from the
full-domain replacement. -/
theorem operation_db_get_spec_prev (hand : OptionAndThenSpec)
    (self : operation.OperationDb) (index : Std.Usize)
    (mg : MutexGuard (alloc.vec.Vec (alloc.sync.Weak operation.Operation alloc.alloc.Global)))
    (hlock : Mutex.lock self.operations = ok (.Ok mg))
    (v : alloc.vec.Vec (alloc.sync.Weak operation.Operation alloc.alloc.Global))
    (hderef : MutexGuard.Insts.CoreOpsDerefDeref.deref mg = ok v)
    (hw : v.val.length ≤ index.val) :
    operation.OperationDb.get self index ⦃ (result : Option (alloc.sync.Arc operation.Operation)) =>
      result = none ⦄ := by
  have hnone : v.val[index.val]? = none := List.getElem?_eq_none hw
  exact WP.spec_mono
    (operation.OperationDb.get_spec hand self index mg hlock v hderef
      (fun _ h => by rw [hnone] at h; cases h))
    fun _ hr => hr.1 hnone

end OperationDbGet

section DatabaseKeystoreDbStepSpecs
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
  renaming INVALID_ARGUMENT → invalidArgument
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open database.perboot.PerbootDB renaming auth_tokens_len → authTokensLen
open android_security_metrics.aidl.android.security.metrics

/-- Previous rejected-descriptor-only statement of `store_new_certificate_spec`, derived from the
full-domain replacement. -/
theorem store_new_certificate_spec_prev (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (cert : Slice Std.U8) (km_uuid : database.Uuid)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hkey : key.alias = none ∨ (key.domain ≠ 0#i32 ∧ key.domain ≠ 2#i32) ∨
      key.blob ≠ none)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : KsErrCtxSpec root database.KeyIdGuard) :
    database.KeystoreDB.store_new_certificate self key key_type cert km_uuid ⦃
        ((res : core.result.Result database.KeyIdGuard anyhow.Error),
          (db1 : database.KeystoreDB)) =>
      db1 = self ∧
      match res with
      | .Ok _ => False
      | .Err e => root e = ErrRoot.ks (error.Error.Rc invalidArgument) ⦄ := by
  have hnew := database.KeystoreDB.store_new_certificate_spec root self key key_type cert km_uuid
    w hwatch drops hwdrop hfmt hargs (fun _ => hctx) ?_
  · obtain ⟨y, hy, hp⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hnew
    exact Keystore2Verify.SpecStyle.spec_of_ok hy (hp.1 hkey)
  · intro a ha hd hb
    exfalso
    rcases hkey with h | h | h
    · rw [ha] at h; cases h
    · rcases hd with hd | hd
      · exact h.1 hd
      · exact h.2 hd
    · exact h hb

/-- Previous rejected-descriptor-only statement of `store_new_key_spec`, derived from the
full-domain replacement. -/
theorem store_new_key_spec_prev (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blob_info : database.BlobInfo) (cert_info : database.CertificateInfo)
    (metadata : database.KeyMetaData) (km_uuid : database.Uuid)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hkey : key.alias = none ∨ (key.domain ≠ 0#i32 ∧ key.domain ≠ 2#i32) ∨
      key.blob ≠ none)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : KsErrCtxSpec root database.KeyIdGuard) :
    database.KeystoreDB.store_new_key self key key_type params blob_info cert_info metadata
      km_uuid ⦃
        ((res : core.result.Result database.KeyIdGuard anyhow.Error),
          (db1 : database.KeystoreDB)) =>
      db1 = self ∧
      match res with
      | .Ok _ => False
      | .Err e => root e = ErrRoot.ks (error.Error.Rc invalidArgument) ⦄ := by
  have hnew := database.KeystoreDB.store_new_key_spec root self key key_type params blob_info
    cert_info metadata km_uuid w hwatch drops hwdrop hfmt hargs (fun _ => hctx) ?_
  · obtain ⟨y, hy, hp⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hnew
    exact Keystore2Verify.SpecStyle.spec_of_ok hy (hp.1 hkey)
  · intro a ha hd hb
    exfalso
    rcases hkey with h | h | h
    · rw [ha] at h; cases h
    · rcases hd with hd | hd
      · exact h.1 hd
      · exact h.2 hd
    · exact h hb

/-- Previous non-SQLite-only statement of `get_storage_stat_spec`, derived from the
full-domain replacement. -/
theorem get_storage_stat_spec_prev (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (storage_type : Storage.Storage)
    (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis_with Storage.Storage.Insts.CoreFmtDebug
      (toStr "KeystoreDB::get_storage_stat") 500#u64 storage_type = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hdb : storage_type.val ≠ storageDatabase) (htab : storageTableName storage_type.val = none)
    (hauth : storage_type.val = storageAuthToken → ∃ (pd : database.perboot.PerbootDB)
      (n sz : Std.Usize), arcDeref alloc.alloc.Global self.perboot = ok pd ∧
      authTokensLen pd = ok n ∧ core.mem.size_of database.AuthTokenEntry = ok sz ∧
      ((n.val * sz.val : Nat) : Int) ≤ Std.I32.max)
    (hother : storage_type.val ≠ storageAuthToken →
      AllocFmtFormatSpec ∧ AnyhowErrorMsgSpec root) :
    database.KeystoreDB.get_storage_stat self storage_type ⦃
        ((res : core.result.Result StorageStats.StorageStats anyhow.Error),
          (db1 : database.KeystoreDB)) =>
      db1 = self ∧
      match res with
      | .Ok stats => storage_type.val = storageAuthToken ∧ ∃ (pd : database.perboot.PerbootDB)
          (n sz : Std.Usize), arcDeref alloc.alloc.Global self.perboot = ok pd ∧
          authTokensLen pd = ok n ∧ core.mem.size_of database.AuthTokenEntry = ok sz ∧
          stats.storage_type = storage_type ∧ stats.unused_size = 0#i32 ∧
          stats.size.val = ((n.val * sz.val : Nat) : Int)
      | .Err e => storage_type.val ≠ storageAuthToken ∧ root e = ErrRoot.other ⦄ := by
  have hnew := database.KeystoreDB.get_storage_stat_spec root self storage_type w hw drops hwdrop
    (fun h => False.elim (hdb h))
    (fun t ht => by rw [htab] at ht; cases ht)
    hauth
    (fun _ _ hna => hother hna)
  obtain ⟨y, hy, hp⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hnew
  exact Keystore2Verify.SpecStyle.spec_of_ok hy (hp.2.2 hdb htab)

end DatabaseKeystoreDbStepSpecs

section LegacyBlobBlobEq
open Aeneas Aeneas.Std Result keystore2

/-- Previous distinct-flags-only statement of `Blob.eq_spec`, derived from the full-domain
replacement. -/
theorem blob_eq_spec_prev (self other : legacy_blob.Blob) (h : self.flags ≠ other.flags) :
    legacy_blob.Blob.Insts.CoreCmpPartialEqBlob.eq self other ⦃ (result : Bool) =>
      result = false ⦄ :=
  WP.spec_mono
    (legacy_blob.Blob.Insts.CoreCmpPartialEqBlob.eq_spec self other (fun _ => ())
      (fun hf => absurd hf h))
    fun _ hr => hr.1 h

end LegacyBlobBlobEq

section LegacyBlobMoveKeystoreFileIfExists
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open core.ops.function renaming Fn → functionFn

/-- Previous non-NotFound-only statement of `move_keystore_file_if_exists_spec`, derived from
the full-domain replacement. -/
theorem move_keystore_file_if_exists_spec_prev (root : anyhow.Error → ErrRoot)
    (hmsg : MessageSpecs) (rootIo : IoError → ErrRoot)
    (hctx : IoErrCtxSpec rootIo root Unit)
    (inst : functionFn legacy_blob.LegacyBlobLoader (utils.AppUid × Str × Str) std.path.PathBuf)
    (hmk : MakeFilenameClosure inst)
    (src_uid dest_uid : utils.AppUid) (src_alias dest_alias pre : Str)
    (l : legacy_blob.LegacyBlobLoader) (src dest : std.path.PathBuf)
    (hsrc : inst.call l (src_uid, src_alias, pre) = ok src)
    (hdest : inst.call l (dest_uid, dest_alias, pre) = ok dest)
    (r : core.result.Result Unit IoError) (hr : renameCall src dest = ok r)
    (hkeq : ∀ e, r = .Err e → IoKindEqSpec)
    (hk : ∀ e, r = .Err e → ∃ k, ioErrorKind e = ok k ∧ k ≠ ioNotFound ∧ k ≠ ioInterrupted)
    (hroot : ∀ e, r = .Err e → ExternalsMore.IoRootSpec rootIo) :
    legacy_blob.LegacyBlobLoader.move_keystore_file_if_exists
        inst src_uid dest_uid src_alias dest_alias pre l
      ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok _ => r = .Ok ()
      | .Err e' => (∃ e, r = .Err e) ∧ root e' = ErrRoot.other ⦄ :=
  WP.spec_mono
    (legacy_blob.LegacyBlobLoader.move_keystore_file_if_exists_spec root hmsg rootIo hctx inst hmk
      src_uid dest_uid src_alias dest_alias pre l src dest hsrc hdest r hr hkeq
      (fun e he => by obtain ⟨k, h1, _, h3⟩ := hk e he; exact ⟨k, h1, h3⟩)
      (fun e _ he _ _ => hroot e he))
    fun res hres => by
      cases res with
      | Ok _ =>
        rcases hres with hok | ⟨e, he, hnf⟩
        · exact hok
        · obtain ⟨k, hek, hne, _⟩ := hk e he
          rw [hnf] at hek
          exact absurd (Result.ok_injective hek).symm hne
      | Err e' =>
        obtain ⟨⟨e, _, he, _, _⟩, hr'⟩ := hres
        exact ⟨⟨e, he⟩, hr'⟩

end LegacyBlobMoveKeystoreFileIfExists

section LegacyKeyCharacteristicsAndAugment
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.LegacyBlob Keystore2Verify.LegacyImporter Keystore2Verify.RemoteProvisioning
open key_parameter.KeyParameter.Insts renaming
  CoreCloneClone.clone → kpClone,
  CoreCmpPartialEqKeyParameter → kpEqInst,
  CoreCmpOrd → kpOrdInst
open key_parameter.KeyParameterValue.Insts renaming
  CoreCmpPartialEqKeyParameterValue → valueEqInst
open legacy_importer.augment_legacy_characteristics_file_with_key_characteristics.closure.Insts
  renaming CoreOpsFunctionFnMutTupleShared0KeyParameterBool → augClosure

/-- Previous global-quantifier statement of `LegacyKeyCharacteristics::clone_spec`. -/
theorem lkc_clone_spec_prev (self : legacy_blob.LegacyKeyCharacteristics)
    (hkp : lkcList self ≠ [] → ∀ x, kpClone x = ok x) :
    legacy_blob.LegacyKeyCharacteristics.Insts.CoreCloneClone.clone self
      ⦃ (result : legacy_blob.LegacyKeyCharacteristics) => result = self ⦄ :=
  legacy_blob.LegacyKeyCharacteristics.Insts.CoreCloneClone.clone_spec self
    (fun x hx => hkp (List.ne_nil_of_mem hx) x)

/-- Previous global-quantifier statement of `LegacyKeyCharacteristics::eq_spec`. -/
theorem lkc_eq_spec_prev (self other : legacy_blob.LegacyKeyCharacteristics)
    (hkp : characteristicsIndex self = characteristicsIndex other →
      (lkcList self).length = (lkcList other).length → lkcList self ≠ [] →
      ∀ x y, ∃ r, kpEqInst.eq x y = ok r ∧ (r = true ↔ x = y)) :
    legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpPartialEqLegacyKeyCharacteristics.eq
        self other
      ⦃ (result : Bool) =>
        (characteristicsIndex self ≠ characteristicsIndex other → result = false) ∧
        (characteristicsIndex self = characteristicsIndex other →
          (result = true ↔ lkcList self = lkcList other)) ⦄ :=
  legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpPartialEqLegacyKeyCharacteristics.eq_spec
    self other (fun hidx hlen _ h1 _ _ =>
      hkp hidx hlen (List.ne_nil_of_length_pos (by omega)) _ _)

private lemma hcmp_of_old (self other : legacy_blob.LegacyKeyCharacteristics)
    (c : key_parameter.KeyParameter → key_parameter.KeyParameter → Ordering)
    (hc : characteristicsIndex self = characteristicsIndex other → lkcList self ≠ [] →
      lkcList other ≠ [] → ∀ x y, kpOrdInst.cmp x y = ok (c x y))
    (hv : characteristicsIndex self = characteristicsIndex other → lkcList self ≠ [] →
      lkcList other ≠ [] → VecCmpSpec c)
    (hnil : ∀ a b, (self = .Cache a ∧ other = .Cache b ∨ self = .File a ∧ other = .File b) →
      a.val = [] ∨ b.val = [] →
      alloc.vec.Vec.Insts.CoreCmpOrd.cmp alloc.alloc.Global kpOrdInst a b =
        ok (Keystore2Verify.LegacyBlob.lexOrd c a.val b.val)) :
    ∀ a b, (self = .Cache a ∧ other = .Cache b ∨ self = .File a ∧ other = .File b) →
      alloc.vec.Vec.Insts.CoreCmpOrd.cmp alloc.alloc.Global kpOrdInst a b =
        ok (Keystore2Verify.LegacyBlob.lexOrd c a.val b.val) := by
  intro a b hsame
  by_cases hne : a.val = [] ∨ b.val = []
  · exact hnil a b hsame hne
  · push Not at hne
    rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hv rfl hne.1 hne.2 (hc rfl hne.1 hne.2) a b
    · exact hv rfl hne.1 hne.2 (hc rfl hne.1 hne.2) a b

/-- Previous global-quantifier statement of `LegacyKeyCharacteristics::cmp_spec`. -/
theorem lkc_cmp_spec_prev (self other : legacy_blob.LegacyKeyCharacteristics)
    (c : key_parameter.KeyParameter → key_parameter.KeyParameter → Ordering)
    (hc : characteristicsIndex self = characteristicsIndex other → lkcList self ≠ [] →
      lkcList other ≠ [] → ∀ x y, kpOrdInst.cmp x y = ok (c x y))
    (hv : characteristicsIndex self = characteristicsIndex other → lkcList self ≠ [] →
      lkcList other ≠ [] → VecCmpSpec c)
    (hnil : ∀ a b, (self = .Cache a ∧ other = .Cache b ∨ self = .File a ∧ other = .File b) →
      a.val = [] ∨ b.val = [] →
      alloc.vec.Vec.Insts.CoreCmpOrd.cmp alloc.alloc.Global kpOrdInst a b =
        ok (Keystore2Verify.LegacyBlob.lexOrd c a.val b.val)) :
    legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpOrd.cmp self other
      ⦃ (result : Ordering) => result = lkcOrder c self other ⦄ :=
  legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpOrd.cmp_spec
    self other c (hcmp_of_old self other c hc hv hnil)

/-- Previous global-quantifier statement of `LegacyKeyCharacteristics::partial_cmp_spec`. -/
theorem lkc_partial_cmp_spec_prev (self other : legacy_blob.LegacyKeyCharacteristics)
    (c : key_parameter.KeyParameter → key_parameter.KeyParameter → Ordering)
    (hc : characteristicsIndex self = characteristicsIndex other → lkcList self ≠ [] →
      lkcList other ≠ [] → ∀ x y, kpOrdInst.cmp x y = ok (c x y))
    (hv : characteristicsIndex self = characteristicsIndex other → lkcList self ≠ [] →
      lkcList other ≠ [] → VecCmpSpec c)
    (hnil : ∀ a b, (self = .Cache a ∧ other = .Cache b ∨ self = .File a ∧ other = .File b) →
      a.val = [] ∨ b.val = [] →
      alloc.vec.Vec.Insts.CoreCmpOrd.cmp alloc.alloc.Global kpOrdInst a b =
        ok (Keystore2Verify.LegacyBlob.lexOrd c a.val b.val)) :
    legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpPartialOrdLegacyKeyCharacteristics.partial_cmp
        self other
      ⦃ (result : Option Ordering) => result = some (lkcOrder c self other) ⦄ :=
  open legacy_blob.LegacyKeyCharacteristics.Insts in
  CoreCmpPartialOrdLegacyKeyCharacteristics.partial_cmp_spec
    self other c (hcmp_of_old self other c hc hv hnil)

/-- Previous global-quantifier and unconditional-`size_of` statement of
`augment_legacy_characteristics_file_with_key_characteristics_spec`. -/
theorem augment_legacy_characteristics_spec_prev
    (eqv : key_parameter.KeyParameterValue → key_parameter.KeyParameterValue → Bool)
    (heq : ∀ a b, valueEqInst.eq a b = ok (eqv a b))
    (hany : CoreSliceIterAnySpec
      (augClosure (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter)))
    (from_km legacy : alloc.vec.Vec key_parameter.KeyParameter)
    (sz : Std.Usize) (_hsz : core.mem.size_of key_parameter.KeyParameter = ok sz)
    (hpos : 0 < sz.val)
    (hcap : max 4 (2 * (augmentList eqv from_km.val legacy.val).length) * sz.val ≤
      Std.Isize.max) :
    legacy_importer.augment_legacy_characteristics_file_with_key_characteristics
        (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter) from_km legacy
      ⦃ (result : alloc.vec.Vec key_parameter.KeyParameter) =>
      result.val = augmentList eqv from_km.val legacy.val ⦄ := by
  have hL : (augmentList eqv from_km.val legacy.val).length ≤ Std.Usize.max := by
    have h1 : (augmentList eqv from_km.val legacy.val).length ≤
        max 4 (2 * (augmentList eqv from_km.val legacy.val).length) := by omega
    have h2 : max 4 (2 * (augmentList eqv from_km.val legacy.val).length) ≤
        max 4 (2 * (augmentList eqv from_km.val legacy.val).length) * sz.val :=
      Nat.le_mul_of_pos_right _ hpos
    have h3 : Std.Isize.max < (Std.Usize.max : Int) := by
      simp only [Std.Isize.max, Std.Usize.max, Std.Isize.numBits, Std.Usize.numBits,
        IScalarTy.Isize_numBits_eq, UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
    omega
  exact legacy_importer.augment_legacy_characteristics_file_with_key_characteristics_spec
    eqv hany from_km legacy (fun y x _ => heq y.value x.value) hL

end LegacyKeyCharacteristicsAndAugment

end Keystore2Verify.Compat.PreviousStatements
