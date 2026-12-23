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
import Keystore2Verify.Proofs.EcCrypto.AgreeKey
import Keystore2Verify.Proofs.EcCrypto.EncryptMessage
import Keystore2Verify.Proofs.EcCrypto.DecryptMessage
import Keystore2Verify.Proofs.SuperKey.PopulateCacheFromSuperKeyBlob
import Keystore2Verify.Proofs.AuditLog.LogKeyGenerated
import Keystore2Verify.Proofs.AuditLog.LogKeyImported
import Keystore2Verify.Proofs.AuditLog.LogKeyDeleted
import Keystore2Verify.Proofs.Service.ListEntries
import Keystore2Verify.Proofs.Service.CountNumEntries
import Keystore2Verify.Proofs.SuperKey.GetOrCreateSuperKey
import Keystore2Verify.Proofs.BootLevelKeys.ExpandKey
import Keystore2Verify.Proofs.BootLevelKeys.AesKey
import Keystore2Verify.Proofs.BootLevelKeys.AdvanceBootLevel
import Keystore2Verify.Proofs.LegacyBlob.MakeUserPathName
import Keystore2Verify.Proofs.LegacyBlob.MakeSuperKeyFilename
import Keystore2Verify.Proofs.LegacyBlob.ListUser
import Keystore2Verify.Proofs.LegacyBlob.RemoveUserDirIfEmpty
import Keystore2Verify.Proofs.LegacyBlob.RemoveSuperKey
import Keystore2Verify.Proofs.LegacyBlob.HasSuperKey
import Keystore2Verify.Proofs.LegacyBlob.IsEmptyUser
import Keystore2Verify.Proofs.LegacyBlob.RemoveLegacyKeystoreEntry
import Keystore2Verify.Proofs.LegacyBlob.ReadLegacyKeystoreEntry
import Keystore2Verify.Proofs.LegacyBlob.LoadSuperKey
import Keystore2Verify.Proofs.DatabasePerboot.PerbootDB
import Keystore2Verify.Proofs.Enforcements.TokenReceiverMapDefault
import Keystore2Verify.Proofs.Enforcements.EnforcementsDefault
import Keystore2Verify.Proofs.MetricsStore.Default
import Keystore2Verify.Proofs.Error.IntoBinder
import Keystore2Verify.Proofs.DatabaseKeystoreDb.Pragma
import Keystore2Verify.Proofs.Database.DateTime
import Keystore2Verify.Proofs.MetricsStore.RoundLatency

/-!
# Backward-compatibility derivations for strengthened specification theorems

Each theorem in this module restates the previous version of a tightened specification theorem
and derives it from the updated theorem without unfolding the target function body, establishing
backward compatibility relative to any updated contract definitions.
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
  have hnot : ∀ a, key.alias = some a → (key.domain = 0#i32 ∨ key.domain = 2#i32) →
      key.blob = none → False := by
    intro a ha hd hb
    rcases hkey with h | h | h
    · rw [ha] at h; cases h
    · rcases hd with hd | hd
      · exact h.1 hd
      · exact h.2 hd
    · exact h hb
  have hnew := database.KeystoreDB.store_new_key_spec root self key key_type params blob_info
    cert_info metadata km_uuid w hwatch drops hwdrop hfmt hargs (fun _ => hctx)
    (fun a ha hd hb => (hnot a ha hd hb).elim) (fun a ha hd hb _ => (hnot a ha hd hb).elim)
  obtain ⟨y, hy, hp⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hnew
  exact Keystore2Verify.SpecStyle.spec_of_ok hy (hp.1 hkey)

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
    (sz : Std.Usize) (hsz : core.mem.size_of key_parameter.KeyParameter = ok sz)
    (hpos : 0 < sz.val)
    (hcap : max 4 (2 * (augmentList eqv from_km.val legacy.val).length) * sz.val ≤
      Std.Isize.max) :
    legacy_importer.augment_legacy_characteristics_file_with_key_characteristics
        (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter) from_km legacy
      ⦃ (result : alloc.vec.Vec key_parameter.KeyParameter) =>
      result.val = augmentList eqv from_km.val legacy.val ⦄ :=
  legacy_importer.augment_legacy_characteristics_file_with_key_characteristics_spec
    eqv hany from_km legacy (fun _ _ y _ => heq y.value _) (fun _ => ⟨sz, hsz, hpos, hcap⟩)

end LegacyKeyCharacteristicsAndAugment

section EcCrypto
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.EcCrypto
open Keystore2Verify.SpecStyle
open keystore2.ec_crypto.ECDHPrivateKey

/-- Previous specification of `agree_key_spec` derived from the strengthened spec. -/
theorem agree_key_spec_prev (root : anyhow.Error → ErrRoot)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (h_fmt : AllocFmtFormatSpec)
    (h_hz : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (h_hp : CryptoCtxSpec root keystore2_crypto.OwnedECPoint)
    (h_len : KeystoreCryptoHkdfExpandSpec)
    (h_deref : TotalAssumption zvecDeref)
    (h_ext : Total2Assumption keystore2_crypto.hkdf_extract)
    (h_oct : TotalAssumption keystore2_crypto.ec_point_oct_to_point)
    (h_gp : TotalAssumption keystore2_crypto.OwnedECPoint.get_point)
    (self : ec_crypto.ECDHPrivateKey)
    (salt other_public_key sender_public_key recipient_public_key : Slice Std.U8)
    (version : keystore2_crypto.EcdhComputeKeyVersion)
    (h_ecdh : ∀ eps, ∃ r, keystore2_crypto.ecdh_compute_key eps self version = ok r)
    (h_exp : ∀ prk, ∃ r,
      keystore2_crypto.hkdf_expand keystore2_crypto.AES_256_KEY_LENGTH prk aesKeyInfo = ok r) :
    agree_key self salt other_public_key sender_public_key recipient_public_key version
      ⦃ (result : core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) =>
      match result with
      | .Ok key =>
        ∃ s, zvecDeref key = ok s ∧ s.length = 32
      | .Err e' =>
        ∃ ce, root e' = ErrRoot.crypto ce ∧
          ((∃ a b, keystore2_crypto.hkdf_extract a b = ok (.Err ce)) ∨
           keystore2_crypto.ec_point_oct_to_point other_public_key = ok (.Err ce) ∨
           (∃ eps, keystore2_crypto.ecdh_compute_key eps self version = ok (.Err ce)) ∨
           (∃ prk, keystore2_crypto.hkdf_expand keystore2_crypto.AES_256_KEY_LENGTH prk aesKeyInfo =
             ok (.Err ce))) ⦄ := by
  refine WP.spec_mono (agree_key_spec root h_args h_fmt h_hz h_hp h_len
    self salt other_public_key sender_public_key recipient_public_key version
    (h_ext sender_public_key salt)
    (fun k1 _ => h_deref k1)
    (fun _ s1 _ _ => h_ext recipient_public_key s1)
    (fun _ _ _ _ _ _ => h_oct other_public_key)
    (fun _ _ _ pt _ _ _ _ => h_gp pt)
    (fun _ _ _ _ eps _ _ _ _ _ => h_ecdh eps)
    (fun _ _ k2 _ _ sec _ _ _ _ _ _ =>
      let ⟨ss, hss⟩ := h_deref sec; let ⟨s2, hs2⟩ := h_deref k2; ⟨ss, s2, hss, hs2⟩)
    (fun _ _ _ _ _ _ ss s2 _ _ _ _ _ _ _ _ => h_ext ss s2)
    (fun _ _ _ _ _ _ _ _ prk _ _ _ _ _ _ _ _ _ =>
      let ⟨s3, hs3⟩ := h_deref prk; let ⟨r, hr⟩ := h_exp s3; ⟨s3, r, hs3, hr⟩)) ?_
  intro result hres
  cases result with
  | Ok _ => exact hres.2
  | Err _ =>
    obtain ⟨ce, hroot, hcases⟩ := hres
    refine ⟨ce, hroot, ?_⟩
    rcases hcases with
      h1 | ⟨_, s1, _, _, h2⟩ | ⟨_, _, _, _, _, _, h3⟩ |
      ⟨_, _, _, _, eps, _, _, _, _, _, h4⟩ |
      ⟨_, _, _, _, _, _, ss, s2, _, _, _, _, _, _, _, _, h5⟩ |
      ⟨_, _, _, _, _, _, _, _, _, s3, _, _, _, _, _, _, _, _, _, _, h6⟩
    · exact Or.inl ⟨sender_public_key, salt, h1⟩
    · exact Or.inl ⟨recipient_public_key, s1, h2⟩
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl ⟨eps, h4⟩))
    · exact Or.inl ⟨ss, s2, h5⟩
    · exact Or.inr (Or.inr (Or.inr ⟨s3, h6⟩))

/-- Previous specification of `encrypt_message_spec` derived from the strengthened spec. -/
theorem encrypt_message_spec_prev (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (h_fmt : AllocFmtFormatSpec)
    (h_c82 : ExternalsMore.AnyWalkedCtxSpec walks root ec_crypto.ECDHPrivateKey)
    (h_c83 : ExternalsMore.AnyWalkedCtxSpec walks root (alloc.vec.Vec Std.U8))
    (h_c84 : CryptoCtxSpec root (alloc.vec.Vec Std.U8))
    (h_c93 : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (h_c95 : CryptoCtxSpec root
      (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8))
    (h_oct : EcPointPointToOctSpec)
    (h_salt_len : KeystoreCryptoGenerateSaltSpec)
    (h_aes_len : AesGcmEncryptSpec)
    (recipient_public_key message : Slice Std.U8)
    (h_gen : ∃ r, generate = ok r ∧ ∀ e, r = .Err e → walks e)
    (h_pk : ∀ k, generate = ok (.Ok k) →
      ∃ r, public_key k = ok r ∧ ∀ e, r = .Err e → walks e)
    (h_salt : ∃ r, keystore2_crypto.generate_salt = ok r)
    (h_agree : ∀ k spk salt, generate = ok (.Ok k) → public_key k = ok (.Ok spk) →
      keystore2_crypto.generate_salt = ok (.Ok salt) →
      ∃ r, agree_key k (alloc.vec.Vec.deref salt) recipient_public_key
        (alloc.vec.Vec.deref spk) recipient_public_key
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok r ∧
        ∀ e, r = .Err e → walks e)
    (h_aes : ∀ key, ∃ ks r,
      zvecDeref key = ok ks ∧ keystore2_crypto.aes_gcm_encrypt message ks = ok r) :
    encrypt_message recipient_public_key message
      ⦃ (result : core.result.Result
          (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 ×
            alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8) anyhow.Error) =>
      match result with
      | .Ok (spk, salt, iv, ct, tag) =>
        1 ≤ spk.val.length ∧ spk.val.length ≤ 133 ∧
        salt.val.length = 16 ∧
        iv.val.length = 12 ∧
        tag.val.length = 16 ∧
        ct.val.length = message.length
      | .Err e' =>
        (∃ e, generate = ok (.Err e) ∧ root e' = root e) ∨
        (∃ k e, generate = ok (.Ok k) ∧ public_key k = ok (.Err e) ∧ root e' = root e) ∨
        (∃ ce, keystore2_crypto.generate_salt = ok (.Err ce) ∧ root e' = ErrRoot.crypto ce) ∨
        (∃ k spk salt e, generate = ok (.Ok k) ∧ public_key k = ok (.Ok spk) ∧
          keystore2_crypto.generate_salt = ok (.Ok salt) ∧
          agree_key k (alloc.vec.Vec.deref salt) recipient_public_key
            (alloc.vec.Vec.deref spk) recipient_public_key
            keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Err e) ∧
          root e' = root e) ∨
        (∃ ks ce, keystore2_crypto.aes_gcm_encrypt message ks = ok (.Err ce) ∧
          root e' = ErrRoot.crypto ce) ⦄ := by
  refine WP.spec_mono (encrypt_message_spec walks root h_args h_fmt
    h_c82 h_c83 h_c84 h_c93 h_c95 h_oct h_salt_len h_aes_len recipient_public_key message
    h_gen h_pk (fun _ _ _ _ => h_salt) h_agree (fun _ _ _ key _ _ _ _ => h_aes key)) ?_
  intro result hres
  cases result with
  | Ok _ => exact hres.2
  | Err _ =>
    rcases hres with
      h1 | h2 | ⟨_, _, ce, _, _, hs, hr⟩ | h4 | ⟨_, _, _, _, ks, ce, _, _, _, _, _, he, hr⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl ⟨ce, hs, hr⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ks, ce, he, hr⟩)))

/-- Previous specification of `decrypt_message_spec` derived from the strengthened spec. -/
theorem decrypt_message_spec_prev (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (h_fmt : AllocFmtFormatSpec)
    (h_c : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (h_c131 : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (h_len : AesGcmDecryptSpec)
    (self : ec_crypto.ECDHPrivateKey)
    (sender_public_key salt iv ciphertext tag : Slice Std.U8)
    (h_pk : ∃ r, public_key self = ok r)
    (h_agree_cur : ∀ rpk, public_key self = ok (.Ok rpk) →
      ∃ r, agree_key self salt sender_public_key sender_public_key (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok r ∧
        ∀ e, r = .Err e → walks e)
    (h_agree_leg : ∀ rpk, public_key self = ok (.Ok rpk) →
      ∃ r, agree_key self salt sender_public_key sender_public_key (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.LegacyTruncated = ok r ∧
        ∀ e, r = .Err e → walks e)
    (h_dec : ∀ key, ∃ ks r,
      zvecDeref key = ok ks ∧ keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = ok r) :
    decrypt_message self sender_public_key salt iv ciphertext tag
      ⦃ (result : core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) =>
      match result with
      | .Ok p =>
        ∃ s, zvecDeref p = ok s ∧ s.length = ciphertext.length
      | .Err e' =>
        public_key self = ok (.Err e') ∨
        (∃ rpk e, public_key self = ok (.Ok rpk) ∧
          agree_key self salt sender_public_key sender_public_key (alloc.vec.Vec.deref rpk)
            keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Err e) ∧
          root e' = root e) ∨
        (∃ rpk e, public_key self = ok (.Ok rpk) ∧
          agree_key self salt sender_public_key sender_public_key (alloc.vec.Vec.deref rpk)
            keystore2_crypto.EcdhComputeKeyVersion.LegacyTruncated = ok (.Err e) ∧
          root e' = root e) ∨
        (∃ ks ce, keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = ok (.Err ce) ∧
          root e' = ErrRoot.crypto ce) ⦄ := by
  refine WP.spec_mono (decrypt_message_spec walks root h_args h_fmt h_c h_c131 h_len
    self sender_public_key salt iv ciphertext tag
    h_pk h_agree_cur (fun _ key _ _ => h_dec key)
    (fun rpk _ _ _ hpk _ _ _ => h_agree_leg rpk hpk)
    (fun _ _ _ _ key2 _ _ _ _ _ => h_dec key2)) ?_
  intro result hres
  cases result with
  | Ok _ => exact hres.2
  | Err _ =>
    rcases hres with
      h1 | h2 | ⟨rpk, _, _, _, e, hpk, _, _, _, ha2, hr⟩ |
      ⟨_, _, _, _, _, ks2, ce, _, _, _, _, _, _, hd2, hr⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl ⟨rpk, e, hpk, ha2, hr⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ks2, ce, hd2, hr⟩))

end EcCrypto

section SuperKeyPopulateCache
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey

/-- Derives the previous `populate_cache_from_super_key_blob_spec` (which omitted the post-state
equation for `install_credential_encrypted_key_for_user`) from the strengthened statement. -/
theorem populate_cache_from_super_key_blob_spec_prev (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (hc1 : ExternalsMore.AnyWalkedCtxSpec walks root SuperKeyArc)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (view : SuperKeyArc → SuperKeyFields SuperKeyArc) (material : SuperKeyArc → List Std.U8)
    (hkdf kdf : KdfFn) (gcmOpen : GcmOpenFn) (ops : ExtractOps)
    (hxc : ExtractSuperKeyContract view material walks root hkdf kdf gcmOpen ops)
    (strong : SuperKeyArc → Nat) (ukEnts : UserKeyEntries) (kiEnts : KeyIndexEntries)
    (weakTo : WeakToArc)
    (weak : super_key.SuperKeyManager → utils.AndroidUserId → SuperKeyArc → Nat)
    (drops : super_key.SuperKeyManager → utils.AndroidUserId → SuperKeyArc → Prop)
    (self : super_key.SuperKeyManager) (user : utils.AndroidUserId)
    (algorithm : super_key.SuperEncryptionAlgorithm)
    (entry : database.KeyEntry) (pw : keystore2_crypto.Password)
    (hext : super_key.SuperKeyManager.extract_super_key_from_key_entry
      algorithm entry pw none ⦃ fun _ => True ⦄)
    (hinstall : ∀ k,
      super_key.SuperKeyManager.extract_super_key_from_key_entry algorithm entry pw none =
        ok (.Ok k) →
      ExternalsMore.AnyWalkedCtxSpec walks root Unit ∧ ArcCloneSpec strong ∧
      InstallCredentialKeyContract view walks root ukEnts kiEnts weakTo weak drops ∧
      (strong k : Int) ≤ Std.Isize.max ∧ (weak self user k : Int) ≤ Std.Isize.max ∧
      drops self user k) :
    super_key.SuperKeyManager.populate_cache_from_super_key_blob self user algorithm entry pw ⦃
        ((res : core.result.Result SuperKeyArc anyhow.Error),
         (self1 : super_key.SuperKeyManager)) =>
      match res with
      | .Ok k =>
          super_key.SuperKeyManager.extract_super_key_from_key_entry
            algorithm entry pw none = ok (.Ok k) ∧
          view k = ⟨algorithm, .DatabaseId entry.id, none⟩ ∧ PasswordBlob entry ∧
          self1.data.boot_level_key_cache = self.data.boot_level_key_cache ∧
          (∃ w, MapUpdate kiEnts self.data.key_index self1.data.key_index entry.id w ∧
            weakTo w k) ∧
          CredentialInstalled ukEnts super_key.UserSuperKeys.credential_encrypted userKeysRest
            (none, none, none) self.data.user_keys self1.data.user_keys user k
      | .Err e =>
          self1 = self ∧ ∃ x,
            super_key.SuperKeyManager.extract_super_key_from_key_entry
              algorithm entry pw none = ok (.Err x) ∧
            root e = root x ⦄ :=
  WP.spec_mono
    (super_key.SuperKeyManager.populate_cache_from_super_key_blob_spec root walks hc1 hfmt hstr
      view material hkdf kdf gcmOpen ops hxc strong ukEnts kiEnts weakTo weak drops self user
      algorithm entry pw hext hinstall)
    (fun ⟨res, _⟩ h => by
      cases res with
      | Ok k => exact ⟨h.1, h.2.2⟩
      | Err e => exact h)

end SuperKeyPopulateCache

section AuditLogEvents
open Aeneas Aeneas.Std Result keystore2
open android_system_keystore2.aidl.android.system.keystore2
open Keystore2Verify.AuditLog

/-- Derives the previous domain-restricted `log_key_generated_spec` from the strengthened
statement. -/
theorem log_key_generated_spec_prev (key : KeyDescriptor.KeyDescriptor)
    (calling_app : Std.U32) (success : Bool)
    (obs : AuditEnqueueObs) (occ : Nat)
    (hc : LogKeyEventContract obs occ)
    (hocc : HasCallArgs obs occ 210024#u32 key calling_app success)
    (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hret : audit_log.log_key_event 210024#u32 key calling_app success ⦃ fun _ => True ⦄) :
    audit_log.log_key_generated key calling_app success ⦃ (result : Unit) =>
      result = () ∧
      ∃ o : Std.I32,
        (key.domain = 0#i32 → o.bv = calling_app.bv) ∧
        (key.domain = 2#i32 →
          o.bv = key.nspace.bv.setWidth 32 ||| 0x80000000#32 ∧ o.val < 0) ∧
        FreshAuditEnqueue obs occ 210024#u32 key calling_app success o ⦄ :=
  WP.spec_mono
    (audit_log.log_key_generated_spec key calling_app success obs occ hc hocc
      (fun h0 h2 => False.elim (hdom.elim h0 h2))
      (fun h0 h2 => False.elim (hdom.elim h0 h2))
      (fun h0 h2 => False.elim (hdom.elim h0 h2))
      (fun h0 h2 => False.elim (hdom.elim h0 h2)) hret)
    (fun _ ⟨hu, o, h0, h2, _, hfr⟩ => ⟨hu, o, h0, h2, hfr⟩)

/-- Derives the previous domain-restricted `log_key_imported_spec` from the strengthened
statement. -/
theorem log_key_imported_spec_prev (key : KeyDescriptor.KeyDescriptor)
    (calling_app : Std.U32) (success : Bool)
    (obs : AuditEnqueueObs) (occ : Nat)
    (hc : LogKeyEventContract obs occ)
    (hocc : HasCallArgs obs occ 210025#u32 key calling_app success)
    (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hret : audit_log.log_key_event 210025#u32 key calling_app success ⦃ fun _ => True ⦄) :
    audit_log.log_key_imported key calling_app success ⦃ (result : Unit) =>
      result = () ∧
      ∃ o : Std.I32,
        (key.domain = 0#i32 → o.bv = calling_app.bv) ∧
        (key.domain = 2#i32 →
          o.bv = key.nspace.bv.setWidth 32 ||| 0x80000000#32 ∧ o.val < 0) ∧
        FreshAuditEnqueue obs occ 210025#u32 key calling_app success o ⦄ :=
  WP.spec_mono
    (audit_log.log_key_imported_spec key calling_app success obs occ hc hocc
      (fun h0 h2 => False.elim (hdom.elim h0 h2))
      (fun h0 h2 => False.elim (hdom.elim h0 h2))
      (fun h0 h2 => False.elim (hdom.elim h0 h2))
      (fun h0 h2 => False.elim (hdom.elim h0 h2)) hret)
    (fun _ ⟨hu, o, h0, h2, _, hfr⟩ => ⟨hu, o, h0, h2, hfr⟩)

/-- Derives the previous domain-restricted `log_key_deleted_spec` from the strengthened
statement. -/
theorem log_key_deleted_spec_prev (key : KeyDescriptor.KeyDescriptor)
    (calling_app : Std.U32) (success : Bool)
    (obs : AuditEnqueueObs) (occ : Nat)
    (hc : LogKeyEventContract obs occ)
    (hocc : HasCallArgs obs occ 210026#u32 key calling_app success)
    (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hret : audit_log.log_key_event 210026#u32 key calling_app success ⦃ fun _ => True ⦄) :
    audit_log.log_key_deleted key calling_app success ⦃ (result : Unit) =>
      result = () ∧
      ∃ o : Std.I32,
        (key.domain = 0#i32 → o.bv = calling_app.bv) ∧
        (key.domain = 2#i32 →
          o.bv = key.nspace.bv.setWidth 32 ||| 0x80000000#32 ∧ o.val < 0) ∧
        FreshAuditEnqueue obs occ 210026#u32 key calling_app success o ⦄ :=
  WP.spec_mono
    (audit_log.log_key_deleted_spec key calling_app success obs occ hc hocc
      (fun h0 h2 => False.elim (hdom.elim h0 h2))
      (fun h0 h2 => False.elim (hdom.elim h0 h2))
      (fun h0 h2 => False.elim (hdom.elim h0 h2))
      (fun h0 h2 => False.elim (hdom.elim h0 h2)) hret)
    (fun _ ⟨hu, o, h0, h2, _, hfr⟩ => ⟨hu, o, h0, h2, hfr⟩)

end AuditLogEvents

section ServiceListEntriesClosure
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.Service
open android_system_keystore2.aidl.android.system.keystore2
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut
open service.KeystoreService.list_entries.closure.Insts
  renaming
    CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecKeyDescriptorError → listClosure

/-- Derives the previous error-only statement of the `list_entries` closure from the unified
`call_once_spec`. -/
theorem list_entries_closure_call_once_spec_prev
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbList : database.KeystoreDB → Domain.Domain → Std.I64 → Option Str →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (hlist : ListKeyEntriesContract walks root legacy dbList entries)
    (domain : Domain.Domain) (nspace : Std.I64)
    (db : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut db = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error)
    (kd' : database.KeystoreDB)
    (hcall : utils.list_key_entries kd domain nspace none = ok (r, kd'))
    (e : anyhow.Error)
    (herr : PhaseErr (legacy kd domain nspace) (dbList kd domain nspace none) e)
    (hwe : walks e) :
    listClosure.call_once (domain, nspace) db
      ⦃ (result : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ walks e' ∧ root e' = root e ⦄ :=
  WP.spec_mono
    (listClosure.call_once_spec walks root legacy dbList entries hlist domain nspace db rm back kd
      f1 f2 hb hd r kd' hcall)
    (fun _ h => h.2.2.1 e herr hwe)

end ServiceListEntriesClosure

section ServiceListEntriesBatchedClosure
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.Service
open android_system_keystore2.aidl.android.system.keystore2
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut
open service.KeystoreService.list_entries_batched.closure.Insts
  renaming
    CoreOpsFunctionFnOnceTupleShared4RefCellKeystoreDBResultVecKeyDescriptorError → batchClosure

/-- Derives the previous error-only statement of the `list_entries_batched` closure from the
unified `call_once_spec`. -/
theorem list_entries_batched_closure_call_once_spec_prev
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbList : database.KeystoreDB → Domain.Domain → Std.I64 → Option Str →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (hlist : ListKeyEntriesContract walks root legacy dbList entries)
    (domain : Domain.Domain) (nspace : Std.I64) (start_past_alias : Option Str)
    (db : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut db = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error)
    (kd' : database.KeystoreDB)
    (hcall : utils.list_key_entries kd domain nspace start_past_alias = ok (r, kd'))
    (e : anyhow.Error)
    (herr : PhaseErr (legacy kd domain nspace) (dbList kd domain nspace start_past_alias) e)
    (hwe : walks e) :
    batchClosure.call_once (domain, nspace, start_past_alias) db
      ⦃ (result : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ walks e' ∧ root e' = root e ⦄ :=
  WP.spec_mono
    (batchClosure.call_once_spec walks root legacy dbList entries hlist domain nspace
      start_past_alias db rm back kd f1 f2 hb hd r kd' hcall)
    (fun _ h => h.2.2.1 e herr hwe)

end ServiceListEntriesBatchedClosure

section ServiceCountNumEntriesClosure
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.Service
open android_system_keystore2.aidl.android.system.keystore2
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut
open service.KeystoreService.count_num_entries.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultI32Error → countClosure

/-- Derives the previous error-only statement of the `count_num_entries` closure from the unified
`call_once_spec`. -/
theorem count_num_entries_closure_call_once_spec_prev
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbCount : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (hcount : CountKeyEntriesContract walks root legacy dbCount entries)
    (domain : Domain.Domain) (nspace : Std.I64)
    (db : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut db = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result Std.I32 anyhow.Error) (kd' : database.KeystoreDB)
    (hcall : utils.count_key_entries kd domain nspace = ok (r, kd'))
    (e : anyhow.Error) (herr : PhaseErr (legacy kd domain nspace) (dbCount kd domain nspace) e)
    (hwe : walks e) :
    countClosure.call_once (domain, nspace) db
      ⦃ (result : core.result.Result Std.I32 anyhow.Error) =>
      ∃ e', result = .Err e' ∧ walks e' ∧ root e' = root e ⦄ :=
  WP.spec_mono
    (countClosure.call_once_spec walks root legacy dbCount entries hcount domain nspace db rm back
      kd f1 f2 hb hd r kd' hcall)
    (fun _ h => h.2.2.1 e herr hwe)

end ServiceCountNumEntriesClosure

section SuperKeyGetOrCreate
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey

open keystore2.super_key.SuperKeyManager in
/-- Previous postcondition of `get_or_create_super_key_spec` (without the `load_super_key`
post-state clause on `db1`) derived from the strengthened `get_or_create_super_key_spec`. -/
theorem get_or_create_super_key_spec_prev (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (material : SuperKeyArc → List Std.U8) (hkdf kdf : KdfFn) (gcmOpen : GcmOpenFn)
    (ops : ExtractOps) (dropsGuard : database.KeyIdGuard → Prop) (dropsRw : SuperKeyArc → Prop)
    (self : super_key.SuperKeyManager) (db : database.KeystoreDB) (user : utils.AndroidUserId)
    (key_type : super_key.SuperKeyType) (password : keystore2_crypto.Password)
    (reencrypt_with : Option SuperKeyArc)
    (hload : database.KeystoreDB.load_super_key db key_type user ⦃ fun _ => True ⦄)
    (hrw : ∀ x db1, database.KeystoreDB.load_super_key db key_type user = ok (.Err x, db1) →
      ReencryptDropReturns dropsRw reencrypt_with)
    (hext : ∀ g ke db1,
      database.KeystoreDB.load_super_key db key_type user = ok (.Ok (some (g, ke)), db1) →
      ExtractSuperKeyContract view material walks root hkdf kdf gcmOpen ops ∧ dropsGuard g ∧
      extract_super_key_from_key_entry key_type.algorithm ke password reencrypt_with
        ⦃ fun _ => True ⦄)
    (hcreate : ∀ db1, database.KeystoreDB.load_super_key db key_type user = ok (.Ok none, db1) →
      CreateSuperKeyContract view ∧
      create_super_key self db1 user key_type password reencrypt_with ⦃ fun _ => True ⦄) :
    get_or_create_super_key self db user key_type password reencrypt_with ⦃
        ((res : core.result.Result SuperKeyArc anyhow.Error),
         (self1 : super_key.SuperKeyManager),
         (db1 : database.KeystoreDB)) =>
      self1 = self ∧
      (match res with
      | .Ok k =>
          ExistingSuperKeyLoaded view db user key_type password reencrypt_with k db1 ∨
          (∃ db0 self2, database.KeystoreDB.load_super_key db key_type user = ok (.Ok none, db0) ∧
            create_super_key self db0 user key_type password reencrypt_with =
              ok (.Ok k, self2, db1) ∧
            (view k).algorithm = key_type.algorithm ∧ (∃ id, (view k).id = .DatabaseId id) ∧
            (view k).reencryptWith = reencrypt_with)
      | .Err e =>
          SuperKeyLoadFailed root db user key_type e db1 ∨
          ExistingSuperKeyExtractFailed root db user key_type password reencrypt_with e db1 ∨
          NewSuperKeyCreateFailed root self db user key_type password reencrypt_with e db1) ⦄ := by
  refine WP.spec_mono (get_or_create_super_key_spec root walks view material hkdf kdf gcmOpen
    ops dropsGuard dropsRw self db user key_type password reencrypt_with
    hload hrw hext hcreate) ?_
  rintro ⟨res, self1, db1⟩ ⟨hself, hbody⟩
  refine ⟨hself, ?_⟩
  cases res with
  | Ok k =>
    rcases hbody with hEx | ⟨db0, self2, hld, hcr, halg, ⟨id, hid, _⟩, hrw'⟩
    · exact Or.inl hEx
    · exact Or.inr ⟨db0, self2, hld, hcr, halg, ⟨id, hid⟩, hrw'⟩
  | Err _ => exact hbody

end SuperKeyGetOrCreate

section BootLevelKeys
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.BootLevelKeys
open Keystore2Verify.SpecStyle
open keystore2.boot_level_keys keystore2.boot_level_keys.BootLevelKeyCache
open keystore2.keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8 renaming
  deref → zvecDeref

private theorem bind_ok_inv {α β : Type} {c : Result α} {f : α → Result β} {y : β}
    (h : (do let a ← c; f a) = ok y) : ∃ a, c = ok a ∧ f a = ok y := by
  cases c with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis _ _ => simp at h
  | div => simp at h

private theorem getLast?_of_ne_nil {α : Type} {l : List α} (hne : l ≠ []) :
    ∃ x, l.getLast? = some x := by
  cases h : l.getLast? with
  | some x => exact ⟨x, rfl⟩
  | none =>
    simp only [List.getLast?_eq_none_iff] at h
    exact (hne h).elim

/-- Previous postcondition of `expand_key_spec` derived from the strengthened `expand_key_spec`
under `GetHkdfKeyContract`. -/
theorem expand_key_spec_prev (view : View)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_get_c : GetHkdfKeyContract view walks root)
    (h_ctx : ContextKeySpec walks root)
    (h_cc : ContextCryptoSpec root)
    (h_hkdf : KeystoreCryptoHkdfExpandSpec)
    (h_fmt : AllocFmtFormatSpec)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (self self1 : BootLevelKeyCache)
    (boot_level : BootLevel) (out_len : Std.Usize) (info : Slice Std.U8)
    (r0 : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error)
    (h_get : get_hkdf_key self boot_level = ok (r0, self1))
    (_h_err : ∀ e, r0 = .Err e → walks e)
    (h_exp : ∀ k, r0 = .Ok (some k) →
      ∃ sl r_exp, zvecDeref k = ok sl ∧
        keystore2_crypto.hkdf_expand out_len sl info = ok r_exp) :
    expand_key self boot_level out_len info
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error ×
          BootLevelKeyCache) =>
      result.2 = self1 ∧
      match r0 with
      | .Err e => ∃ e', result.1 = .Err e' ∧ root e' = root e
      | .Ok none => result.1 = .Ok none
      | .Ok (some k) =>
        ∃ sl, zvecDeref k = ok sl ∧
          match result.1 with
          | .Ok (some z) =>
            keystore2_crypto.hkdf_expand out_len sl info = ok (.Ok z) ∧
            ∃ s, zvecDeref z = ok s ∧ s.length = out_len.val
          | .Ok none => False
          | .Err e' =>
            ∃ ce, keystore2_crypto.hkdf_expand out_len sl info = ok (.Err ce) ∧
              root e' = ErrRoot.crypto ce ⦄ := by
  refine WP.spec_mono (expand_key_spec view walks root h_get_c h_ctx h_cc h_hkdf h_fmt h_args
    self boot_level out_len info (fun _ _ => ⟨r0, self1, h_get⟩)
    (fun k _ hk => by
      rw [h_get] at hk; have h := Result.ok_injective hk
      injection h with hr0 _; exact h_exp k hr0)) ?_
  rintro ⟨r1, s1⟩ ⟨hnacc, hacc⟩
  by_cases ha : self.current.val ≤ boot_level.val ∧ view self.cache ≠ []
  · obtain ⟨⟨r0', hget'⟩, _, hbody⟩ := hacc ha
    rw [h_get] at hget'; have h := Result.ok_injective hget'
    injection h with _ hs1; subst hs1
    refine ⟨rfl, ?_⟩
    obtain ⟨last, hlast⟩ := getLast?_of_ne_nil ha.2
    obtain ⟨_, hgc⟩ := h_get_c.2 self boot_level r0 self1 h_get ha.1 last hlast
    cases r0 with
    | Err e =>
      obtain ⟨_, _, ce, hfail, _, hre⟩ := hgc
      cases r1 with
      | Ok o1 =>
        cases o1 with
        | none => exact hbody.elim
        | some _ =>
          obtain ⟨last', _, _, _, hl', hch', _⟩ := hbody
          rw [hlast] at hl'; cases hl'
          exact (HkdfAdvanceChain_not_fail hch' hfail).elim
      | Err e' =>
        rcases hbody with ⟨last', _, ce', hl', hfail', _, hre'⟩ |
          ⟨last', _, _, _, _, hl', hch', _⟩
        · rw [hlast] at hl'; cases hl'
          obtain ⟨_, rfl⟩ := HkdfAdvanceFail_det hfail hfail'
          exact ⟨e', rfl, hre'.trans hre.symm⟩
        · rw [hlast] at hl'; cases hl'
          exact (HkdfAdvanceChain_not_fail hch' hfail).elim
    | Ok opt =>
      cases opt with
      | none => exact hgc.elim
      | some k =>
        obtain ⟨_, hch, hv, hk⟩ := hgc
        cases r1 with
        | Ok o1 =>
          cases o1 with
          | none => exact hbody.elim
          | some _ =>
            obtain ⟨last', _, _, sl', hl', hch', hv', hk', hsl', hexp', s', hs', hlen'⟩ := hbody
            rw [hlast] at hl'; cases hl'
            have := HkdfAdvanceChain_det hch hch'; subst this
            rw [hv] at hk; rw [hv'] at hk'; rw [hk] at hk'; cases hk'
            exact ⟨sl', hsl', hexp', s', hs', hlen'⟩
        | Err _ =>
          rcases hbody with ⟨last', _, _, hl', hf', _⟩ |
            ⟨last', _, _, sl', ce', hl', hch', hv', hk', hsl', hexp', hre'⟩
          · rw [hlast] at hl'; cases hl'
            exact (HkdfAdvanceChain_not_fail hch hf').elim
          · rw [hlast] at hl'; cases hl'
            have := HkdfAdvanceChain_det hch hch'; subst this
            rw [hv] at hk; rw [hv'] at hk'; rw [hk] at hk'; cases hk'
            exact ⟨sl', hsl', ce', hexp', hre'⟩
  · have h1 := hnacc ha
    have hg0 := h_get_c.1 self boot_level ha
    rw [h_get] at hg0; have h := Result.ok_injective hg0
    injection h with hr0 hs1; subst hr0 hs1
    injection h1 with hr1 hs1'; subst hr1 hs1'
    exact ⟨rfl, rfl⟩

/-- Previous postcondition of `aes_key_spec` derived from the strengthened `aes_key_spec`
under `GetHkdfKeyContract`. -/
theorem aes_key_spec_prev (view : View)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_get_c : GetHkdfKeyContract view walks root)
    (h_ctx : ContextKeySpec walks root)
    (h_cc : ContextCryptoSpec root)
    (h_hkdf : KeystoreCryptoHkdfExpandSpec)
    (h_fmt : AllocFmtFormatSpec)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (self self1 : BootLevelKeyCache)
    (boot_level : BootLevel)
    (r0 : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error)
    (h_exp : expand_key self boot_level keystore2_crypto.AES_256_KEY_LENGTH HKDF_AES =
      ok (r0, self1))
    (h_err : ∀ e, r0 = .Err e → walks e) :
    aes_key self boot_level
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error ×
          BootLevelKeyCache) =>
      result.2 = self1 ∧
      match r0 with
      | .Ok none => result.1 = .Ok none
      | .Ok (some z) =>
        result.1 = .Ok (some z) ∧
        ∃ sl, zvecDeref z = ok sl ∧ sl.length = 32
      | .Err e =>
        ∃ e', result.1 = .Err e' ∧ root e' = root e ⦄ := by
  have hget_ex : ∃ rg sg, get_hkdf_key self boot_level = ok (rg, sg) := by
    have h := h_exp; unfold expand_key at h
    obtain ⟨⟨rg, sg⟩, hget, _⟩ := bind_ok_inv h
    exact ⟨rg, sg, hget⟩
  have hexp_ok : ∀ k s1, get_hkdf_key self boot_level = ok (.Ok (some k), s1) →
      ∃ sl r_exp, zvecDeref k = ok sl ∧
        keystore2_crypto.hkdf_expand keystore2_crypto.AES_256_KEY_LENGTH sl HKDF_AES =
          ok r_exp := by
    intro k s1 hk
    have h := h_exp; unfold expand_key at h
    obtain ⟨⟨rg, sg⟩, hget, h⟩ := bind_ok_inv h
    rw [hk] at hget; have := Result.ok_injective hget
    injection this with h1 h2; subst h1 h2
    obtain ⟨_, _, h⟩ := bind_ok_inv h; obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s0, _, h⟩ := bind_ok_inv h; obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
    rw [h_ctx.1 (Or.inl rfl) (some k) s0] at hr1; have := Result.ok_injective hr1; subst this
    obtain ⟨cf, hcf, h⟩ := bind_ok_inv h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    obtain ⟨_, hom, _⟩ := bind_ok_inv h
    simp only [core.option.Option.map] at hom
    obtain ⟨r_exp, hcall, _⟩ := bind_ok_inv hom
    dsimp only [
      expand_key.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ZVecResultZVecError.call_once]
      at hcall
    obtain ⟨sl, hsl, hr_exp⟩ := bind_ok_inv hcall
    exact ⟨sl, r_exp, hsl, hr_exp⟩
  have hexp_post := spec_iff_ok.mp (expand_key_spec view walks root h_get_c h_ctx h_cc h_hkdf
    h_fmt h_args self boot_level keystore2_crypto.AES_256_KEY_LENGTH HKDF_AES
    (fun _ _ => hget_ex) hexp_ok)
  obtain ⟨⟨r0', self1'⟩, hexp', hpost0⟩ := hexp_post
  rw [h_exp] at hexp'; have h := Result.ok_injective hexp'
  injection h with hr0 hs1; subst hr0 hs1
  refine WP.spec_mono (aes_key_spec view walks root h_get_c h_ctx h_cc h_hkdf h_fmt h_args
    self boot_level (fun _ _ => hget_ex) hexp_ok
    (fun e _ he => by
      rw [h_exp] at he; have := Result.ok_injective he
      injection this with h1 _; exact h_err e h1)) ?_
  rintro ⟨r1, s1⟩ ⟨hnacc, hacc⟩
  by_cases ha : self.current.val ≤ boot_level.val ∧ view self.cache ≠ []
  · obtain ⟨⟨_, hget1⟩, _, hbody1⟩ := hacc ha
    obtain ⟨⟨_, hget0⟩, _, hbody0⟩ := hpost0.2 ha
    rw [hget0] at hget1; have h := Result.ok_injective hget1
    injection h with _ hs; subst hs
    refine ⟨rfl, ?_⟩
    cases r0 with
    | Ok o0 =>
      cases o0 with
      | none => exact hbody0.elim
      | some _ =>
        obtain ⟨_, _, _, _, hl0, hc0, hv0, hk0, hd0, he0, _, _, _⟩ := hbody0
        cases r1 with
        | Ok o1 =>
          cases o1 with
          | none => exact hbody1.elim
          | some _ =>
            obtain ⟨_, _, _, _, hl1, hc1, hv1, hk1, hd1, he1, s1', hs1', hlen1⟩ := hbody1
            rw [hl0] at hl1; cases hl1
            have := HkdfAdvanceChain_det hc0 hc1; subst this
            rw [hv0] at hk0; rw [hv1] at hk1; rw [hk0] at hk1; cases hk1
            rw [hd0] at hd1; have := Result.ok_injective hd1; subst this
            rw [he0] at he1; cases Result.ok_injective he1
            exact ⟨rfl, s1', hs1', hlen1⟩
        | Err _ =>
          rcases hbody1 with ⟨_, _, _, hl1, hf1, _⟩ |
            ⟨_, _, _, _, _, hl1, hc1, hv1, hk1, hd1, he1, _⟩
          · rw [hl0] at hl1; cases hl1; exact (HkdfAdvanceChain_not_fail hc0 hf1).elim
          · rw [hl0] at hl1; cases hl1
            have := HkdfAdvanceChain_det hc0 hc1; subst this
            rw [hv0] at hk0; rw [hv1] at hk1; rw [hk0] at hk1; cases hk1
            rw [hd0] at hd1; have := Result.ok_injective hd1; subst this
            rw [he0] at he1; cases Result.ok_injective he1
    | Err _ =>
      cases r1 with
      | Ok o1 =>
        cases o1 with
        | none => exact hbody1.elim
        | some _ =>
          obtain ⟨_, _, _, _, hl1, hc1, hv1, hk1, hd1, he1, _⟩ := hbody1
          rcases hbody0 with ⟨_, _, _, hl0, hf0, _⟩ |
            ⟨_, _, _, _, _, hl0, hc0, hv0, hk0, hd0, he0, _⟩
          · rw [hl0] at hl1; cases hl1; exact (HkdfAdvanceChain_not_fail hc1 hf0).elim
          · rw [hl0] at hl1; cases hl1
            have := HkdfAdvanceChain_det hc0 hc1; subst this
            rw [hv0] at hk0; rw [hv1] at hk1; rw [hk0] at hk1; cases hk1
            rw [hd0] at hd1; have := Result.ok_injective hd1; subst this
            rw [he0] at he1; cases Result.ok_injective he1
      | Err e1 =>
        rcases hbody0 with ⟨_, _, _, hl0, hf0, _, hr0⟩ |
          ⟨_, _, _, _, _, hl0, hc0, hv0, hk0, hd0, he0, hr0⟩ <;>
        rcases hbody1 with ⟨_, _, _, hl1, hf1, _, hr1⟩ |
          ⟨_, _, _, _, _, hl1, hc1, hv1, hk1, hd1, he1, hr1⟩
        · rw [hl0] at hl1; cases hl1
          obtain ⟨_, rfl⟩ := HkdfAdvanceFail_det hf0 hf1
          exact ⟨e1, rfl, hr1.trans hr0.symm⟩
        · rw [hl0] at hl1; cases hl1; exact (HkdfAdvanceChain_not_fail hc1 hf0).elim
        · rw [hl0] at hl1; cases hl1; exact (HkdfAdvanceChain_not_fail hc0 hf1).elim
        · rw [hl0] at hl1; cases hl1
          have := HkdfAdvanceChain_det hc0 hc1; subst this
          rw [hv0] at hk0; rw [hv1] at hk1; rw [hk0] at hk1; cases hk1
          rw [hd0] at hd1; have := Result.ok_injective hd1; subst this
          rw [he0] at he1; cases Result.ok_injective he1
          exact ⟨e1, rfl, hr1.trans hr0.symm⟩
  · have h1 := hnacc ha; have h0 := hpost0.1 ha
    injection h0 with hr0 hs0; subst hr0 hs0
    injection h1 with hr1 hs1; subst hr1 hs1
    exact ⟨rfl, rfl⟩

/-- Previous postcondition of `advance_boot_level_spec` derived from the strengthened
`advance_boot_level_spec` under `GetHkdfKeyContract`. -/
theorem advance_boot_level_spec_prev (view : View)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_get_c : GetHkdfKeyContract view walks root)
    (h_empty : ZVecQueueIsEmptySpec view)
    (h_len : ZVecQueueLenSpec view)
    (h_split : ZVecQueueSplitOffSpec view)
    (h_max : LogMaxLevelSpec) (h_cmp : LogLevelPartialCmpSpec)
    (h_loc : LogLocSpec) (h_log : LogPrivateApiLogSpec)
    (h_ctx : ContextKeySpec walks root)
    (h_fmt : AllocFmtFormatSpec)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (self self1 : BootLevelKeyCache)
    (new_boot_level : BootLevel)
    (r0 : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error)
    (h_get : self.current.val ≤ new_boot_level.val → view self.cache ≠ [] →
      get_hkdf_key self new_boot_level = ok (r0, self1))
    (_h_ok : self.current.val ≤ new_boot_level.val → view self.cache ≠ [] →
      ∀ o, r0 = .Ok o →
        self1.current.val ≤ new_boot_level.val ∧
        new_boot_level.val - self1.current.val ≤ (view self1.cache).length)
    (_h_err : self.current.val ≤ new_boot_level.val → view self.cache ≠ [] →
      ∀ e, r0 = .Err e → walks e) :
    advance_boot_level self new_boot_level
      ⦃ (result : core.result.Result Unit anyhow.Error × BootLevelKeyCache) =>
      (¬ (self.current.val ≤ new_boot_level.val ∧ view self.cache ≠ []) →
        result = (.Ok (), self)) ∧
      (self.current.val ≤ new_boot_level.val ∧ view self.cache ≠ [] →
        match r0 with
        | .Ok _ =>
          result.1 = .Ok () ∧
          result.2.current = new_boot_level ∧
          view result.2.cache = (view self1.cache).drop (new_boot_level.val - self1.current.val)
        | .Err e =>
          result.2 = self1 ∧
          ∃ e', result.1 = .Err e' ∧ root e' = root e) ⦄ := by
  refine WP.spec_mono (advance_boot_level_spec view walks root h_get_c h_empty h_len h_split
    h_max h_cmp h_loc h_log h_ctx h_fmt h_args self new_boot_level
    (fun hle hne => ⟨r0, self1, h_get hle hne⟩)) ?_
  rintro ⟨r1, s1⟩ ⟨hnacc, hacc⟩
  refine ⟨hnacc, fun ha => ?_⟩
  have hbody := hacc ha
  obtain ⟨last, hlast⟩ := getLast?_of_ne_nil ha.2
  have hg := h_get ha.1 ha.2
  obtain ⟨hcur1, hgc⟩ := h_get_c.2 self new_boot_level r0 self1 hg ha.1 last hlast
  cases r0 with
  | Ok o =>
    cases o with
    | none => exact hgc.elim
    | some _ =>
      obtain ⟨_, hch, hv1, _⟩ := hgc
      cases r1 with
      | Ok u =>
        cases u
        obtain ⟨hcur', _, _, hl', hch', hv'⟩ := hbody
        rw [hlast] at hl'; cases hl'
        have := HkdfAdvanceChain_det hch hch'; subst this
        dsimp only
        rw [hcur1, hv1]
        exact ⟨rfl, hcur', hv'⟩
      | Err _ =>
        obtain ⟨_, _, _, _, _, hl', hf', _⟩ := hbody
        rw [hlast] at hl'; cases hl'
        exact (HkdfAdvanceChain_not_fail hch hf').elim
  | Err _ =>
    obtain ⟨_, _, _, hf, _, hre⟩ := hgc
    cases r1 with
    | Ok u =>
      cases u
      obtain ⟨_, _, _, hl', hch', _⟩ := hbody
      rw [hlast] at hl'; cases hl'
      exact (HkdfAdvanceChain_not_fail hch' hf).elim
    | Err e' =>
      obtain ⟨⟨_, hg'⟩, _, _, _, _, hl', hf', _, hre'⟩ := hbody
      rw [hg] at hg'; have h := Result.ok_injective hg'
      injection h with _ hs; subst hs
      rw [hlast] at hl'; cases hl'
      obtain ⟨_, rfl⟩ := HkdfAdvanceFail_det hf hf'
      exact ⟨rfl, e', rfl, hre'.trans hre.symm⟩

end BootLevelKeys

section LegacyBlobPathHlen
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)

/-- Previous `make_user_path_name_spec` (with `hlen`) derived from the strengthened spec. -/
theorem make_user_path_name_spec_prev (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (_hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max) :
    legacy_blob.LegacyBlobLoader.make_user_path_name self user
      ⦃ (result : std.path.PathBuf) => view result = userDirBytes (view self.path) user ⦄ :=
  legacy_blob.LegacyBlobLoader.make_user_path_name_spec pview view hps self user

/-- Previous `make_super_key_filename_spec` (with `hlen`) derived from the strengthened spec. -/
theorem make_super_key_filename_spec_prev (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (_hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max) :
    legacy_blob.LegacyBlobLoader.make_super_key_filename self user
      ⦃ (result : std.path.PathBuf) => view result = superKeyFileBytes (view self.path) user ⦄ :=
  legacy_blob.LegacyBlobLoader.make_super_key_filename_spec pview view hps self user

/-- Previous `list_user_spec` (with `hlen`) derived from the strengthened spec. -/
theorem list_user_spec_prev (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (_hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (osBytes : std.ffi.os_str.OsStr → List Std.U8) (dropsDir : std.fs.ReadDir → Prop)
    (nm : std.fs.DirEntry → Option Str) (sz : Std.Usize)
    (hrd : ∃ rd, ReadsUserDirectory pview view self user rd ∧
      UserDirListingContract root rootIo osBytes dropsDir nm sz rd) :
    legacy_blob.LegacyBlobLoader.list_user self user
      ⦃ (result : core.result.Result (alloc.vec.Vec String) anyhow.Error) =>
        match result with
        | .Ok v => ∀ rd, ReadsUserDirectory pview view self user rd → UserDirListed nm rd v
        | .Err e' => root e' = ErrRoot.other ∧
            ∀ rd, ReadsUserDirectory pview view self user rd → UserDirListingFailed rd ⦄ :=
  legacy_blob.LegacyBlobLoader.list_user_spec pview view hps self user root rootIo osBytes
    dropsDir nm sz hrd

/-- Previous `remove_user_dir_if_empty_spec` (with `hlen` and byte-quantified `hr`) derived from
the strengthened spec. -/
theorem remove_user_dir_if_empty_spec_prev (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root Bool)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (r : core.result.Result Bool anyhow.Error)
    (his : legacy_blob.LegacyBlobLoader.is_empty_user self user = ok r)
    (hwalk : ∀ e, r = .Err e → walks e)
    (hps : r = .Ok true → PathSpecs pview view)
    (_hlen : r = .Ok true → 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (hr : r = .Ok true →
      ∀ q, pview q = userDirBytes (view self.path) user → CallReturns (removeDirCall q)) :
    legacy_blob.LegacyBlobLoader.remove_user_dir_if_empty self user
      ⦃ (result : core.result.Result Unit anyhow.Error) =>
        match result with
        | .Ok _ => ∃ b, r = .Ok b
        | .Err e' => ∃ e, r = .Err e ∧ root e' = root e ⦄ := by
  apply legacy_blob.LegacyBlobLoader.remove_user_dir_if_empty_spec
    root hmsg walks hctx pview view self user r his hwalk hps
  intro hok pb q hpb hq
  obtain ⟨pb', hpb', hvpb'⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
    (legacy_blob.LegacyBlobLoader.make_user_path_name_spec pview view (hps hok) self user)
  rw [hpb] at hpb'; cases Result.ok_injective hpb'
  obtain ⟨q', hq', hvq'⟩ := (hps hok).2.2.2.2.1 pb
  rw [hq] at hq'; cases Result.ok_injective hq'
  exact hr hok q (by rw [hvq', hvpb'])

/-- Previous `remove_super_key_spec` (with `hlen` and byte-quantified `hr1`/`hr2`) derived from
the strengthened spec. -/
theorem remove_super_key_spec_prev (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (_hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hr1 : ∀ q, pview q = superKeyFileBytes (view self.path) user → CallReturns (removeFileCall q))
    (r : core.result.Result Bool anyhow.Error)
    (his : legacy_blob.LegacyBlobLoader.is_empty_user self user = ok r)
    (hr2 : r = .Ok true →
      ∀ q, pview q = userDirBytes (view self.path) user → CallReturns (removeDirCall q)) :
    legacy_blob.LegacyBlobLoader.remove_super_key self user
      ⦃ (result : Unit) => result = () ⦄ := by
  apply legacy_blob.LegacyBlobLoader.remove_super_key_spec pview view hps self user ?_ r his ?_
  · intro pb q hpb hq
    obtain ⟨pb', hpb', hvpb'⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (legacy_blob.LegacyBlobLoader.make_super_key_filename_spec pview view hps self user)
    rw [hpb] at hpb'; cases Result.ok_injective hpb'
    obtain ⟨q', hq', hvq'⟩ := hps.2.2.2.2.1 pb
    rw [hq] at hq'; cases Result.ok_injective hq'
    exact hr1 q (by rw [hvq', hvpb'])
  · intro hok pb q hpb hq
    obtain ⟨pb', hpb', hvpb'⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (legacy_blob.LegacyBlobLoader.make_user_path_name_spec pview view hps self user)
    rw [hpb] at hpb'; cases Result.ok_injective hpb'
    obtain ⟨q', hq', hvq'⟩ := hps.2.2.2.2.1 pb
    rw [hq] at hq'; cases Result.ok_injective hq'
    exact hr2 hok q (by rw [hvq', hvpb'])

end LegacyBlobPathHlen

section LegacyBlobPathObs
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError renaming
  next → readDirNextFn
open std.path.Path renaming is_file → pathIsFile, is_dir → pathIsDir

/-- Previous `has_super_key_spec` (with `hlen` and byte-quantified `hf`) derived from the
strengthened spec. -/
theorem has_super_key_spec_prev (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId) (b : Bool)
    (_hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (hf : ∀ p, pview p = superKeyFileBytes (view self.path) user → pathIsFile p = ok b) :
    legacy_blob.LegacyBlobLoader.has_super_key self user ⦃ (result : Bool) => result = b ⦄ := by
  apply legacy_blob.LegacyBlobLoader.has_super_key_spec pview view hps self user b
  intro pb p hpb hp
  obtain ⟨pb', hpb', hvpb'⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
    (legacy_blob.LegacyBlobLoader.make_super_key_filename_spec pview view hps self user)
  rw [hpb] at hpb'; cases Result.ok_injective hpb'
  obtain ⟨p', hp', hvp'⟩ := hps.2.2.2.1 pb
  rw [hp] at hp'; cases Result.ok_injective hp'
  exact hf p (by rw [hvp', hvpb'])

/-- Previous `is_empty_user_spec` (with `hlen` and byte-quantified `hdir`/`hrd`) derived from the
strengthened spec. -/
theorem is_empty_user_spec_prev (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (_hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (b : Bool) (hdir : ∀ p, pview p = userDirBytes (view self.path) user → pathIsDir p = ok b)
    (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (dropsDir : std.fs.ReadDir → Prop)
    (hmsg : b = true → MessageSpecs)
    (hctx : b = true → IoErrCtxSpec rootIo root std.fs.ReadDir)
    (hrd : b = true → ∃ rd,
      (∀ p, pview p = userDirBytes (view self.path) user → pathReadDirCall p = ok rd) ∧
      (∀ dir, rd = .Ok dir → ∃ o dir', readDirNextFn dir = ok (o, dir') ∧ dropsDir dir') ∧
      (∀ e, rd = .Err e →
        (∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted) ∧ ExternalsMore.IoRootSpec rootIo)) :
    legacy_blob.LegacyBlobLoader.is_empty_user self user
      ⦃ (result : core.result.Result Bool anyhow.Error) =>
        match result with
        | .Ok v => (b = false ∧ v = true) ∨
            (b = true ∧ ∀ rd,
              (∀ p, pview p = userDirBytes (view self.path) user → pathReadDirCall p = ok rd) →
              ∃ dir, rd = .Ok dir ∧ ∀ o dir', readDirNextFn dir = ok (o, dir') → v = o.isNone)
        | .Err e' => b = true ∧ root e' = ErrRoot.other ∧ ∀ rd,
            (∀ p, pview p = userDirBytes (view self.path) user → pathReadDirCall p = ok rd) →
            ∃ e, rd = .Err e ⦄ := by
  have hmk_view : ∀ pb, legacy_blob.LegacyBlobLoader.make_user_path_name self user = ok pb →
      view pb = userDirBytes (view self.path) user := by
    intro pb hpb
    obtain ⟨pb', hpb', hv⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (legacy_blob.LegacyBlobLoader.make_user_path_name_spec pview view hps self user)
    rw [hpb] at hpb'; cases Result.ok_injective hpb'; exact hv
  have hspec := legacy_blob.LegacyBlobLoader.is_empty_user_spec pview view hps self user b
    (fun pb p hpb hp => by
      obtain ⟨p', hp', hvp'⟩ := hps.2.2.2.2.1 pb
      rw [hp] at hp'; cases Result.ok_injective hp'
      exact hdir p (by rw [hvp', hmk_view pb hpb]))
    root rootIo dropsDir hmsg hctx
    (fun hb => let ⟨rd, h1, h2, h3⟩ := hrd hb; ⟨rd, fun pb p hpb hp => by
      obtain ⟨p', hp', hvp'⟩ := hps.2.2.2.1 pb
      rw [hp] at hp'; cases Result.ok_injective hp'
      exact h1 p (by rw [hvp', hmk_view pb hpb]), h2, h3⟩)
  obtain ⟨res, hres, hpost⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hspec
  refine Keystore2Verify.SpecStyle.spec_of_ok hres ?_
  cases res with
  | Ok v =>
    rcases hpost with h | ⟨hb, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨hb, fun rd hrd_all => h rd fun pb p hpb hp => ?_⟩
      obtain ⟨p', hp', hvp'⟩ := hps.2.2.2.1 pb
      rw [hp] at hp'; cases Result.ok_injective hp'
      exact hrd_all p (by rw [hvp', hmk_view pb hpb])
  | Err e' =>
    obtain ⟨hb, hroot, h⟩ := hpost
    refine ⟨hb, hroot, fun rd hrd_all => h rd fun pb p hpb hp => ?_⟩
    obtain ⟨p', hp', hvp'⟩ := hps.2.2.2.1 pb
    rw [hp] at hp'; cases Result.ok_injective hp'
    exact hrd_all p (by rw [hvp', hmk_view pb hpb])

/-- Previous `remove_legacy_keystore_entry_spec` (with bundled `hpath` and byte-quantified `hrm`)
derived from the strengthened spec. -/
theorem remove_legacy_keystore_entry_spec_prev (hik : IsKeystoreAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (user : utils.AndroidUserId) (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (walks : anyhow.Error → Prop) (rm : core.result.Result Unit IoError)
    (rdir : core.result.Result Unit anyhow.Error)
    (hlog : hasKnownPrefix al.val = true →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Warn)
    (hpath : hasKnownPrefix al.val = false → LegacyEntryPathContract pview view self uid al user)
    (hrm : hasKnownPrefix al.val = false →
      ∀ q, pview q = entryFileBytes (view self.path) user uid al.val → removeFileCall q = ok rm)
    (hcalls : hasKnownPrefix al.val = false →
      LegacyEntryRemovalContract self user root rootIo walks rm rdir) :
    legacy_blob.LegacyBlobLoader.remove_legacy_keystore_entry self uid al
      ⦃ (result : core.result.Result Bool anyhow.Error) =>
      (hasKnownPrefix al.val = true → result = .Ok false) ∧
      (hasKnownPrefix al.val = false →
        (∀ e, rm = .Err e → ioErrorKind e = ok ioNotFound → result = .Ok false) ∧
        (∀ e k, rm = .Err e → ioErrorKind e = ok k → k ≠ ioNotFound →
          ∃ e', result = .Err e' ∧ root e' = ErrRoot.other) ∧
        (rm = .Ok () → rdir = .Ok () → result = .Ok true) ∧
        (rm = .Ok () → ∀ e, rdir = .Err e → ∃ e', result = .Err e' ∧ root e' = root e)) ⦄ := by
  apply legacy_blob.LegacyBlobLoader.remove_legacy_keystore_entry_spec hik self uid al pview view
    (fun h => (hpath h).1) (fun h => (hpath h).2.1) user root rootIo walks rm rdir hlog
    (fun h => (hpath h).2.2.1) (fun h => (hpath h).2.2.2) ?_ hcalls
  intro hk pb q hmk hq
  obtain ⟨o, ho, _, ho_f⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
    (legacy_blob.LegacyBlobLoader.make_legacy_keystore_entry_filename_spec
      pview view hik self uid al user hlog
      (fun h => (hpath h).1) (fun h => (hpath h).2.1)
      (fun h => (hpath h).2.2.1) (fun h => (hpath h).2.2.2))
  obtain ⟨pb', rfl, hvpb'⟩ := ho_f hk
  rw [hmk] at ho; cases Result.ok_injective ho
  obtain ⟨q', hq', hvq'⟩ := (hpath hk).1.2.2.2.2.1 pb
  rw [hq] at hq'; cases Result.ok_injective hq'
  exact hrm hk q (by rw [hvq', hvpb'])

end LegacyBlobPathObs

section LegacyBlobFileMap
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open legacy_blob.LegacyBlobLoader.read_legacy_keystore_entry.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleBlobOptionVecU8 → entryClosureInst

/-- Previous `read_legacy_keystore_entry_spec` (with bundled `hpath`) derived from the
strengthened spec. -/
theorem read_legacy_keystore_entry_spec_prev {F : Type} (inst : DecryptFn F)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str) (decrypt : F)
    (hik : IsKeystoreAliasContract) (root : anyhow.Error → ErrRoot)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (file : List Std.U8 → Option FileRead) (drops : F → Prop) (zconv : ZVecConv)
    (called : std.path.Path → F → Bool) (user : utils.AndroidUserId) (fr : FileRead)
    (v : legacy_blob.BlobValue) (a : DecryptArgs)
    (hwarn : hasKnownPrefix al.val = true →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Warn)
    (hinfo : hasKnownPrefix al.val = false → LegacyEntryIgnored inst decrypt zconv fr v a →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Info)
    (hdrop : hasKnownPrefix al.val = true ∨
      ¬ (∃ bs, fr = .bytes bs ∧ BlobHeaderOk bs ∧ BlobValueOf bs v ∧ CallbackArgs v a) →
      drops decrypt)
    (hpath : hasKnownPrefix al.val = false → LegacyEntryPathContract pview view self uid al user)
    (hread : hasKnownPrefix al.val = false →
      LegacyEntryReadContract inst pview file root detail walks drops zconv called fr)
    (hfile : hasKnownPrefix al.val = false →
      file (entryFileBytes (view self.path) user uid al.val) = some fr)
    (hand : hasKnownPrefix al.val = false → LegacyEntryReadOk inst decrypt zconv fr v a →
      OptionAndThenSpec (entryClosureInst inst))
    (hv : hasKnownPrefix al.val = false → ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      (∃ v', BlobValueOf bs v') → BlobValueOf bs v)
    (ha : hasKnownPrefix al.val = false → ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      BlobValueOf bs v → (∃ a', CallbackArgs v a') → CallbackArgs v a)
    (hdec : hasKnownPrefix al.val = false → ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      BlobValueOf bs v → CallbackArgs v a →
      LegacyEntryDecryptContract inst decrypt pview
        (entryFileBytes (view self.path) user uid al.val) walks detail v a bs) :
    legacy_blob.LegacyBlobLoader.read_legacy_keystore_entry inst self uid al decrypt
      ⦃ (result : core.result.Result (Option (alloc.vec.Vec Std.U8)) anyhow.Error) =>
      (hasKnownPrefix al.val = true → result = .Ok none) ∧
      (hasKnownPrefix al.val = false →
        (fr = .absent → result = .Ok none) ∧
        (LegacyBlobReadFailed zconv fr → ErrWithRoot root result ErrRoot.other) ∧
        (∀ bs, fr = .bytes bs → BlobCorrupted bs →
          ErrWithRoot root result (ErrRoot.ks (error.Error.Rc 8#i32))) ∧
        (∀ bs, fr = .bytes bs → BlobKmPlain bs → (∃ z, zconv (blobPayload bs) = .Ok z) →
          result = .Ok none) ∧
        (∀ bs, fr = .bytes bs → BlobHeaderOk bs → BlobValueOf bs v →
          LegacyEntryBlobOutcome inst decrypt root detail v a result)) ⦄ :=
  legacy_blob.LegacyBlobLoader.read_legacy_keystore_entry_spec inst self uid al decrypt
    hik root detail walks pview view (fun h => (hpath h).1) (fun h => (hpath h).2.1)
    file drops zconv called user fr v a hwarn hinfo hdrop
    (fun h => (hpath h).2.2.1) (fun h => (hpath h).2.2.2) hread hfile hand hv ha hdec

end LegacyBlobFileMap

section LegacyBlobLoadSuperKey
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open Keystore2Verify.ExternalsMore (AnyWalkedCtxSpec)

/-- Previous `load_super_key_spec` (with `hlen` and derive-Err-only encrypted contract/outcome)
derived from the strengthened `load_super_key_spec`. -/
theorem load_super_key_spec_prev (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (pw : keystore2_crypto.Password) (root : anyhow.Error → ErrRoot) (hmsg : MessageSpecs)
    (walks : anyhow.Error → Prop) (hctx : AnyWalkedCtxSpec walks root (Option legacy_blob.Blob))
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hps : PathSpecs pview view)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv)
    (h64 : System.Platform.numBits = 64)
    (hrgb : ReadGenericBlobContract h64 pview file zconv root walks)
    (_hlen : 2 * (superKeyFileBytes (view self.path) user).length ≤ Std.Isize.max)
    (fr : FileRead) (hfile : file (superKeyFileBytes (view self.path) user) = some fr)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (hv : ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      (∃ iv' tag' data' salt' n', BlobValueOf bs (.PwEncrypted iv' tag' data' salt' n')) →
      BlobValueOf bs (.PwEncrypted iv tag data salt n))
    (hvc : ∀ bs, fr = .bytes bs →
      (BlobCorrupted bs ∨ BlobHeaderOk bs ∧ LegacySuperKeyWrongBlob zconv bs) → ValueCorruptedSpec)
    (hks : ∀ bs, fr = .bytes bs → BlobHeaderOk bs → LegacySuperKeyWrongBlob zconv bs →
      KsErrCtxSpec root (Option keystore2_crypto.zvec.ZVec))
    (hkey : ∀ bs, fr = .bytes bs → BlobHeaderOk bs →
      BlobValueOf bs (.PwEncrypted iv tag data salt n) →
      (Nat.testBit (blobByte bs 2) 0 = true →
        CryptoCtxSpec root keystore2_crypto.zvec.ZVec ∧ DeriveKeyPbkdf2Spec kdf ∧
          ∃ e, keystore2_crypto.Password.derive_key_pbkdf2 pw
              (Aeneas.Std.alloc.vec.Vec.deref salt) n = ok (.Err e)) ∧
      (Nat.testBit (blobByte bs 2) 0 = false →
        ZVecErrCtxSpec root keystore2_crypto.zvec.ZVec ∧
          ∃ r, keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error.try_from data = ok r ∧
            ∀ z, r = .Ok z → ZVecTryFromVecSpec)) :
    legacy_blob.LegacyBlobLoader.load_super_key self user pw
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) =>
      (fr = .absent → result = .Ok none) ∧
      (LegacyBlobReadFailed zconv fr → ErrWithRoot root result ErrRoot.other) ∧
      (∀ bs, fr = .bytes bs → BlobCorrupted bs →
        ErrWithRoot root result (ErrRoot.ks (error.Error.Rc 8#i32))) ∧
      (∀ bs, fr = .bytes bs → BlobHeaderOk bs → LegacySuperKeyWrongBlob zconv bs →
        ErrWithRoot root result (ErrRoot.ks (error.Error.Rc 8#i32))) ∧
      (∀ bs, fr = .bytes bs → BlobHeaderOk bs →
        BlobValueOf bs (.PwEncrypted iv tag data salt n) →
        (Nat.testBit (blobByte bs 2) 0 = true →
          ∀ e, keystore2_crypto.Password.derive_key_pbkdf2 pw
              (Aeneas.Std.alloc.vec.Vec.deref salt) n = ok (.Err e) →
            ∃ e', result = .Err e' ∧ root e' = ErrRoot.crypto e ∧ ∃ ze, e = .ZVec ze) ∧
        (Nat.testBit (blobByte bs 2) 0 = false →
          PlainLegacySuperKeyOutcome root data bs result)) ⦄ := by
  refine WP.spec_mono (legacy_blob.LegacyBlobLoader.load_super_key_spec self user pw root hmsg
    walks hctx pview view hps file zconv h64 hrgb fr hfile kdf iv tag data salt n hv hvc hks
    (fun bs hfr hhdr hbv =>
      let ⟨h1, h2⟩ := hkey bs hfr hhdr hbv
      ⟨fun ht => let ⟨hcc, hdl, e, hder⟩ := h1 ht; ⟨hcc, hdl, .Err e, hder, fun _ h => by cases h⟩,
       h2⟩)) ?_
  intro res ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h3, h4, fun bs hfr hhdr hbv =>
    let ⟨he, hp⟩ := h5 bs hfr hhdr hbv
    ⟨fun ht => (he ht).1, hp⟩⟩

end LegacyBlobLoadSuperKey

section PerbootDBDefault
open Aeneas Aeneas.Std Result keystore2
open keystore2.std.sync.poison.rwlock
open Keystore2Verify Keystore2Verify.DatabasePerboot
open database.perboot

/-- Previous statement of `PerbootDB::default_spec` derived from the strengthened spec. -/
theorem perboot_db_default_spec_prev
    (task : RwLock (Option (alloc.sync.Arc async_task.AsyncTask)) →
      Option (alloc.sync.Arc async_task.AsyncTask))
    (tokens : RwLock TokenSet → TokenSet) (elems : TokenSet → List AuthTokenEntryWrap)
    (hrw : ExternalsMore.RwLockDefaultSpec task tokens elems)
    (hseed : ExternalsMore.HasherSeeded) :
    PerbootDB.Insts.CoreDefaultDefault.default ⦃ (result : PerbootDB) =>
      ∃ rl, result = { auth_tokens := rl } ∧ elems (tokens rl) = [] ⦄ :=
  WP.spec_mono (PerbootDB.Insts.CoreDefaultDefault.default_spec task tokens elems hrw hseed)
    fun _ ⟨rl, h1, h2, _, _⟩ => ⟨rl, h1, h2⟩

/-- Previous statement of `PerbootDB::new_spec` derived from the strengthened spec. -/
theorem perboot_db_new_spec_prev
    (task : RwLock (Option (alloc.sync.Arc async_task.AsyncTask)) →
      Option (alloc.sync.Arc async_task.AsyncTask))
    (tokens : RwLock TokenSet → TokenSet) (elems : TokenSet → List AuthTokenEntryWrap)
    (hrw : ExternalsMore.RwLockDefaultSpec task tokens elems)
    (hseed : ExternalsMore.HasherSeeded) :
    PerbootDB.new ⦃ (result : PerbootDB) =>
      ∃ rl, result = { auth_tokens := rl } ∧ elems (tokens rl) = [] ⦄ :=
  WP.spec_mono (PerbootDB.new_spec task tokens elems hrw hseed)
    fun _ ⟨rl, h1, h2, _, _⟩ => ⟨rl, h1, h2⟩

end PerbootDBDefault

section EnforcementsDefaults
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Enforcements
open std.sync.poison
open enforcements

/-- Previous statement of `TokenReceiverMap::default_spec` derived from the strengthened spec. -/
theorem token_receiver_map_default_spec_prev
    (ents : ChallengeMap → List (utils.Challenge × TokenReceiver))
    (hnew : Globals.HashMapNewEmptySpec utils.Challenge TokenReceiver ents)
    (hseed : ExternalsMore.HasherSeeded)
    (held : mutex.Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (hheld : ExternalsMore.MutexNewSpec (ChallengeMap × Std.U8) held) :
    TokenReceiverMap.Insts.CoreDefaultDefault.default ⦃ (result : TokenReceiverMap) =>
      ∃ m, result = { map_and_cleanup_counter := m } ∧
        ents (held m).1 = [] ∧ (held m).2 = 26#u8 ⦄ :=
  WP.spec_mono
    (TokenReceiverMap.Insts.CoreDefaultDefault.default_spec ents hnew hseed held hheld)
    fun _ ⟨m, h1, h2, h3, _⟩ => ⟨m, h1, h2, h3⟩

/-- Previous statement of `Enforcements::default_spec` derived from the strengthened spec. -/
theorem enforcements_default_spec_prev
    (unlocked : mutex.Mutex UserSet → UserSet) (users : UserSet → List utils.AndroidUserId)
    (store : mutex.Mutex ExternalsMore.AtomStoreMap → ExternalsMore.AtomStoreMap)
    (storeEnts : ExternalsMore.AtomStoreMap →
      List (android_security_metrics.aidl.android.security.metrics.AtomID.AtomID ×
        ExternalsMore.AtomCountMap))
    (hmutex : ExternalsMore.MutexDefaultSpec unlocked users store storeEnts)
    (task : rwlock.RwLock (Option (alloc.sync.Arc async_task.AsyncTask)) →
      Option (alloc.sync.Arc async_task.AsyncTask))
    (tokens : rwlock.RwLock ExternalsMore.AuthTokenSet → ExternalsMore.AuthTokenSet)
    (tokenElems : ExternalsMore.AuthTokenSet → List database.perboot.AuthTokenEntryWrap)
    (hrw : ExternalsMore.RwLockDefaultSpec task tokens tokenElems)
    (ents : ChallengeMap → List (utils.Challenge × TokenReceiver))
    (hnew : Globals.HashMapNewEmptySpec utils.Challenge TokenReceiver ents)
    (held : mutex.Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (hheld : ExternalsMore.MutexNewSpec (ChallengeMap × Std.U8) held)
    (target : alloc.sync.Arc (mutex.Mutex (Option ByteReceiver)) →
      mutex.Mutex (Option ByteReceiver))
    (slot : mutex.Mutex (Option ByteReceiver) → Option ByteReceiver)
    (harc : ExternalsMore.ArcDefaultSpec target slot)
    (hseed : ExternalsMore.HasherSeeded) :
    Enforcements.Insts.CoreDefaultDefault.default ⦃ (result : Enforcements) =>
      ∃ m rl m2 a,
        result = { device_unlocked_set := m, lock_state_task := rl,
                   op_auth_map := { map_and_cleanup_counter := m2 },
                   confirmation_token_receiver := a } ∧
        users (unlocked m) = [] ∧ task rl = none ∧ ents (held m2).1 = [] ∧
        (held m2).2 = 26#u8 ∧ slot (target a) = none ⦄ :=
  WP.spec_mono
    (Enforcements.Insts.CoreDefaultDefault.default_spec unlocked users store storeEnts hmutex
      task tokens tokenElems hrw ents hnew held hheld target slot harc hseed)
    fun _ ⟨m, rl, m2, a, h1, h2, _, h3, _, _, h4, h5, _, h6, _⟩ =>
      ⟨m, rl, m2, a, h1, h2, h3, h4, h5, h6⟩

end EnforcementsDefaults

section MetricsStoreDefault
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.MetricsStore
open keystore2.std.sync.poison.mutex

/-- Previous statement of `MetricsStore::default_spec` derived from the strengthened spec. -/
theorem metrics_store_default_spec_prev
    (users : Mutex ExternalsMore.UserIdSet → ExternalsMore.UserIdSet)
    (userElems : ExternalsMore.UserIdSet → List utils.AndroidUserId)
    (held : Mutex AtomStore → AtomStore) (ents : AtomStore → List (Std.I32 × AtomMap))
    (hheld : ExternalsMore.MutexDefaultSpec users userElems held ents)
    (hseed : ExternalsMore.HasherSeeded) :
    metrics_store.MetricsStore.Insts.CoreDefaultDefault.default
      ⦃ (result : metrics_store.MetricsStore) =>
        ∃ m, result = { metrics_store := m } ∧ ents (held m) = [] ⦄ :=
  WP.spec_mono
    (metrics_store.MetricsStore.Insts.CoreDefaultDefault.default_spec users userElems held ents
      hheld hseed)
    fun _ ⟨m, h1, h2, _⟩ => ⟨m, h1, h2⟩

end MetricsStoreDefault

section ErrorIntoBinder
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Error
open alloc.ffi.c_str (CString)
open core.ffi.c_str (CStr)

/-- Previous statement of `error::into_binder_spec` derived from the strengthened spec. -/
theorem error_into_binder_spec_prev (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (code : binder.Status → Std.I32)
    (sBytes : CString → List Std.U8) (cBytes : CStr → List Std.U8)
    (hser : AnyhowErrorToSerializedErrorContract walks root)
    (hder : CStringAsDerefSpec) (hnew : ExternalsMore.StatusServiceSpecificSpec code)
    (e : anyhow.Error) (hdrop : OwnedErrorDropReturns e)
    (hw : walks e) (_hnz : wireCode (root e) ≠ 0#i32)
    (h_cstring : error.anyhow_error_to_cstring e ⦃ fun _ => True ⦄)
    (hcd : ∀ msg, error.anyhow_error_to_cstring e = ok (some msg) →
      CStringDerefSpec sBytes cBytes) :
    error.into_binder e ⦃ (result : binder.Status) =>
      code result = wireCode (root e) ∧
      (error.anyhow_error_to_cstring e = ok none →
        binder.Status.new_service_specific_error (wireCode (root e)) none = ok result) ∧
      (∀ msg, error.anyhow_error_to_cstring e = ok (some msg) →
        ∃ m, binder.Status.new_service_specific_error (wireCode (root e)) (some m) = ok result ∧
          cBytes m = sBytes msg) ⦄ :=
  error.into_binder_spec walks root code sBytes cBytes hser hder hnew e hdrop hw h_cstring hcd

end ErrorIntoBinder

section DatabaseKeystoreDbPragma
open Aeneas Aeneas.Std Result keystore2 keystore2.database.KeystoreDB
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open rusqlite.types.from_sql renaming FromSql → FromSqlTrait

/-- Previous statement of `keystore2.database.KeystoreDB.pragma_spec` (with the `PragmaRead`
allowlist hypotheses `names`, `hread`, `hpn`), derived directly from the widened statement without
unfolding `KeystoreDB::pragma`. -/
theorem pragma_spec_prev (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) {T : Type} (inst : FromSqlTrait T) (names : List String)
    (self : database.KeystoreDB) («name» : Str) (pname : String) (sv : Str)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (_hread : PragmaRead inst names) (_hpn : pname ∈ names)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec) (hsd : ExternalsMore.StringDerefSpec)
    (hfmt : AllocFmtFormatSpec)
    (hnm : ExternalsMore.utf8Bytes pname = «name».val)
    (hsv : sv.val = ExternalsMore.utf8Bytes (pragmaSql pname))
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock self.conn)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteCtxSpec walksSql rootSql root T)
    (hfound : foundU self.conn sv ≠ none)
    (hrow : ∀ row, foundU self.conn sv = some (.row row) →
      pragma.closure.Insts.CoreOpsFunctionFnOnceTupleShared0RowResultTError.call_once inst ()
        row ⦃ (r : core.result.Result T rusqlite.error.Error) =>
          ∀ x, r = .Err x → walksSql x ⦄)
    (hnorow : foundU self.conn sv = some .noRow → walksSql noRows)
    (hfail : ∀ x, foundU self.conn sv = some (.failed x) → walksSql x) :
    pragma inst self «name» ⦃
        ((res : core.result.Result T anyhow.Error), (db1 : database.KeystoreDB)) =>
      db1 = self ∧
      match res with
      | .Ok v => ∃ row, foundU self.conn sv = some (.row row) ∧
          pragma.closure.Insts.CoreOpsFunctionFnOnceTupleShared0RowResultTError.call_once inst ()
            row = ok (.Ok v)
      | .Err e =>
          (∃ row x, foundU self.conn sv = some (.row row) ∧
            pragma.closure.Insts.CoreOpsFunctionFnOnceTupleShared0RowResultTError.call_once inst ()
              row = ok (.Err x) ∧
            root e = rootSql x) ∨
          (foundU self.conn sv = some .noRow ∧ root e = ErrRoot.other) ∨
          (∃ x, foundU self.conn sv = some (.failed x) ∧ root e = rootSql x) ⦄ :=
  pragma_spec rootSql root inst self «name» pname sv stock foundS foundU noRows
    hto hpush hsd hfmt hnm hsv hq hconn walksSql hctx hfound hrow hnorow hfail

end DatabaseKeystoreDbPragma

section DateTimeMillis
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Database
open std.time

/-- Previous statement of `DateTime::now_spec` derived from the strengthened spec. -/
theorem date_time_now_spec_prev (nanos : SystemTime → Int) (dnanos : core.time.Duration → Nat)
    (t : SystemTime) (hnow : SystemTime.now = ok t)
    (hep : UnixEpochSpec nanos) (hds : DurationSinceSpec nanos dnanos)
    (hms : 0 ≤ nanos t → DurationAsMillisSpec dnanos)
    (hc : 0 ≤ nanos t → I64TryFromU128Spec)
    (_hmsfit : 0 ≤ nanos t → Std.I64.max < nanos t / 1000000 →
      nanos t / 1000000 ≤ Std.U128.max) :
    database.DateTime.now
      ⦃ (result : core.result.Result database.DateTime database.DateTimeError) =>
      match result with
      | .Ok v => 0 ≤ nanos t ∧ nanos t / 1000000 ≤ Std.I64.max ∧ v.val = nanos t / 1000000
      | .Err e =>
          (nanos t < 0 ∧ ∃ ep e', SystemTime.UNIX_EPOCH = ok ep ∧
            SystemTime.duration_since t ep = ok (.Err e') ∧ e = .SystemTimeError e') ∨
          (0 ≤ nanos t ∧ Std.I64.max < nanos t / 1000000 ∧
            ∃ e', e = .TypeConversion e') ⦄ :=
  database.DateTime.now_spec nanos dnanos t hnow hep hds hms hc

/-- Previous statement of `DateTime::try_from_spec` derived from the strengthened spec. -/
theorem date_time_try_from_spec_prev (t : SystemTime) (nanos : SystemTime → Int)
    (dnanos : core.time.Duration → Nat) (hep : UnixEpochSpec nanos)
    (hds : DurationSinceSpec nanos dnanos)
    (hms : 0 ≤ nanos t → DurationAsMillisSpec dnanos)
    (hc : 0 ≤ nanos t → I64TryFromU128Spec)
    (_hmsfit : 0 ≤ nanos t → Std.I64.max < nanos t / 1000000 →
      nanos t / 1000000 ≤ Std.U128.max) :
    database.DateTime.Insts.CoreConvertTryFromSystemTimeDateTimeError.try_from t
      ⦃ (result : core.result.Result database.DateTime database.DateTimeError) =>
        match result with
        | .Ok v => 0 ≤ nanos t ∧ nanos t / 1000000 ≤ Std.I64.max ∧ v.val = nanos t / 1000000
        | .Err e =>
            (nanos t < 0 ∧ ∃ ep e', SystemTime.UNIX_EPOCH = ok ep ∧
              SystemTime.duration_since t ep = ok (.Err e') ∧ e = .SystemTimeError e') ∨
            (0 ≤ nanos t ∧ Std.I64.max < nanos t / 1000000 ∧
              ∃ e', e = .TypeConversion e') ⦄ :=
  database.DateTime.Insts.CoreConvertTryFromSystemTimeDateTimeError.try_from_spec
    t nanos dnanos hep hds hms hc

end DateTimeMillis

section MetricsStoreRoundLatency
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.MetricsStore

/-- Previous statement of `metrics_store::round_latency_spec` derived from the strengthened spec. -/
theorem metrics_store_round_latency_spec_prev (latency : core.time.Duration)
    (millis : core.time.Duration → Nat)
    (hms : DurationAsMillisSpec millis) (_hmsfit : millis latency ≤ Std.U128.max)
    (hil : 100 < min (millis latency) (2 ^ 31 - 1) → U32Ilog10Spec)
    (hpow : 100 < min (millis latency) (2 ^ 31 - 1) → U32PowSpec) :
    metrics_store.round_latency latency ⦃ (result : Std.I32) =>
      result.val = (roundLatencyNat (millis latency) : Int) ⦄ :=
  metrics_store.round_latency_spec latency millis hms hil hpow

end MetricsStoreRoundLatency

end Keystore2Verify.Compat.PreviousStatements
