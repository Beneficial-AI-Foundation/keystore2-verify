import Keystore2Verify.Proofs.MetricsStore.Default
import Keystore2Verify.Proofs.MetricsStore.GetAtoms
import Keystore2Verify.Proofs.MetricsStore.InsertAtom
import Keystore2Verify.Proofs.MetricsStore.ProcessSecurityLevel
import Keystore2Verify.Proofs.MetricsStore.ComputePaddingModeBitmap
import Keystore2Verify.Proofs.MetricsStore.ComputeDigestBitmap
import Keystore2Verify.Proofs.MetricsStore.ComputeBlockModeBitmap
import Keystore2Verify.Proofs.MetricsStore.ComputePurposeBitmap
import Keystore2Verify.Proofs.MetricsStore.RoundLogarithmic
import Keystore2Verify.Proofs.MetricsStore.RoundLatency
import Keystore2Verify.Proofs.MetricsStore.UpdateKeystoreCrashSysprop

namespace keystore2.metrics_store.MetricsStore.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.MetricsStore
open keystore2.std.sync.poison.mutex

recall default_spec
    (users : Mutex ExternalsMore.UserIdSet → ExternalsMore.UserIdSet)
    (userElems : ExternalsMore.UserIdSet → List utils.AndroidUserId)
    (held : Mutex AtomStore → AtomStore) (ents : AtomStore → List (Std.I32 × AtomMap))
    (hheld : ExternalsMore.MutexDefaultSpec users userElems held ents)
    (hseed : ExternalsMore.HasherSeeded) :
    default ⦃ (result : metrics_store.MetricsStore) =>
      ∃ m, result = { metrics_store := m } ∧ ents (held m) = [] ⦄

end keystore2.metrics_store.MetricsStore.Insts.CoreDefaultDefault

namespace keystore2.metrics_store.MetricsStore
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.MetricsStore
open android_security_metrics.aidl.android.security.metrics
open std.sync.poison std.sync.poison.mutex
open MutexGuard.Insts.CoreOpsDerefDeref renaming deref → guardDeref
open rustutils.android.system_properties renaming read → readProperty

recall get_atoms_spec (root : anyhow.Error → ErrRoot) (drops : watchdog_rs.WatchPoint → Prop)
    (stat : Storage.Storage → Option (Std.I32 × Std.I32))
    (entries : AtomMap → List (AtomPayload × Std.I32))
    (seqOf : AtomIter → List (AtomPayload × Std.I32))
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h_storage_watch : atom_id = 10103#i32 →
      watchdog_helper.watchdog.watch (toStr "MetricsStore::get_atoms calling pull_storage_stats")
        ⦃ (w : Option watchdog_rs.WatchPoint) => DatabaseKeystoreDb.WatchDropReturns drops w ⦄)
    (h_storage : ∀ w, atom_id = 10103#i32 →
      watchdog_helper.watchdog.watch
          (toStr "MetricsStore::get_atoms calling pull_storage_stats") = ok w →
      PullStorageStatsContract stat ∧ pull_storage_stats ⦃ fun _ => True ⦄)
    (h_keys_watch : atom_id = 10248#i32 →
      watchdog_helper.watchdog.watch (toStr "MetricsStore::get_atoms calling pull_keys_per_uid")
        ⦃ (w : Option watchdog_rs.WatchPoint) => DatabaseKeystoreDb.WatchDropReturns drops w ⦄)
    (h_keys : ∀ w, atom_id = 10248#i32 →
      watchdog_helper.watchdog.watch
          (toStr "MetricsStore::get_atoms calling pull_keys_per_uid") = ok w →
      (∃ (q : KeysPerUidQuery) (stock sqlOwn : rusqlite.Connection → Prop)
          (intact : database.KeystoreDB → Prop)
          (keyEntries : rusqlite.Connection → KeyEntryDomains),
        PullKeysPerUidContract q stock sqlOwn intact keyEntries) ∧
      pull_keys_per_uid ⦃ fun _ => True ⦄)
    (h_crash_watch : atom_id = 10125#i32 →
      watchdog_helper.watchdog.watch
        (toStr "MetricsStore::get_atoms calling read_keystore_crash_count")
        ⦃ (w : Option watchdog_rs.WatchPoint) => DatabaseKeystoreDb.WatchDropReturns drops w ⦄)
    (h_crash : ∀ w, atom_id = 10125#i32 →
      watchdog_helper.watchdog.watch
          (toStr "MetricsStore::get_atoms calling read_keystore_crash_count") = ok w →
      ReadKeystoreCrashCountContract root ∧
        readProperty KEYSTORE_CRASH_COUNT_PROPERTY ⦃ fun _ => True ⦄)
    (h_crash_count : ∀ (t : String) (c : Int), atom_id = 10125#i32 →
      readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok (some t)) → parseI32 t = some c →
      KeystoreAtomDefaultSpec)
    (h_crash_unset : atom_id = 10125#i32 →
      readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok none) →
      AnyhowFormatErrSpec root ∧ AnyhowMustUseSpec ∧
        anyhow.__private.format_err () ⦃ fun _ => True ⦄)
    (h_lock : atom_id.val ∈ storedAtomIds → ∃ g, Mutex.lock self.metrics_store = ok (.Ok g))
    (h_get : ∀ g, atom_id.val ∈ storedAtomIds → Mutex.lock self.metrics_store = ok (.Ok g) →
      guardDeref g ⦃ (hm : AtomStore) => getAtom hm atom_id ⦃ fun _ => True ⦄ ⦄)
    (h_map_or : atom_id.val ∈ storedAtomIds → OptionMapOrSpec)
    (h_inner : ∀ g hm inner, atom_id.val ∈ storedAtomIds →
      Mutex.lock self.metrics_store = ok (.Ok g) → guardDeref g = ok hm →
      getAtom hm atom_id = ok (some inner) →
      HashMapIterSpec entries seqOf ∧ IteratorMapSpec ∧ MapNextSpec seqOf ∧
        (∀ it, std.collections.hash.map.HashMap.iter inner = ok it → seqOf it ≠ [] →
          AtomPayloadCloneSpec) ∧
        (entries inner).length ≤ Std.Usize.max)
    (h_unrecognized : atom_id.val ∉ computedAtomIds ++ storedAtomIds →
      AllocFmtFormatSpec ∧ AnyhowErrorMsgStringSpec root) :
    get_atoms self atom_id
      ⦃ (result : core.result.Result (alloc.vec.Vec Atom) anyhow.Error) =>
      (atom_id = 10103#i32 → pull_storage_stats = ok result ∧
        ∃ v, result = .Ok v ∧ v.val = storageAtoms stat) ∧
      (atom_id = 10248#i32 → pull_keys_per_uid = ok result ∧
        ∀ q stock sqlOwn intact keyEntries,
          PullKeysPerUidContract q stock sqlOwn intact keyEntries →
          ∃ v, result = .Ok v ∧ List.Forall₂ KeysPerUidAtomOf (keysPerUidRowsOf q.outcome) v.val) ∧
      (∀ (t : String) (c : Int), atom_id = 10125#i32 →
        readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok (some t)) → parseI32 t = some c →
        ∃ (v : alloc.vec.Vec Atom) (n : Std.I32), result = .Ok v ∧ n.val = c ∧
          v.val = [{ payload := (KeystoreAtomPayload.KeystoreAtomPayload.CrashStats
            ({ count_of_crash_events := n } : CrashStats.CrashStats)), count := 0#i32 }]) ∧
      (atom_id = 10125#i32 → readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok none) →
        ∃ e, result = .Err e ∧ root e = ErrRoot.other) ∧
      (∀ x, atom_id = 10125#i32 → readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Err x) →
        ∃ e, result = .Err e ∧ root e = ErrRoot.other) ∧
      (∀ (t : String), atom_id = 10125#i32 →
        readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok (some t)) → parseI32 t = none →
        ∃ e, result = .Err e ∧ root e = ErrRoot.other) ∧
      (∀ g hm, atom_id.val ∈ storedAtomIds → Mutex.lock self.metrics_store = ok (.Ok g) →
        guardDeref g = ok hm → getAtom hm atom_id = ok none →
        ∃ v, result = .Ok v ∧ v.val = []) ∧
      (∀ g hm inner, atom_id.val ∈ storedAtomIds →
        Mutex.lock self.metrics_store = ok (.Ok g) → guardDeref g = ok hm →
        getAtom hm atom_id = ok (some inner) →
        ∃ v, result = .Ok v ∧
          v.val = (entries inner).map (fun pc => ({ payload := pc.1, count := pc.2 } : Atom))) ∧
      (atom_id.val ∉ computedAtomIds ++ storedAtomIds →
        ∃ e, result = .Err e ∧ root e = ErrRoot.other) ⦄

end keystore2.metrics_store.MetricsStore

namespace keystore2.metrics_store.MetricsStore.get_atoms.closure.Insts.CoreOpsFunctionFnOnceTupleShared0HashMapKeystoreAtomPayloadI32RandomStateGlobalResultVecKeystoreAtomError
open Aeneas Aeneas.Std Result
open Keystore2Verify.MetricsStore

recall call_once_spec
    (entries : AtomMap → List (AtomPayload × Std.I32))
    (seqOf : AtomIter → List (AtomPayload × Std.I32))
    (hit : HashMapIterSpec entries seqOf) (hmap : IteratorMapSpec) (hnext : MapNextSpec seqOf)
    (atom_count_map : AtomMap)
    (hcl : ∀ it, std.collections.hash.map.HashMap.iter atom_count_map = ok it →
      seqOf it ≠ [] → AtomPayloadCloneSpec)
    (hlen : (entries atom_count_map).length ≤ Std.Usize.max) :
    call_once () atom_count_map
      ⦃ (result : core.result.Result (alloc.vec.Vec Atom) anyhow.Error) =>
      ∃ v, result = .Ok v ∧
        v.val = (entries atom_count_map).map
          (fun pc => ({ payload := pc.1, count := pc.2 } : Atom)) ⦄

end keystore2.metrics_store.MetricsStore.get_atoms.closure.Insts.CoreOpsFunctionFnOnceTupleShared0HashMapKeystoreAtomPayloadI32RandomStateGlobalResultVecKeystoreAtomError

namespace keystore2.metrics_store.MetricsStore
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.MetricsStore
open android_security_metrics.aidl.android.security.metrics
open std.collections.hash.map
open std.sync.poison.mutex
open MutexGuard.Insts.CoreOpsDerefDerefMut renaming deref_mut → guardDerefMut
open std.hash.random.RandomState.Insts renaming
  CoreHashBuildHasherDefaultHasher → buildHasher, CoreDefaultDefault → randomStateDefault
open EntryAKVGlobal renaming or_default → entryOrDefault
open HashMapKVSGlobal.Insts renaming CoreDefaultDefault → hashMapDefault
open AtomID.AtomID.Insts renaming CoreCmpEq → atomIdEq, CoreHashHash → atomIdHash
open KeystoreAtomPayload.KeystoreAtomPayload.Insts renaming
  CoreCmpEq → payloadEq, CoreHashHash → payloadHash

recall insert_atom_spec (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (atom : AtomPayload)
    (h_lock : ∃ g, Mutex.lock self.metrics_store = ok (.Ok g))
    (h_path : ∀ g, Mutex.lock self.metrics_store = ok (.Ok g) →
      guardDerefMut g ⦃ (hm, dmb) =>
      HashMap.entry atomIdEq atomIdHash buildHasher hm atom_id ⦃ (e, eb) =>
      entryOrDefault (hashMapDefault AtomPayload Std.I32 randomStateDefault) e ⦃ (m, odb) =>
      HashMap.len m ⦃ (i : Std.Usize) =>
        (i.val < 250 →
          HashMap.entry payloadEq payloadHash buildHasher m atom ⦃ (e1, _e1b) =>
          Entry.or_insert e1 0#i32 ⦃ (c, _cb) => c.val < 2 ^ 31 - 1 ⦄ ⦄) ∧
        (250 ≤ i.val →
          HashMap.entry payloadEq payloadHash buildHasher m atom ⦃ (e0, _e0b) =>
            ∃ v, e0 = Entry.Vacant v ⦄ ∧
          guardDerefMut (dmb (eb (odb m))) ⦃ (hm2, _dmb2) =>
          AtomID.AtomID.KEYSTORE2_ATOM_WITH_OVERFLOW ⦃ (ai : Std.I32) =>
          HashMap.entry atomIdEq atomIdHash buildHasher hm2 ai ⦃ (e2, _eb2) =>
          entryOrDefault (hashMapDefault AtomPayload Std.I32 randomStateDefault) e2
            ⦃ (m2, _odb2) =>
          HashMap.len m2 ⦃ (i1 : Std.Usize) =>
            (i1.val < 250 →
              HashMap.entry payloadEq payloadHash buildHasher m2
                (KeystoreAtomPayload.KeystoreAtomPayload.Keystore2AtomWithOverflow
                  { atom_id := atom_id }) ⦃ (e3, _e3b) =>
              Entry.or_insert e3 0#i32 ⦃ (c, _cb) => c.val < 2 ^ 31 - 1 ⦄ ⦄) ∧
            (250 ≤ i1.val →
              HashMap.entry payloadEq payloadHash buildHasher m2
                (KeystoreAtomPayload.KeystoreAtomPayload.Keystore2AtomWithOverflow
                  { atom_id := atom_id }) ⦃ (e4, _e4b) => ∃ v, e4 = Entry.Vacant v ⦄ ∧
              ExternalsMore.LogCallReturnsSpec (toStr "keystore2::metrics_store")
                log.Level.Error) ⦄ ⦄ ⦄ ⦄ ⦄) ⦄ ⦄ ⦄ ⦄) :
    insert_atom self atom_id atom ⦃ (result : Unit) =>
      result = () ⦄

end keystore2.metrics_store.MetricsStore

namespace keystore2.metrics_store
open Aeneas Aeneas.Std Result
open Keystore2Verify.MetricsStore

recall compute_padding_mode_bitmap_spec (padding_mode_bitmap padding_mode : Std.I32) :
    compute_padding_mode_bitmap padding_mode_bitmap padding_mode ⦃ (result : Std.I32) =>
      (∀ k, paddingBitPos padding_mode.val = some k →
        result.bv = padding_mode_bitmap.bv ||| (1#32 <<< k)) ∧
      (paddingBitPos padding_mode.val = none → result = padding_mode_bitmap) ⦄

recall compute_digest_bitmap_spec (digest_bitmap digest : Std.I32) :
    compute_digest_bitmap digest_bitmap digest ⦃ (result : Std.I32) =>
      (∀ k, digestBitPos digest.val = some k →
        result.bv = digest_bitmap.bv ||| (1#32 <<< k)) ∧
      (digestBitPos digest.val = none → result = digest_bitmap) ⦄

recall compute_block_mode_bitmap_spec (block_mode_bitmap block_mode : Std.I32) :
    compute_block_mode_bitmap block_mode_bitmap block_mode ⦃ (result : Std.I32) =>
      (∀ k, blockModeBitPos block_mode.val = some k →
        result.bv = block_mode_bitmap.bv ||| (1#32 <<< k)) ∧
      (blockModeBitPos block_mode.val = none → result = block_mode_bitmap) ⦄

recall compute_purpose_bitmap_spec (purpose_bitmap purpose : Std.I32) :
    compute_purpose_bitmap purpose_bitmap purpose ⦃ (result : Std.I32) =>
      (∀ k, purposeBitPos purpose.val = some k →
        result.bv = purpose_bitmap.bv ||| (1#32 <<< k)) ∧
      (purposeBitPos purpose.val = none → result = purpose_bitmap) ⦄

recall round_logarithmic_spec (val : Std.U64) (buckets_per_decade : Std.U32)
    (min_step no_round_threshold : Std.U64)
    (h_ilog10 : no_round_threshold.val < val.val → U64Ilog10Spec)
    (h_pow : no_round_threshold.val < val.val → U64PowSpec)
    (h_val : no_round_threshold.val < val.val → val.val < 10 ^ 19)
    (h_buckets : no_round_threshold.val < val.val → 0 < buckets_per_decade.val)
    (h_step : no_round_threshold.val < val.val →
      0 < roundLogStep val.val buckets_per_decade.val min_step.val)
    (h_sum : no_round_threshold.val < val.val →
      val.val + roundLogStep val.val buckets_per_decade.val min_step.val / 2 < 2 ^ 64) :
    round_logarithmic val buckets_per_decade min_step no_round_threshold
      ⦃ (result : Std.I64) =>
      (val.val ≤ no_round_threshold.val → result.val =
        if val.val ≤ 2 ^ 63 - 1 then (val.val : Int) else (val.val : Int) - 2 ^ 64) ∧
      (no_round_threshold.val < val.val → result.val =
        (min (roundLogRounded val.val buckets_per_decade.val min_step.val)
          (2 ^ 63 - 1) : Nat)) ⦄

recall round_latency_spec (latency : core.time.Duration) (millis : core.time.Duration → Nat)
    (hms : DurationAsMillisSpec millis) (hmsfit : millis latency ≤ Std.U128.max)
    (hil : 100 < min (millis latency) (2 ^ 31 - 1) → U32Ilog10Spec)
    (hpow : 100 < min (millis latency) (2 ^ 31 - 1) → U32PowSpec) :
    round_latency latency ⦃ (result : Std.I32) =>
      result.val = (roundLatencyNat (millis latency) : Int) ⦄

end keystore2.metrics_store

namespace keystore2.metrics_store
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.MetricsStore
open rustutils.android.system_properties renaming
  read → readProperty, write → writeProperty, PropertyWatcherError → PropWatchErr

recall update_keystore_crash_sysprop_spec (root : anyhow.Error → ErrRoot)
    (hrc : ReadKeystoreCrashCountContract root)
    (h_read : readProperty KEYSTORE_CRASH_COUNT_PROPERTY ⦃ fun _ => True ⦄)
    (h_next : ∀ (p : Option String) (o : Option Std.I32),
      readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok p) →
      crashCountOf p = some (o.map (·.val)) → crashCountNext o ⦃ fun _ => True ⦄)
    (h_text : ∀ (p : Option String) (o : Option Std.I32) (n : Std.I32),
      readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok p) →
      crashCountOf p = some (o.map (·.val)) → crashCountNext o = ok n →
      ExternalsMore.ToStringSpec ∧ ExternalsMore.StringDerefSpec)
    (h_write : ∀ (p : Option String) (o : Option Std.I32) (n : Std.I32),
      readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok p) →
      crashCountOf p = some (o.map (·.val)) → crashCountNext o = ok n →
      ∀ s1 : Str, s1.val = ExternalsMore.utf8Bytes (ExternalsMore.decimal n.val) →
        writeProperty KEYSTORE_CRASH_COUNT_PROPERTY s1 ⦃ fun _ => True ⦄)
    (h_warn : (∃ x, readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Err x)) ∨
      (∃ (p : Option String), readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok p) ∧
        crashCountOf p = none) →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::metrics_store") log.Level.Warn)
    (h_error : (∃ (p : Option String) (o : Option Std.I32) (n : Std.I32) (s1 : Str)
        (e : PropWatchErr),
        readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok p) ∧
        crashCountOf p = some (o.map (·.val)) ∧ crashCountNext o = ok n ∧
        s1.val = ExternalsMore.utf8Bytes (ExternalsMore.decimal n.val) ∧
        writeProperty KEYSTORE_CRASH_COUNT_PROPERTY s1 = ok (.Err e)) →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::metrics_store") log.Level.Error) :
    update_keystore_crash_sysprop ⦃ (result : Unit) =>
      result = () ⦄

end keystore2.metrics_store

namespace Keystore2Verify.MetricsStore
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

section GetAtoms
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open android_security_metrics.aidl.android.security.metrics
open std.collections.hash.map
open std.sync.poison std.sync.poison.mutex
open MutexGuard.Insts.CoreOpsDerefDeref renaming deref → guardDeref
open KeystoreAtom.KeystoreAtom.Insts.CoreDefaultDefault renaming default → atomDefault
open std.hash.random.RandomState.Insts renaming
  CoreHashBuildHasherDefaultHasher → buildHasher
open AtomID.AtomID.Insts renaming CoreCmpEq → atomIdEq, CoreHashHash → atomIdHash

recall MetricsStore_get_atoms_storage_stats_fail
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id = 10103#i32)
    (hw : ∃ w, watchdog_helper.watchdog.watch
      (toStr "MetricsStore::get_atoms calling pull_storage_stats") = ok w)
    (x : Error)
    (hpull : metrics_store.pull_storage_stats = fail x) :
    metrics_store.MetricsStore.get_atoms self atom_id = fail x

recall MetricsStore_get_atoms_storage_stats_watch_fail
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id = 10103#i32) (x : Error)
    (hw : watchdog_helper.watchdog.watch
      (toStr "MetricsStore::get_atoms calling pull_storage_stats") = fail x) :
    metrics_store.MetricsStore.get_atoms self atom_id = fail x

recall MetricsStore_get_atoms_keys_per_uid_ok
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id = 10248#i32) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch
      (toStr "MetricsStore::get_atoms calling pull_keys_per_uid") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : DatabaseKeystoreDb.WatchDropReturns drops w)
    (q : KeysPerUidQuery) (stock sqlOwn : rusqlite.Connection → Prop)
    (intact : database.KeystoreDB → Prop) (keyEntries : rusqlite.Connection → KeyEntryDomains)
    (hpc : PullKeysPerUidContract q stock sqlOwn intact keyEntries)
    (r : core.result.Result (alloc.vec.Vec Atom) anyhow.Error)
    (hpull : metrics_store.pull_keys_per_uid = ok r) :
    metrics_store.MetricsStore.get_atoms self atom_id
      ⦃ (result : core.result.Result (alloc.vec.Vec Atom) anyhow.Error) =>
      ∃ v, result = ROk v ∧
        keysPerUidCallbackCell q.key = some q.cell ∧
        List.Forall₂ KeysPerUidAtomOf (keysPerUidRowsOf q.outcome) v.val ∧
        (∀ row ∈ keysPerUidRowsOf q.outcome, 5 < row.2.val) ∧
        (∀ e, q.outcome = .Err e → v.val = []) ∧
        (∀ queried, q.outcome = .Ok queried → q.supported stock sqlOwn intact →
          ObservedUidRows (keyEntries q.db.conn) q.selected queried.val) ⦄

recall MetricsStore_get_atoms_keys_per_uid_fail
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id = 10248#i32)
    (hw : ∃ w, watchdog_helper.watchdog.watch
      (toStr "MetricsStore::get_atoms calling pull_keys_per_uid") = ok w)
    (x : Error)
    (hpull : metrics_store.pull_keys_per_uid = fail x) :
    metrics_store.MetricsStore.get_atoms self atom_id = fail x

recall MetricsStore_get_atoms_keys_per_uid_watch_fail
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id = 10248#i32) (x : Error)
    (hw : watchdog_helper.watchdog.watch
      (toStr "MetricsStore::get_atoms calling pull_keys_per_uid") = fail x) :
    metrics_store.MetricsStore.get_atoms self atom_id = fail x

recall MetricsStore_get_atoms_crash_stats_watch_fail
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id = 10125#i32) (x : Error)
    (hw : watchdog_helper.watchdog.watch
      (toStr "MetricsStore::get_atoms calling read_keystore_crash_count") = fail x) :
    metrics_store.MetricsStore.get_atoms self atom_id = fail x

recall MetricsStore_get_atoms_poisoned
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id.val ∈ storedAtomIds)
    (p : PoisonError (MutexGuard AtomStore))
    (hlock : Mutex.lock self.metrics_store = ok (RErr p)) :
    metrics_store.MetricsStore.get_atoms self atom_id = fail Error.panic

end GetAtoms

section InsertAtom
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open android_security_metrics.aidl.android.security.metrics
open std.collections.hash.map
open std.sync.poison std.sync.poison.mutex
open MutexGuard.Insts.CoreOpsDerefDerefMut renaming deref_mut → guardDerefMut
open std.hash.random.RandomState.Insts renaming
  CoreHashBuildHasherDefaultHasher → buildHasher, CoreDefaultDefault → randomStateDefault
open EntryAKVGlobal renaming or_default → entryOrDefault
open HashMapKVSGlobal.Insts renaming CoreDefaultDefault → hashMapDefault
open AtomID.AtomID.Insts renaming CoreCmpEq → atomIdEq, CoreHashHash → atomIdHash
open KeystoreAtomPayload.KeystoreAtomPayload.Insts renaming
  CoreCmpEq → payloadEq, CoreHashHash → payloadHash

recall insert_atom_poisoned
    (self : metrics_store.MetricsStore) (atom_id : Std.I32) (atom : AtomPayload)
    (p : PoisonError (MutexGuard AtomStore))
    (hlock : Mutex.lock self.metrics_store = ok (RErr p)) :
    metrics_store.MetricsStore.insert_atom self atom_id atom = fail Error.panic

recall insert_atom_count_overflow
    (self : metrics_store.MetricsStore) (atom_id : Std.I32) (atom : AtomPayload)
    (g : MutexGuard AtomStore) (hm : AtomStore) (dmb : AtomStore → MutexGuard AtomStore)
    (e : Entry Std.I32 AtomMap alloc.alloc.Global)
    (eb : Entry Std.I32 AtomMap alloc.alloc.Global → AtomStore)
    (m : AtomMap) (odb : AtomMap → Entry Std.I32 AtomMap alloc.alloc.Global) (i : Std.Usize)
    (hlock : Mutex.lock self.metrics_store = ok (ROk g))
    (hdm : guardDerefMut g = ok (hm, dmb))
    (hent : HashMap.entry atomIdEq atomIdHash buildHasher hm atom_id = ok (e, eb))
    (hod : entryOrDefault (hashMapDefault AtomPayload Std.I32 randomStateDefault) e = ok (m, odb))
    (hlen : HashMap.len m = ok i)
    (e1 : Entry AtomPayload Std.I32 alloc.alloc.Global)
    (e1b : Entry AtomPayload Std.I32 alloc.alloc.Global → AtomMap)
    (c : Std.I32) (cb : Std.I32 → Entry AtomPayload Std.I32 alloc.alloc.Global)
    (hi : i.val < 250)
    (hent2 : HashMap.entry payloadEq payloadHash buildHasher m atom = ok (e1, e1b))
    (hins : Entry.or_insert e1 0#i32 = ok (c, cb))
    (hc : c.val = 2 ^ 31 - 1) :
    metrics_store.MetricsStore.insert_atom self atom_id atom = fail Error.integerOverflow

recall insert_atom_overflow_count_overflow
    (self : metrics_store.MetricsStore) (atom_id : Std.I32) (atom : AtomPayload)
    (g : MutexGuard AtomStore) (hm : AtomStore) (dmb : AtomStore → MutexGuard AtomStore)
    (e : Entry Std.I32 AtomMap alloc.alloc.Global)
    (eb : Entry Std.I32 AtomMap alloc.alloc.Global → AtomStore)
    (m : AtomMap) (odb : AtomMap → Entry Std.I32 AtomMap alloc.alloc.Global) (i : Std.Usize)
    (hlock : Mutex.lock self.metrics_store = ok (ROk g))
    (hdm : guardDerefMut g = ok (hm, dmb))
    (hent : HashMap.entry atomIdEq atomIdHash buildHasher hm atom_id = ok (e, eb))
    (hod : entryOrDefault (hashMapDefault AtomPayload Std.I32 randomStateDefault) e = ok (m, odb))
    (hlen : HashMap.len m = ok i)
    (hi : 250 ≤ i.val)
    (v : VacantEntry AtomPayload Std.I32 alloc.alloc.Global)
    (vb : Entry AtomPayload Std.I32 alloc.alloc.Global → AtomMap)
    (hnew : HashMap.entry payloadEq payloadHash buildHasher m atom = ok (Entry.Vacant v, vb))
    (hm2 : AtomStore) (dmb2 : AtomStore → MutexGuard AtomStore) (ai : Std.I32)
    (e2 : Entry Std.I32 AtomMap alloc.alloc.Global)
    (eb2 : Entry Std.I32 AtomMap alloc.alloc.Global → AtomStore)
    (m2 : AtomMap) (odb2 : AtomMap → Entry Std.I32 AtomMap alloc.alloc.Global)
    (i1 : Std.Usize)
    (hdm2 : guardDerefMut (dmb (eb (odb m))) = ok (hm2, dmb2))
    (hai : AtomID.AtomID.KEYSTORE2_ATOM_WITH_OVERFLOW = ok ai)
    (he2 : HashMap.entry atomIdEq atomIdHash buildHasher hm2 ai = ok (e2, eb2))
    (hod2 : entryOrDefault (hashMapDefault AtomPayload Std.I32 randomStateDefault) e2 =
      ok (m2, odb2))
    (hlen2 : HashMap.len m2 = ok i1)
    (hi1 : i1.val < 250)
    (e3 : Entry AtomPayload Std.I32 alloc.alloc.Global)
    (e3b : Entry AtomPayload Std.I32 alloc.alloc.Global → AtomMap)
    (c : Std.I32) (cb : Std.I32 → Entry AtomPayload Std.I32 alloc.alloc.Global)
    (hent3 : HashMap.entry payloadEq payloadHash buildHasher m2
      (KeystoreAtomPayload.KeystoreAtomPayload.Keystore2AtomWithOverflow { atom_id := atom_id }) =
        ok (e3, e3b))
    (hins : Entry.or_insert e3 0#i32 = ok (c, cb))
    (hc : c.val = 2 ^ 31 - 1) :
    metrics_store.MetricsStore.insert_atom self atom_id atom = fail Error.integerOverflow

recall insert_atom_full_overflow_existing_ok
    (self : metrics_store.MetricsStore) (atom_id : Std.I32) (atom : AtomPayload)
    (g : MutexGuard AtomStore) (hm : AtomStore) (dmb : AtomStore → MutexGuard AtomStore)
    (e : Entry Std.I32 AtomMap alloc.alloc.Global)
    (eb : Entry Std.I32 AtomMap alloc.alloc.Global → AtomStore)
    (m : AtomMap) (odb : AtomMap → Entry Std.I32 AtomMap alloc.alloc.Global) (i : Std.Usize)
    (hlock : Mutex.lock self.metrics_store = ok (ROk g))
    (hdm : guardDerefMut g = ok (hm, dmb))
    (hent : HashMap.entry atomIdEq atomIdHash buildHasher hm atom_id = ok (e, eb))
    (hod : entryOrDefault (hashMapDefault AtomPayload Std.I32 randomStateDefault) e = ok (m, odb))
    (hlen : HashMap.len m = ok i)
    (hi : 250 ≤ i.val)
    (v : VacantEntry AtomPayload Std.I32 alloc.alloc.Global)
    (vb : Entry AtomPayload Std.I32 alloc.alloc.Global → AtomMap)
    (hnew : HashMap.entry payloadEq payloadHash buildHasher m atom = ok (Entry.Vacant v, vb))
    (hm2 : AtomStore) (dmb2 : AtomStore → MutexGuard AtomStore) (ai : Std.I32)
    (e2 : Entry Std.I32 AtomMap alloc.alloc.Global)
    (eb2 : Entry Std.I32 AtomMap alloc.alloc.Global → AtomStore)
    (m2 : AtomMap) (odb2 : AtomMap → Entry Std.I32 AtomMap alloc.alloc.Global)
    (i1 : Std.Usize)
    (hdm2 : guardDerefMut (dmb (eb (odb m))) = ok (hm2, dmb2))
    (hai : AtomID.AtomID.KEYSTORE2_ATOM_WITH_OVERFLOW = ok ai)
    (he2 : HashMap.entry atomIdEq atomIdHash buildHasher hm2 ai = ok (e2, eb2))
    (hod2 : entryOrDefault (hashMapDefault AtomPayload Std.I32 randomStateDefault) e2 =
      ok (m2, odb2))
    (hlen2 : HashMap.len m2 = ok i1)
    (hi1 : 250 ≤ i1.val)
    (o2 : OccupiedEntry AtomPayload Std.I32 alloc.alloc.Global)
    (e3b : Entry AtomPayload Std.I32 alloc.alloc.Global → AtomMap)
    (hent3 : HashMap.entry payloadEq payloadHash buildHasher m2
      (KeystoreAtomPayload.KeystoreAtomPayload.Keystore2AtomWithOverflow { atom_id := atom_id }) =
        ok (Entry.Occupied o2, e3b))
    (c : Std.I32) (cb : Std.I32 → Entry AtomPayload Std.I32 alloc.alloc.Global)
    (hins : Entry.or_insert (Entry.Occupied o2) 0#i32 = ok (c, cb))
    (hc : c.val < 2 ^ 31 - 1) :
    metrics_store.MetricsStore.insert_atom self atom_id atom ⦃ (result : Unit) =>
      result = () ⦄

recall insert_atom_full_overflow_existing_count_overflow
    (self : metrics_store.MetricsStore) (atom_id : Std.I32) (atom : AtomPayload)
    (g : MutexGuard AtomStore) (hm : AtomStore) (dmb : AtomStore → MutexGuard AtomStore)
    (e : Entry Std.I32 AtomMap alloc.alloc.Global)
    (eb : Entry Std.I32 AtomMap alloc.alloc.Global → AtomStore)
    (m : AtomMap) (odb : AtomMap → Entry Std.I32 AtomMap alloc.alloc.Global) (i : Std.Usize)
    (hlock : Mutex.lock self.metrics_store = ok (ROk g))
    (hdm : guardDerefMut g = ok (hm, dmb))
    (hent : HashMap.entry atomIdEq atomIdHash buildHasher hm atom_id = ok (e, eb))
    (hod : entryOrDefault (hashMapDefault AtomPayload Std.I32 randomStateDefault) e = ok (m, odb))
    (hlen : HashMap.len m = ok i)
    (hi : 250 ≤ i.val)
    (v : VacantEntry AtomPayload Std.I32 alloc.alloc.Global)
    (vb : Entry AtomPayload Std.I32 alloc.alloc.Global → AtomMap)
    (hnew : HashMap.entry payloadEq payloadHash buildHasher m atom = ok (Entry.Vacant v, vb))
    (hm2 : AtomStore) (dmb2 : AtomStore → MutexGuard AtomStore) (ai : Std.I32)
    (e2 : Entry Std.I32 AtomMap alloc.alloc.Global)
    (eb2 : Entry Std.I32 AtomMap alloc.alloc.Global → AtomStore)
    (m2 : AtomMap) (odb2 : AtomMap → Entry Std.I32 AtomMap alloc.alloc.Global)
    (i1 : Std.Usize)
    (hdm2 : guardDerefMut (dmb (eb (odb m))) = ok (hm2, dmb2))
    (hai : AtomID.AtomID.KEYSTORE2_ATOM_WITH_OVERFLOW = ok ai)
    (he2 : HashMap.entry atomIdEq atomIdHash buildHasher hm2 ai = ok (e2, eb2))
    (hod2 : entryOrDefault (hashMapDefault AtomPayload Std.I32 randomStateDefault) e2 =
      ok (m2, odb2))
    (hlen2 : HashMap.len m2 = ok i1)
    (hi1 : 250 ≤ i1.val)
    (o2 : OccupiedEntry AtomPayload Std.I32 alloc.alloc.Global)
    (e3b : Entry AtomPayload Std.I32 alloc.alloc.Global → AtomMap)
    (hent3 : HashMap.entry payloadEq payloadHash buildHasher m2
      (KeystoreAtomPayload.KeystoreAtomPayload.Keystore2AtomWithOverflow { atom_id := atom_id }) =
        ok (Entry.Occupied o2, e3b))
    (c : Std.I32) (cb : Std.I32 → Entry AtomPayload Std.I32 alloc.alloc.Global)
    (hins : Entry.or_insert (Entry.Occupied o2) 0#i32 = ok (c, cb))
    (hc : c.val = 2 ^ 31 - 1) :
    metrics_store.MetricsStore.insert_atom self atom_id atom = fail Error.integerOverflow

recall insert_atom_full_existing_ok
    (self : metrics_store.MetricsStore) (atom_id : Std.I32) (atom : AtomPayload)
    (g : MutexGuard AtomStore) (hm : AtomStore) (dmb : AtomStore → MutexGuard AtomStore)
    (e : Entry Std.I32 AtomMap alloc.alloc.Global)
    (eb : Entry Std.I32 AtomMap alloc.alloc.Global → AtomStore)
    (m : AtomMap) (odb : AtomMap → Entry Std.I32 AtomMap alloc.alloc.Global) (i : Std.Usize)
    (hlock : Mutex.lock self.metrics_store = ok (ROk g))
    (hdm : guardDerefMut g = ok (hm, dmb))
    (hent : HashMap.entry atomIdEq atomIdHash buildHasher hm atom_id = ok (e, eb))
    (hod : entryOrDefault (hashMapDefault AtomPayload Std.I32 randomStateDefault) e = ok (m, odb))
    (hlen : HashMap.len m = ok i)
    (hi : 250 ≤ i.val)
    (o : OccupiedEntry AtomPayload Std.I32 alloc.alloc.Global)
    (e1b : Entry AtomPayload Std.I32 alloc.alloc.Global → AtomMap)
    (hent2 : HashMap.entry payloadEq payloadHash buildHasher m atom = ok (Entry.Occupied o, e1b))
    (c : Std.I32) (cb : Std.I32 → Entry AtomPayload Std.I32 alloc.alloc.Global)
    (hins : Entry.or_insert (Entry.Occupied o) 0#i32 = ok (c, cb))
    (hc : c.val < 2 ^ 31 - 1) :
    metrics_store.MetricsStore.insert_atom self atom_id atom ⦃ (result : Unit) =>
      result = () ⦄

recall insert_atom_full_existing_count_overflow
    (self : metrics_store.MetricsStore) (atom_id : Std.I32) (atom : AtomPayload)
    (g : MutexGuard AtomStore) (hm : AtomStore) (dmb : AtomStore → MutexGuard AtomStore)
    (e : Entry Std.I32 AtomMap alloc.alloc.Global)
    (eb : Entry Std.I32 AtomMap alloc.alloc.Global → AtomStore)
    (m : AtomMap) (odb : AtomMap → Entry Std.I32 AtomMap alloc.alloc.Global) (i : Std.Usize)
    (hlock : Mutex.lock self.metrics_store = ok (ROk g))
    (hdm : guardDerefMut g = ok (hm, dmb))
    (hent : HashMap.entry atomIdEq atomIdHash buildHasher hm atom_id = ok (e, eb))
    (hod : entryOrDefault (hashMapDefault AtomPayload Std.I32 randomStateDefault) e = ok (m, odb))
    (hlen : HashMap.len m = ok i)
    (hi : 250 ≤ i.val)
    (o : OccupiedEntry AtomPayload Std.I32 alloc.alloc.Global)
    (e1b : Entry AtomPayload Std.I32 alloc.alloc.Global → AtomMap)
    (hent2 : HashMap.entry payloadEq payloadHash buildHasher m atom = ok (Entry.Occupied o, e1b))
    (c : Std.I32) (cb : Std.I32 → Entry AtomPayload Std.I32 alloc.alloc.Global)
    (hins : Entry.or_insert (Entry.Occupied o) 0#i32 = ok (c, cb))
    (hc : c.val = 2 ^ 31 - 1) :
    metrics_store.MetricsStore.insert_atom self atom_id atom = fail Error.integerOverflow

end InsertAtom

section ProcessSecurityLevel
open android_security_metrics.aidl.android.security.metrics.SecurityLevel.SecurityLevel

recall process_security_level_cases (sec_level : Std.I32) :
    metrics_store.process_security_level sec_level =
      if sec_level.val = 0 then SECURITY_LEVEL_SOFTWARE
      else if sec_level.val = 1 then SECURITY_LEVEL_TRUSTED_ENVIRONMENT
      else if sec_level.val = 2 then SECURITY_LEVEL_STRONGBOX
      else if sec_level.val = 100 then SECURITY_LEVEL_KEYSTORE
      else SECURITY_LEVEL_UNSPECIFIED

end ProcessSecurityLevel

section RoundLogarithmic

recall round_logarithmic_zero_buckets (hil : U64Ilog10Spec) (hpow : U64PowSpec)
    (val : Std.U64) (buckets_per_decade : Std.U32) (min_step no_round_threshold : Std.U64)
    (hgt : no_round_threshold.val < val.val) (hval : val.val < 10 ^ 19)
    (hb : buckets_per_decade.val = 0) :
    metrics_store.round_logarithmic val buckets_per_decade min_step no_round_threshold =
      fail Error.divisionByZero

recall round_logarithmic_zero_step (hil : U64Ilog10Spec) (hpow : U64PowSpec)
    (val : Std.U64) (buckets_per_decade : Std.U32) (min_step no_round_threshold : Std.U64)
    (hgt : no_round_threshold.val < val.val) (hval : val.val < 10 ^ 19)
    (hb : 0 < buckets_per_decade.val)
    (hstep : roundLogStep val.val buckets_per_decade.val min_step.val = 0) :
    metrics_store.round_logarithmic val buckets_per_decade min_step no_round_threshold =
      fail Error.divisionByZero

recall round_logarithmic_sum_overflow (hil : U64Ilog10Spec) (hpow : U64PowSpec)
    (val : Std.U64) (buckets_per_decade : Std.U32) (min_step no_round_threshold : Std.U64)
    (hgt : no_round_threshold.val < val.val) (hval : val.val < 10 ^ 19)
    (hb : 0 < buckets_per_decade.val)
    (hstep : 0 < roundLogStep val.val buckets_per_decade.val min_step.val)
    (hsum : 2 ^ 64 ≤ val.val + roundLogStep val.val buckets_per_decade.val min_step.val / 2) :
    metrics_store.round_logarithmic val buckets_per_decade min_step no_round_threshold =
      fail Error.integerOverflow

recall round_logarithmic_high_bucket (hil : U64Ilog10Spec) (hpow : U64PowSpec)
    (val : Std.U64) (buckets_per_decade : Std.U32) (min_step no_round_threshold : Std.U64)
    (hgt : no_round_threshold.val < val.val) (hval : 10 ^ 19 ≤ val.val)
    (hb : 0 < buckets_per_decade.val) :
    metrics_store.round_logarithmic val buckets_per_decade min_step no_round_threshold
      ⦃ (result : Std.I64) =>
      result.val = (min (roundLogRounded val.val buckets_per_decade.val min_step.val)
        (2 ^ 63 - 1) : Nat) ∧
      (buckets_per_decade.val = 10 → min_step.val = 1 → result.val = 2 ^ 63 - 1) ⦄

end RoundLogarithmic

section UpdateKeystoreCrashSysprop
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open rustutils.android.system_properties renaming
  read → readProperty, write → writeProperty, PropertyWatcherError → PropWatchErr

recall update_keystore_crash_sysprop_overflow (root : anyhow.Error → ErrRoot)
    (hrc : ReadKeystoreCrashCountContract root) (t : String)
    (hread : readProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY = ok (ROk (some t)))
    (hc : parseI32 t = some (2 ^ 31 - 1)) :
    metrics_store.update_keystore_crash_sysprop = fail Error.integerOverflow

end UpdateKeystoreCrashSysprop

end Keystore2Verify.MetricsStore
