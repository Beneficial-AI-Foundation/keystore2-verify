import Keystore2Verify.Specs.Defs.MetricsStore
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorems for `keystore2::metrics_store::MetricsStore::get_atoms`

`get_atoms` returns the atom objects of one atom number. The atoms for storage stats, keys
per uid and crash stats are computed when `get_atoms` is called; the other eleven atom
numbers are read from the store, where each object is stored with its count. Any other
atom number is an error.

Source: "keystore2/src/metrics_store.rs"
-/

/-! `get_atoms` computes three atoms when it is called (storage stats, keys per uid, crash stats)
and reads eleven from the stored map. For the three computed atoms the Rust source arms a watch
point with `wd::watch` and keeps it (`_wp`) to the end of the arm; the translation discards it at
once. Dropping a watch point disarms it, which locks the state of the watchdog and panics when that
lock is poisoned (keystore2/watchdog/src/lib.rs:42-45, 325-331). The model runs no destructor
(idealisation I1) and the watch helpers are opaque (idealisation I8), so a statement about a
returning path takes the outcome `w` of `watch` and the premise that the drop of `w` returns
(`WatchDropReturns`) as hypotheses; the disarm itself is not represented. No statement assumes
that `watch` returns. -/

namespace keystore2.metrics_store.MetricsStore
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.MetricsStore
open android_security_metrics.aidl.android.security.metrics
open std.sync.poison std.sync.poison.mutex
open MutexGuard.Insts.CoreOpsDerefDeref renaming deref → guardDeref
open rustutils.android.system_properties renaming read → readProperty

private lemma iterToList_atom_map
    (seqOf : AtomIter → List (AtomPayload × Std.I32))
    (hnext : MapNextSpec seqOf)
    (hcl : AtomPayloadCloneSpec)
    (xs : List (AtomPayload × Std.I32)) :
    ∀ (it : AtomIter) (acc : List Atom),
      seqOf it = xs →
      alloc.vec.FromIteratorVec.iterToList
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV
            AtomPayload Std.I32)
          metrics_store.MetricsStore.get_atoms.closure.closure.Insts.CoreOpsFunctionFnMutTuplePairShared0KeystoreAtomPayloadShared1I32KeystoreAtom)
        ⟨it, ()⟩ acc =
      ok (acc.reverse ++ xs.map (fun pc => ({ payload := pc.1, count := pc.2 } : Atom))) := by
  induction xs with
  | nil =>
    intro it acc hseq
    obtain ⟨it', hnext_eq, _⟩ := (hnext it).1 hseq
    rw [alloc.vec.FromIteratorVec.iterToList]
    rw [show (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV
          AtomPayload Std.I32)
        metrics_store.MetricsStore.get_atoms.closure.closure.Insts.CoreOpsFunctionFnMutTuplePairShared0KeystoreAtomPayloadShared1I32KeystoreAtom).next
        ⟨it, ()⟩ = ok (none, ⟨it', ()⟩) from hnext_eq]
    simp
  | cons p rest ih =>
    intro it acc hseq
    rcases p with ⟨payload, count⟩
    have hcm :
        metrics_store.MetricsStore.get_atoms.closure.closure.Insts.CoreOpsFunctionFnMutTuplePairShared0KeystoreAtomPayloadShared1I32KeystoreAtom.call_mut
          () (payload, count) = ok ({ payload := payload, count := count }, ()) := by
      change (do
        let kap ← android_security_metrics.aidl.android.security.metrics.KeystoreAtomPayload.KeystoreAtomPayload.Insts.CoreCloneClone.clone payload
        ok (({ payload := kap, count } : Atom), ())) = _
      simp [hcl payload]
    obtain ⟨it', hnext_eq, hseq'⟩ :=
      (hnext it).2.1 (payload, count) rest { payload := payload, count := count } hseq hcm
    rw [alloc.vec.FromIteratorVec.iterToList]
    rw [show (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV
          AtomPayload Std.I32)
        metrics_store.MetricsStore.get_atoms.closure.closure.Insts.CoreOpsFunctionFnMutTuplePairShared0KeystoreAtomPayloadShared1I32KeystoreAtom).next
        ⟨it, ()⟩ = ok (some { payload := payload, count := count }, ⟨it', ()⟩) from hnext_eq]
    simp only [bind_ok]
    change alloc.vec.FromIteratorVec.iterToList _
      ({ iter := it', f := () } : core.iter.adapters.map.Map AtomIter Unit)
      ({ payload := payload, count := count } :: acc) = _
    rw [ih it' ({ payload := payload, count := count } :: acc) hseq']
    simp [List.reverse_cons, List.append_assoc]

private lemma call_once_helper
    (entries : AtomMap → List (AtomPayload × Std.I32))
    (seqOf : AtomIter → List (AtomPayload × Std.I32))
    (hit : HashMapIterSpec entries seqOf) (hmap : IteratorMapSpec) (hnext : MapNextSpec seqOf)
    (atom_count_map : AtomMap)
    (hcl : ∀ it, std.collections.hash.map.HashMap.iter atom_count_map = ok it →
      seqOf it ≠ [] → AtomPayloadCloneSpec)
    (hlen : (entries atom_count_map).length ≤ Std.Usize.max) :
    metrics_store.MetricsStore.get_atoms.closure.Insts.CoreOpsFunctionFnOnceTupleShared0HashMapKeystoreAtomPayloadI32RandomStateGlobalResultVecKeystoreAtomError.call_once
      () atom_count_map
      ⦃ (result : core.result.Result (alloc.vec.Vec Atom) anyhow.Error) =>
      ∃ v, result = .Ok v ∧
        v.val = (entries atom_count_map).map
          (fun pc => ({ payload := pc.1, count := pc.2 } : Atom)) ⦄ := by
  obtain ⟨it, hit_eq, hseq⟩ := hit atom_count_map
  have hmap_eq := hmap it
  have hlist :
      alloc.vec.FromIteratorVec.iterToList
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV
            AtomPayload Std.I32)
          metrics_store.MetricsStore.get_atoms.closure.closure.Insts.CoreOpsFunctionFnMutTuplePairShared0KeystoreAtomPayloadShared1I32KeystoreAtom)
        ⟨it, ()⟩ [] =
      ok ((entries atom_count_map).map (fun pc => ({ payload := pc.1, count := pc.2 } : Atom))) := by
    cases hxs : entries atom_count_map with
    | nil =>
      have hseq0 : seqOf it = [] := by rw [hseq, hxs]
      obtain ⟨it', hnext_eq, _⟩ := (hnext it).1 hseq0
      rw [alloc.vec.FromIteratorVec.iterToList]
      rw [show (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (std.collections.hash.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV
            AtomPayload Std.I32)
          metrics_store.MetricsStore.get_atoms.closure.closure.Insts.CoreOpsFunctionFnMutTuplePairShared0KeystoreAtomPayloadShared1I32KeystoreAtom).next
          ⟨it, ()⟩ = ok (none, ⟨it', ()⟩) from hnext_eq]
      simp
    | cons p rest =>
      have hne : seqOf it ≠ [] := by rw [hseq, hxs]; simp
      have hcl' : AtomPayloadCloneSpec := hcl it hit_eq hne
      simpa using iterToList_atom_map seqOf hnext hcl' (p :: rest) it [] (by rw [hseq, hxs])
  have hlen' :
      ((entries atom_count_map).map (fun pc => ({ payload := pc.1, count := pc.2 } : Atom))).length ≤
        Std.Usize.max := by
    simpa using hlen
  unfold metrics_store.MetricsStore.get_atoms.closure.Insts.CoreOpsFunctionFnOnceTupleShared0HashMapKeystoreAtomPayloadI32RandomStateGlobalResultVecKeystoreAtomError.call_once
  unfold core.iter.traits.iterator.Iterator.collect.default
  unfold core.iter.traits.collect.FromIteratorVec alloc.vec.FromIteratorVec.from_iter
  simp only [hit_eq, bind_ok, hmap_eq,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    hlist, hlen', ↓reduceDIte]
  refine Keystore2Verify.SpecStyle.spec_of_ok rfl ⟨_, rfl, by simp⟩

private lemma get_atoms_stored_arm
    (entries : AtomMap → List (AtomPayload × Std.I32))
    (seqOf : AtomIter → List (AtomPayload × Std.I32))
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h_stored : StoredAtomsContract entries seqOf self atom_id) :
    (do
      let r ← std.sync.poison.mutex.Mutex.lock self.metrics_store
      let metrics_store_guard ←
        core.result.Result.unwrap (std.sync.poison.PoisonError.Insts.CoreFmtDebug
          (std.sync.poison.mutex.MutexGuard (std.collections.hash.map.HashMap
          android_security_metrics.aidl.android.security.metrics.AtomID.AtomID
          (std.collections.hash.map.HashMap
          android_security_metrics.aidl.android.security.metrics.KeystoreAtomPayload.KeystoreAtomPayload
          Std.I32 std.hash.random.RandomState alloc.alloc.Global)
          std.hash.random.RandomState alloc.alloc.Global))) r
      let hm ←
        std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDeref.deref
          metrics_store_guard
      let o ←
        std.collections.hash.map.HashMap.get
          android_security_metrics.aidl.android.security.metrics.AtomID.AtomID.Insts.CoreCmpEq
          android_security_metrics.aidl.android.security.metrics.AtomID.AtomID.Insts.CoreHashHash
          std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
          (core.borrow.Borrow.Blanket
          android_security_metrics.aidl.android.security.metrics.AtomID.AtomID)
          android_security_metrics.aidl.android.security.metrics.AtomID.AtomID.Insts.CoreHashHash
          android_security_metrics.aidl.android.security.metrics.AtomID.AtomID.Insts.CoreCmpEq
          hm atom_id
      core.option.Option.map_or
        metrics_store.MetricsStore.get_atoms.closure.Insts.CoreOpsFunctionFnOnceTupleShared0HashMapKeystoreAtomPayloadI32RandomStateGlobalResultVecKeystoreAtomError
        o (core.result.Result.Ok (alloc.vec.Vec.new
        android_security_metrics.aidl.android.security.metrics.KeystoreAtom.KeystoreAtom))
        ())
      ⦃ (result : core.result.Result (alloc.vec.Vec Atom) anyhow.Error) =>
      StoredAtomsOutcome entries self atom_id result ⦄ := by
  obtain ⟨⟨g, hlock⟩, hderef_all, hmapor, hinner_all⟩ := h_stored
  obtain ⟨hm, hderef, hget_spec⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp (hderef_all g hlock)
  obtain ⟨o, hget, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hget_spec
  simp only [hlock, bind_ok, core.result.Result.unwrap, hderef, hget]
  cases o with
  | none =>
    have hmo := hmapor.1 ExternalsMore.DropSafe.captureless
      (core.result.Result.Ok (alloc.vec.Vec.new Atom)) ()
    simp only [hmo]
    refine Keystore2Verify.SpecStyle.spec_of_ok rfl ⟨?_, ?_⟩
    · intro g' hm' hlock' hderef' _
      exact ⟨alloc.vec.Vec.new Atom, rfl, rfl⟩
    · intro g' hm' inner hlock' hderef' hget'
      have hg : g = g' := by rw [hlock] at hlock'; simpa using hlock'
      subst hg
      have hhm : hm = hm' := by rw [hderef] at hderef'; simpa using hderef'
      subst hhm
      rw [hget] at hget'; simp at hget'
  | some inner =>
    have hmo := hmapor.2 ExternalsMore.DropSafe.keystoreAtoms inner (alloc.vec.Vec.new Atom) ()
    simp only [hmo]
    obtain ⟨hit, hmap, hnext, hcl, hlen⟩ := hinner_all g hm inner hlock hderef hget
    obtain ⟨res, hco, v, hres, hv⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (call_once_helper entries seqOf hit hmap hnext inner hcl hlen)
    refine Keystore2Verify.SpecStyle.spec_of_ok hco ⟨?_, ?_⟩
    · intro g' hm' hlock' hderef' hget'
      have hg : g = g' := by rw [hlock] at hlock'; simpa using hlock'
      subst hg
      have hhm : hm = hm' := by rw [hderef] at hderef'; simpa using hderef'
      subst hhm
      rw [hget] at hget'; simp at hget'
    · intro g' hm' inner' hlock' hderef' hget'
      have hg : g = g' := by rw [hlock] at hlock'; simpa using hlock'
      subst hg
      have hhm : hm = hm' := by rw [hderef] at hderef'; simpa using hderef'
      subst hhm
      have hi : inner = inner' := by rw [hget] at hget'; simpa using hget'
      subst hi
      exact ⟨v, hres, hv⟩

/-- **Spec theorem for `keystore2::metrics_store::{keystore2::metrics_store::MetricsStore}::get_atoms`**

boundary(rustutils::android::system_properties::read): for the atom number 10125, the statement
pins the property that is read and the outcome of the read; the property store is ambient state.
dropped effect: for the three computed atom numbers the watch point is disarmed when it drops at
the end of the arm; the model does not represent the disarm (idealisation I1).
conditional: `get_atoms` returns on every path that does not panic, and the result depends on the
atom number `atom_id`.
For 10103 (`STORAGE_STATS`), the result is that of `pull_storage_stats`: `Ok v`, where `v` has, in
the order of the storage types that the pull reads, one `StorageStats` atom with the count 0 for
each read that succeeded (`storageAtoms stat`): its storage type is the type that was read, and its
size and unused size are the two sizes that the read returned (`stat t = some (size, unused)`); a
failed read is skipped. In the Rust source this path bypasses the metrics-store mutex; it still
calls `wd::watch`, which locks the state of the watchdog when it registers the watch point and
again when the point drops.
For 10248 (`KEYS_PER_UID`), the result is that of `pull_keys_per_uid`, returned as it is. For each
observation `q` of the query of the pull for which the contract `PullKeysPerUidContract` holds, the
result is `Ok v`, where `v` has one `KeysPerUid` atom with the count 0 for each row `(uid, count)`
of `q`, in the order of the rows, with `key_count` the count or `i32::MAX` when it does not fit
(`KeysPerUidAtomOf`); a failed query gives no rows. Which rows the query gives is the separate
statement `MetricsStore_get_atoms_keys_per_uid_ok`. In the Rust source this path bypasses the
metrics-store mutex; it still calls `wd::watch`, as for 10103.
For 10125 (`CRASH_STATS`): if the property `keystore.crash_count` holds a text `t` that
`str::parse::<i32>` reads as `c`, `get_atoms` returns one atom: the payload `CrashStats` with
`count_of_crash_events` equal to `c`, and the count 0. If the property is absent, `get_atoms`
returns an error built from a message (its text is not stated, idealisation I6). If the read fails,
`get_atoms` forwards with `?` (metrics_store.rs:145) the error of `read_keystore_crash_count`, which
adds its own context to the error of the read (metrics_store.rs:854); `get_atoms` adds none. If the
text is one that `str::parse::<i32>` rejects, `get_atoms` forwards the error of
`read_keystore_crash_count`, which converts the parse error (metrics_store.rs:852). In each of the
three error cases the statement gives only the class of the root cause, which is not a keystore2
error (`root e = ErrRoot.other`); it does not relate the returned error to the error of the read.
For one of the eleven stored atom numbers (`storedAtomIds`): if the store has no inner map for
`atom_id`, `get_atoms` returns the empty vector; if it has the inner map `inner`, `get_atoms`
returns one atom for each pair `(payload, count)` of `inner`, in the order of its iterator
(`entries`): the payload, cloned, with the count of the pair. In the Rust source this path only
reads the store.
For an atom number that is neither computed nor stored (`computedAtomIds`, `storedAtomIds`),
`get_atoms` returns an error built from a message, whose root cause is not a keystore2 error
(`root e = ErrRoot.other`). In the Rust source this path takes no lock. The text of the message
is not stated.
Hypotheses, each only for the atom numbers whose path calls the function: for the three computed
atom numbers, `watch` returns a watch point `w` whose drop returns (`WatchDropReturns`; when
`watch` fails, see `MetricsStore_get_atoms_storage_stats_watch_fail` and its siblings). Each pull
or read premise below holds only once `watch` has returned. `pull_storage_stats`,
`pull_keys_per_uid`, and `read_keystore_crash_count` are left opaque by extraction, so the
computed-atom results on arms 10103, 10248, and 10125 come from their respective contracts:
for 10103, the contract for opaque `pull_storage_stats` (`PullStorageStatsContract stat`) with the
observation `stat` of its reads, and that the pull returns
(`MetricsStore_get_atoms_storage_stats_fail`); for 10248, the contract for opaque
`pull_keys_per_uid` (`PullKeysPerUidContract`, bundled via `KeysPerUidPullReady`) at some
observation of its query, and that the pull returns (`MetricsStore_get_atoms_keys_per_uid_fail`);
for 10125, the contract for opaque `read_keystore_crash_count` (`ReadKeystoreCrashCountContract`)
and that the read returns; when the text reads as a number, the
assumption about `KeystoreAtom::default`; when the property is absent, the assumptions about
`format_err` (an error that it returns has the class `other`) and `must_use` (it returns its
argument), and that the call of `format_err` on the literal "Crash count property is not set"
(metrics_store.rs:152) returns (the translation erases its arguments). For the stored atom
numbers: `lock` returns a guard (a poison error panics, `MetricsStore_get_atoms_poisoned`), the
`deref` of the guard and `get` return, and the assumption about `Option::map_or`; when the store
has the inner map `inner`, the assumptions about `HashMap::iter`, `Iterator::map` and `Map::next`,
for the views `entries` and `seqOf`, the assumption about the clone of a payload only when the
iterator `it` of `inner` yields a pair (`seqOf it ≠ []`), and that the vector length fits in a
`usize`. For any other atom number: the assumptions about `format` and about `Error::msg` for a
`String`.
Intent: the caller `get_atoms` (metrics_store.rs:133-138, the computed atoms) and the code of
`pull_storage_stats` (metrics_store.rs:603-613: a failed read is logged and skipped; 616-629: one
read per storage type) and of the read (database.rs:1226, 1229-1238, 1290-1299: the result has the
storage type that was read); IKeystoreMetrics.aidl:27-38 (the pull returns an array of atoms).
Intent: the caller `get_atoms` (metrics_store.rs:143-151: one `CrashStats` atom with the count of
crash events, the other fields default) and the doc comment of `update_keystore_crash_sysprop`
(metrics_store.rs:813-815: the property counts the crashes since boot); the default of
`KeystoreAtom` (count 0).
Intent: the doc comment of `read_keystore_crash_count` and the caller `get_atoms`
(metrics_store.rs:144-153): an unset crash-count property is an error, not an empty list.
Intent: the caller `get_atoms` (metrics_store.rs:145, the `?` passes the error of the read on) and
`read_keystore_crash_count` (metrics_store.rs:854: a failed read is an error).
Intent: `read_keystore_crash_count` (metrics_store.rs:852: the parse error is returned) and the
caller `get_atoms` (metrics_store.rs:145, the `?` passes it on). -/
@[step]
theorem get_atoms_spec (root : anyhow.Error → ErrRoot) (drops : watchdog_rs.WatchPoint → Prop)
    (stat : Storage.Storage → Option (Std.I32 × Std.I32))
    (entries : AtomMap → List (AtomPayload × Std.I32))
    (seqOf : AtomIter → List (AtomPayload × Std.I32))
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h_storage : atom_id = 10103#i32 →
      ComputedAtomsContract drops (toStr "MetricsStore::get_atoms calling pull_storage_stats")
        (PullStorageStatsContract stat ∧ pull_storage_stats ⦃ fun _ => True ⦄))
    (h_keys : atom_id = 10248#i32 →
      ComputedAtomsContract drops (toStr "MetricsStore::get_atoms calling pull_keys_per_uid")
        KeysPerUidPullReady)
    (h_crash : atom_id = 10125#i32 →
      ComputedAtomsContract drops
        (toStr "MetricsStore::get_atoms calling read_keystore_crash_count")
        (ReadKeystoreCrashCountContract root ∧
          readProperty KEYSTORE_CRASH_COUNT_PROPERTY ⦃ fun _ => True ⦄))
    (h_crash_count : ∀ (t : String) (c : Int), atom_id = 10125#i32 →
      readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok (some t)) → parseI32 t = some c →
      KeystoreAtomDefaultSpec)
    (h_crash_unset : atom_id = 10125#i32 →
      readProperty KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok none) →
      AnyhowFormatErrSpec root ∧ AnyhowMustUseSpec ∧
        anyhow.__private.format_err () ⦃ fun _ => True ⦄)
    (h_stored : atom_id.val ∈ storedAtomIds → StoredAtomsContract entries seqOf self atom_id)
    (h_unrecognized : atom_id.val ∉ computedAtomIds ++ storedAtomIds →
      AllocFmtFormatSpec ∧ AnyhowErrorMsgStringSpec root) :
    get_atoms self atom_id
      ⦃ (result : core.result.Result (alloc.vec.Vec Atom) anyhow.Error) =>
      (atom_id = 10103#i32 → StorageAtomsOutcome stat result) ∧
      (atom_id = 10248#i32 → KeysPerUidAtomsOutcome result) ∧
      (atom_id = 10125#i32 → CrashAtomsOutcome root result) ∧
      (atom_id.val ∈ storedAtomIds → StoredAtomsOutcome entries self atom_id result) ∧
      (atom_id.val ∉ computedAtomIds ++ storedAtomIds →
        ∃ e, result = .Err e ∧ root e = ErrRoot.other) ⦄ := by
  unfold get_atoms
  split
  · -- 10103 (STORAGE_STATS)
    obtain ⟨hw_spec, hpull_fn⟩ := h_storage rfl
    obtain ⟨w, hw, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hw_spec
    obtain ⟨hcontract, hpull_spec⟩ := hpull_fn w hw
    obtain ⟨r, hpull, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hpull_spec
    obtain ⟨v, hr, hv⟩ := hcontract r hpull
    simp only [hw, bind_ok]
    refine Keystore2Verify.SpecStyle.spec_of_ok hpull ?_
    refine ⟨fun _ => ⟨hpull, v, hr, hv⟩, fun h => (by cases h), fun h => (by cases h),
      fun h => (by exfalso; revert h; decide), fun h => (by exfalso; apply h; decide)⟩
  · -- 10248 (KEYS_PER_UID)
    obtain ⟨hw_spec, hpull_fn⟩ := h_keys rfl
    obtain ⟨w, hw, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hw_spec
    obtain ⟨_, hpull_spec⟩ := hpull_fn w hw
    obtain ⟨r, hpull, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hpull_spec
    simp only [hw, bind_ok]
    refine Keystore2Verify.SpecStyle.spec_of_ok hpull ?_
    refine ⟨fun h => (by cases h), fun _ => ⟨hpull, fun q stock sqlOwn intact keyEntries hpc => ?_⟩,
      fun h => (by cases h), fun h => (by exfalso; revert h; decide),
      fun h => (by exfalso; apply h; decide)⟩
    obtain ⟨v, hr, _, _, _, hfa⟩ := hpc.2 r hpull
    exact ⟨v, hr, hfa⟩
  · -- 10125 (CRASH_STATS)
    obtain ⟨hw_spec, hread_fn⟩ := h_crash rfl
    obtain ⟨w, hw, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hw_spec
    obtain ⟨hcontract, hprop_spec⟩ := hread_fn w hw
    obtain ⟨x, hx, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hprop_spec
    obtain ⟨r, hr_eq, hr_prop⟩ := hcontract x hx
    simp only [hw, bind_ok, hr_eq]
    cases x with
    | Err e_read =>
      obtain ⟨e, hr, hroot⟩ := hr_prop
      subst hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      refine Keystore2Verify.SpecStyle.spec_of_ok (v := core.result.Result.Err e) (by simp)
        ⟨fun h => (by cases h), fun h => (by cases h), fun _ => ⟨?_, ?_, ?_, ?_⟩,
          fun h => (by exfalso; revert h; decide), fun h => (by exfalso; apply h; decide)⟩
      · intro t c hx'; rw [hx] at hx'; simp at hx'
      · intro hx'; rw [hx] at hx'; simp at hx'
      · intro _ _; exact ⟨e, rfl, hroot⟩
      · intro t hx' _; rw [hx] at hx'; simp at hx'
    | Ok p =>
      cases p with
      | none =>
        obtain ⟨o, hr, ho⟩ := hr_prop.1 none rfl
        have ho_none : o = none := by cases o <;> simp at ho ⊢
        subst hr; subst ho_none
        obtain ⟨hfmt, hmust, hfe_spec⟩ := h_crash_unset rfl hx
        obtain ⟨err, hfe, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hfe_spec
        have hroot := hfmt err hfe
        have hmu := hmust err
        have hfs : core.fmt.Arguments.from_str (toStr "Crash count property is not set") =
            ok (() : core.fmt.Arguments) := rfl
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        rw [hfs]; erw [Std.bind_ok]; rw [hfe]; erw [Std.bind_ok]; rw [hmu]; erw [Std.bind_ok]
        refine Keystore2Verify.SpecStyle.spec_of_ok rfl
          ⟨fun h => (by cases h), fun h => (by cases h), fun _ => ⟨?_, ?_, ?_, ?_⟩,
            fun h => (by exfalso; revert h; decide), fun h => (by exfalso; apply h; decide)⟩
        · intro t c hx'; rw [hx] at hx'; simp at hx'
        · intro _; exact ⟨err, rfl, hroot⟩
        · intro _ hx'; rw [hx] at hx'; simp at hx'
        · intro t hx' _; rw [hx] at hx'; simp at hx'
      | some t =>
        cases hp : parseI32 t with
        | none =>
          obtain ⟨e, hr, hroot⟩ := hr_prop.2 (by simp [crashCountOf, hp])
          subst hr
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          refine Keystore2Verify.SpecStyle.spec_of_ok (v := core.result.Result.Err e) (by simp)
            ⟨fun h => (by cases h), fun h => (by cases h), fun _ => ⟨?_, ?_, ?_, ?_⟩,
              fun h => (by exfalso; revert h; decide), fun h => (by exfalso; apply h; decide)⟩
          · intro t' c hx' hp'
            have ht : t = t' := by rw [hx] at hx'; simpa using hx'
            subst ht
            rw [hp] at hp'; simp at hp'
          · intro hx'; rw [hx] at hx'; simp at hx'
          · intro _ hx'; rw [hx] at hx'; simp at hx'
          · intro _ _ _; exact ⟨e, rfl, hroot⟩
        | some c =>
          obtain ⟨o, hr, ho⟩ := hr_prop.1 (some c) (by simp [crashCountOf, hp])
          cases o with
          | none => simp at ho
          | some n =>
            have hnc : n.val = c := by simpa using ho
            subst hr
            obtain ⟨ka, hka, hka_count⟩ := h_crash_count t c rfl hx hp
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hka, lift]
            refine Keystore2Verify.SpecStyle.spec_of_ok rfl
              ⟨fun h => (by cases h), fun h => (by cases h), fun _ => ⟨?_, ?_, ?_, ?_⟩,
                fun h => (by exfalso; revert h; decide), fun h => (by exfalso; apply h; decide)⟩
            · intro t' c' hx' hp'
              have ht : t = t' := by rw [hx] at hx'; simpa using hx'
              subst ht
              have hc : c = c' := by rw [hp] at hp'; simpa using hp'
              subst hc
              refine ⟨_, n, rfl, hnc, ?_⟩
              simp [alloc.slice.Slice.into_vec, Std.Array.to_slice, hka_count]; rfl
            · intro hx'; rw [hx] at hx'; simp at hx'
            · intro _ hx'; rw [hx] at hx'; simp at hx'
            · intro t' hx' hp'
              have ht : t = t' := by rw [hx] at hx'; simpa using hx'
              subst ht
              rw [hp] at hp'; simp at hp'
  all_goals
    try (
      obtain ⟨res, hres, hout⟩ :=
        Keystore2Verify.SpecStyle.spec_iff_ok.mp (get_atoms_stored_arm entries seqOf self _ (h_stored (by decide)))
      refine Keystore2Verify.SpecStyle.spec_of_ok hres
        ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
          fun _ => hout, fun h => (by exfalso; apply h; decide)⟩)
  -- Unrecognized atom_id
  rename_i hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14
  have hnotmem : atom_id.val ∉ computedAtomIds ++ storedAtomIds := by
    simp only [computedAtomIds, storedAtomIds, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, not_or]
    refine ⟨⟨fun h => hn1 (IScalar.val_eq_imp atom_id 10103#i32 h),
        fun h => hn2 (IScalar.val_eq_imp atom_id 10248#i32 h),
        fun h => hn3 (IScalar.val_eq_imp atom_id 10125#i32 h)⟩,
      fun h => hn4 (IScalar.val_eq_imp atom_id 10118#i32 h),
      fun h => hn5 (IScalar.val_eq_imp atom_id 10119#i32 h),
      fun h => hn6 (IScalar.val_eq_imp atom_id 10120#i32 h),
      fun h => hn7 (IScalar.val_eq_imp atom_id 10121#i32 h),
      fun h => hn8 (IScalar.val_eq_imp atom_id 10122#i32 h),
      fun h => hn9 (IScalar.val_eq_imp atom_id 10123#i32 h),
      fun h => hn12 (IScalar.val_eq_imp atom_id 10124#i32 h),
      fun h => hn10 (IScalar.val_eq_imp atom_id 10267#i32 h),
      fun h => hn11 (IScalar.val_eq_imp atom_id 10268#i32 h),
      fun h => hn13 (IScalar.val_eq_imp atom_id 10270#i32 h),
      fun h => hn14 (IScalar.val_eq_imp atom_id 10271#i32 h)⟩
  obtain ⟨hfmt, hmsg⟩ := h_unrecognized hnotmem
  have hnd : core.fmt.rt.Argument.new_debug
      android_security_metrics.aidl.android.security.metrics.AtomID.AtomID.Insts.CoreFmtDebug
      atom_id = ok (() : core.fmt.rt.Argument) := rfl
  have han : ∀ (s : Std.Array Std.U8 48#usize) (a : Std.Array core.fmt.rt.Argument 1#usize),
      core.fmt.Arguments.new s a = ok (() : core.fmt.Arguments) := fun _ _ => rfl
  obtain ⟨s, hs⟩ := hfmt ()
  have hmu : core.hint.must_use s = ok s := rfl
  obtain ⟨e, he, hroot⟩ := hmsg s
  rw [hnd]; erw [Std.bind_ok]; rw [han]; erw [Std.bind_ok]
  rw [hs]; erw [Std.bind_ok]; rw [hmu]; erw [Std.bind_ok]; rw [he]; erw [Std.bind_ok]
  refine Keystore2Verify.SpecStyle.spec_of_ok rfl
    ⟨fun h => (by exfalso; exact hn1 h), fun h => (by exfalso; exact hn2 h),
      fun h => (by exfalso; exact hn3 h),
      fun h => (by exfalso; exact hnotmem (List.mem_append_right _ h)),
      fun _ => ⟨e, rfl, hroot⟩⟩

end keystore2.metrics_store.MetricsStore

namespace keystore2.metrics_store.MetricsStore.get_atoms.closure.Insts.CoreOpsFunctionFnOnceTupleShared0HashMapKeystoreAtomPayloadI32RandomStateGlobalResultVecKeystoreAtomError
open Aeneas Aeneas.Std Result
open Keystore2Verify.MetricsStore

/-- **Spec theorem for `keystore2::metrics_store::{keystore2::metrics_store::MetricsStore}::get_atoms::{impl core::ops::function::FnOnce<(&'_0 std::collections::hash::map::HashMap<android_security_metrics::aidl::android::security::metrics::KeystoreAtomPayload::KeystoreAtomPayload, i32, std::hash::random::RandomState, alloc::alloc::Global>,), core::result::Result<alloc::vec::Vec<android_security_metrics::aidl::android::security::metrics::KeystoreAtom::KeystoreAtom>, anyhow::Error>> for keystore2::metrics_store::{keystore2::metrics_store::MetricsStore}::get_atoms::{closure}<'_0>}::call_once`**

conditional: the closure that `get_atoms` passes to `Option::map_or` (metrics_store.rs:169-177),
on an inner map `atom_count_map`, returns `Ok v`, where `v` has one atom for each pair
`(payload, count)` of `atom_count_map`, in the order of its iterator (`entries`): the payload,
cloned, with the count of the pair.
Hypotheses: the assumptions about `HashMap::iter`, `Iterator::map` and `Map::next`, for the views
`entries` and `seqOf`; the assumption about the clone of a payload only when the iterator `it` of
`atom_count_map` yields a pair (`seqOf it ≠ []`; for an empty map the clone is not called); and
that the vector length fits in a `usize`.
Intent: the doc comment metrics_store.rs:127-129 (the atom objects stored for the atom number) and
the code metrics_store.rs:169-177. -/
@[step]
theorem call_once_spec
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
          (fun pc => ({ payload := pc.1, count := pc.2 } : Atom)) ⦄ := by
  exact keystore2.metrics_store.MetricsStore.call_once_helper
    entries seqOf hit hmap hnext atom_count_map hcl hlen

end keystore2.metrics_store.MetricsStore.get_atoms.closure.Insts.CoreOpsFunctionFnOnceTupleShared0HashMapKeystoreAtomPayloadI32RandomStateGlobalResultVecKeystoreAtomError

namespace Keystore2Verify.MetricsStore
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open android_security_metrics.aidl.android.security.metrics
open std.sync.poison std.sync.poison.mutex

/-- conditional: for the atom number 10103, if `pull_storage_stats` fails with `x`, `get_atoms`
fails with the same `x`. Hypotheses: `watch` returns, and `pull_storage_stats` fails. -/
theorem MetricsStore_get_atoms_storage_stats_fail
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id = 10103#i32)
    (hw : ∃ w, watchdog_helper.watchdog.watch
      (toStr "MetricsStore::get_atoms calling pull_storage_stats") = ok w)
    (x : Error)
    (hpull : metrics_store.pull_storage_stats = fail x) :
    metrics_store.MetricsStore.get_atoms self atom_id = fail x := by
  subst h
  obtain ⟨w, hw⟩ := hw
  unfold metrics_store.MetricsStore.get_atoms
  change (do let _ ← watchdog_helper.watchdog.watch _; metrics_store.pull_storage_stats) = fail x
  simp [hw, hpull]

/-- conditional: for the atom number 10103, if `wd::watch` fails with `x` (a panic, for example on
a poisoned lock of the watchdog state), `get_atoms` fails with the same `x`: the pull does not run.
Hypothesis: the outcome of `watch`.
Intent: the caller `get_atoms` (metrics_store.rs:136: the watch point is armed first, and a panic
in it is not caught). -/
theorem MetricsStore_get_atoms_storage_stats_watch_fail
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id = 10103#i32) (x : Error)
    (hw : watchdog_helper.watchdog.watch
      (toStr "MetricsStore::get_atoms calling pull_storage_stats") = fail x) :
    metrics_store.MetricsStore.get_atoms self atom_id = fail x := by
  subst h
  unfold metrics_store.MetricsStore.get_atoms
  change (do let _ ← watchdog_helper.watchdog.watch _; metrics_store.pull_storage_stats) = fail x
  simp [hw]

/-- **Spec theorem for `keystore2::metrics_store::{keystore2::metrics_store::MetricsStore}::get_atoms`**

boundary(metrics_store::pull_keys_per_uid): `metrics_store::pull_keys_per_uid` is left opaque by
extraction; the pull reads the per-UID query from the thread-local database. The `Ok v` result,
`keysPerUidCallbackCell`, per-row `KeysPerUidAtomOf` mapping, threshold (`5 < count`),
empty-on-error, and `ObservedUidRows` postconditions come directly from its contract
(`PullKeysPerUidContract`), while the extracted `get_atoms` arm proves only the `watch` call and
forwarding of `pull_keys_per_uid`.
dropped write: the model omits write-back of the returned database to its thread-local cell (I2).
First access on a thread opens its connection and runs database upgrade and table initialization
in a transaction. The process-first cleanup requests GC after each of its two successful commits
(globals.rs:68-99, database.rs:941-954, 1434-1467; BD-116).
dropped effect: each successful transaction begin calls `watch("TX_per_uid_counts")` around
the query closure. Any registered inner or outer watch point disarms on drop. After a closure or commit error, dropping a still-active transaction attempts rollback
(database.rs:1318, 1583-1605, idealisation I1).
conditional: for the atom number 10248 (`KEYS_PER_UID`), when `pull_keys_per_uid` returns,
`get_atoms` returns `Ok v`, where `v` has one `KeysPerUid` atom with the count 0 for each row
`(uid, count)` of the query of the pull, in the order of the rows, with `key_count` the count or
`i32::MAX` when it does not fit (`KeysPerUidAtomOf`); a failed query gives the empty vector. In the
Rust source this arm bypasses the `self.metrics_store` mutex. Hypotheses: the outer `watch`
returns `w`, its drop returns (`WatchDropReturns`), the contract for opaque
`metrics_store::pull_keys_per_uid` (`PullKeysPerUidContract`), and the pull returns. A query error gives an empty vector on any connection.
On a successful query through the current keystore schema of the intact file, SQLite first selects
up to ten APP namespace groups by `ORDER BY COUNT(*) DESC LIMIT 10` (counting INTEGER and
numerically equal integral REAL values together), and this execution's selection `q.selected` fixes
the chosen groups and the stored cell that SQLite returns for each. Rust decodes every returned
namespace cell as `i32` and count as `usize` before testing the threshold (so any unreadable chosen
group, such as `NULL`, an integer outside `i32`, or an integral REAL representative such as `7.0`,
even with count at most five, fails the whole query and yields no atoms), and the pull retains those
with counts strictly above five in nonincreasing order, allowing ties at the cutoff
(`ObservedUidRows`).
open: verification of this intended behaviour is incomplete
Intent: the caller `get_atoms` (metrics_store.rs:139-142) and the code of `pull_keys_per_uid`
(metrics_store.rs:637-646: a failed query is logged and gives no atom; a count out of range is
logged and becomes `i32::MAX`); the doc comments metrics_store.rs:73-79. -/
theorem MetricsStore_get_atoms_keys_per_uid_ok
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
          ObservedUidRows (keyEntries q.db.conn) q.selected queried.val) ⦄ := by
  have _ := hwdrop
  subst h
  unfold metrics_store.MetricsStore.get_atoms
  change (do
    let _ ← watchdog_helper.watchdog.watch
      (toStr "MetricsStore::get_atoms calling pull_keys_per_uid")
    metrics_store.pull_keys_per_uid) ⦃ _ ⦄
  rw [hw]; erw [Std.bind_ok]
  obtain ⟨hcell, hpull_spec⟩ := hpc
  obtain ⟨v, hr, h5, herr, hobs, hfa⟩ := hpull_spec r hpull
  exact Keystore2Verify.SpecStyle.spec_of_ok hpull ⟨v, hr, hcell, hfa, h5, herr, hobs⟩

/-- conditional: for the atom number 10248, if `pull_keys_per_uid` fails with `x`, `get_atoms`
fails with the same `x`. Hypotheses: `watch` returns, and `pull_keys_per_uid` fails. -/
theorem MetricsStore_get_atoms_keys_per_uid_fail
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id = 10248#i32)
    (hw : ∃ w, watchdog_helper.watchdog.watch
      (toStr "MetricsStore::get_atoms calling pull_keys_per_uid") = ok w)
    (x : Error)
    (hpull : metrics_store.pull_keys_per_uid = fail x) :
    metrics_store.MetricsStore.get_atoms self atom_id = fail x := by
  subst h
  obtain ⟨w, hw⟩ := hw
  unfold metrics_store.MetricsStore.get_atoms
  change (do let _ ← watchdog_helper.watchdog.watch _; metrics_store.pull_keys_per_uid) = fail x
  simp [hw, hpull]

/-- conditional: for the atom number 10248, if `wd::watch` fails with `x` (a panic, for example on
a poisoned lock of the watchdog state), `get_atoms` fails with the same `x`: the pull does not run.
Hypothesis: the outcome of `watch`.
Intent: the caller `get_atoms` (metrics_store.rs:140: the watch point is armed first, and a panic
in it is not caught). -/
theorem MetricsStore_get_atoms_keys_per_uid_watch_fail
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id = 10248#i32) (x : Error)
    (hw : watchdog_helper.watchdog.watch
      (toStr "MetricsStore::get_atoms calling pull_keys_per_uid") = fail x) :
    metrics_store.MetricsStore.get_atoms self atom_id = fail x := by
  subst h
  unfold metrics_store.MetricsStore.get_atoms
  change (do let _ ← watchdog_helper.watchdog.watch _; metrics_store.pull_keys_per_uid) = fail x
  simp [hw]

/-- conditional: for the atom number 10125, if `wd::watch` fails with `x` (a panic, for example on
a poisoned lock of the watchdog state), `get_atoms` fails with the same `x`: the read of the crash count does not run.
Hypothesis: the outcome of `watch`.
Intent: the caller `get_atoms` (metrics_store.rs:144: the watch point is armed first, and a panic
in it is not caught). -/
theorem MetricsStore_get_atoms_crash_stats_watch_fail
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id = 10125#i32) (x : Error)
    (hw : watchdog_helper.watchdog.watch
      (toStr "MetricsStore::get_atoms calling read_keystore_crash_count") = fail x) :
    metrics_store.MetricsStore.get_atoms self atom_id = fail x := by
  subst h
  unfold metrics_store.MetricsStore.get_atoms
  change (do let _ ← watchdog_helper.watchdog.watch _; _) = fail x
  simp [hw]

/-- conditional: for one of the eleven stored atom numbers (`storedAtomIds`), if `Mutex::lock`
returns a poison error, `get_atoms` fails with a panic (the `unwrap` of the lock result).
Hypothesis: the outcome of `lock`. -/
theorem MetricsStore_get_atoms_poisoned
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id.val ∈ storedAtomIds)
    (p : PoisonError (MutexGuard AtomStore))
    (hlock : Mutex.lock self.metrics_store = ok (RErr p)) :
    metrics_store.MetricsStore.get_atoms self atom_id = fail Error.panic := by
  unfold metrics_store.MetricsStore.get_atoms
  split
  · exfalso; revert h; decide
  · exfalso; revert h; decide
  · exfalso; revert h; decide
  all_goals
    try (simp [hlock, core.result.Result.unwrap])
  rename_i hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14
  exfalso
  simp only [storedAtomIds, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact hn4 (IScalar.val_eq_imp atom_id 10118#i32 h1)
  · exact hn5 (IScalar.val_eq_imp atom_id 10119#i32 h1)
  · exact hn6 (IScalar.val_eq_imp atom_id 10120#i32 h1)
  · exact hn7 (IScalar.val_eq_imp atom_id 10121#i32 h1)
  · exact hn8 (IScalar.val_eq_imp atom_id 10122#i32 h1)
  · exact hn9 (IScalar.val_eq_imp atom_id 10123#i32 h1)
  · exact hn12 (IScalar.val_eq_imp atom_id 10124#i32 h1)
  · exact hn10 (IScalar.val_eq_imp atom_id 10267#i32 h1)
  · exact hn11 (IScalar.val_eq_imp atom_id 10268#i32 h1)
  · exact hn13 (IScalar.val_eq_imp atom_id 10270#i32 h1)
  · exact hn14 (IScalar.val_eq_imp atom_id 10271#i32 h1)

end Keystore2Verify.MetricsStore
