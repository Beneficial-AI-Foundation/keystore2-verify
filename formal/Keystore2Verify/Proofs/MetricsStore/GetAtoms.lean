import Keystore2Verify.Specs.Defs.MetricsStore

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
or read premise below holds only once `watch` has returned. For 10103: the contract for
`pull_storage_stats` with the observation `stat` of its reads, and that the pull returns
(`MetricsStore_get_atoms_storage_stats_fail`). For 10248: the contract for `pull_keys_per_uid`
(`PullKeysPerUidContract`) at some observation of its query, and that the pull returns
(`MetricsStore_get_atoms_keys_per_uid_fail`). For 10125: the contract for
`read_keystore_crash_count` and that the read returns; when the text reads as a number, the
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
        ∃ e, result = .Err e ∧ root e = ErrRoot.other) ⦄ := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- **Spec theorem for `keystore2::metrics_store::{keystore2::metrics_store::MetricsStore}::get_atoms`**

boundary(pull_keys_per_uid): the pull reads the per-UID query from the thread-local database.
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
returns `w`, its drop returns (`WatchDropReturns`), and the pull returns. A query error gives an empty vector on any connection.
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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- conditional: for one of the eleven stored atom numbers (`storedAtomIds`), if `Mutex::lock`
returns a poison error, `get_atoms` fails with a panic (the `unwrap` of the lock result).
Hypothesis: the outcome of `lock`. -/
theorem MetricsStore_get_atoms_poisoned
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id.val ∈ storedAtomIds)
    (p : PoisonError (MutexGuard AtomStore))
    (hlock : Mutex.lock self.metrics_store = ok (RErr p)) :
    metrics_store.MetricsStore.get_atoms self atom_id = fail Error.panic := by
  sorry

end Keystore2Verify.MetricsStore
