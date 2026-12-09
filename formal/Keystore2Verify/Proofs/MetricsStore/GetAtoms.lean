import Keystore2Verify.Specs.Defs.MetricsStore

namespace Keystore2Verify.MetricsStore
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open android_security_metrics.aidl.android.security.metrics
open std.collections.hash.map
open std.sync.poison std.sync.poison.mutex
open MutexGuard.Insts.CoreOpsDerefDeref renaming deref → guardDeref
open KeystoreAtom.KeystoreAtom.Insts.CoreDefaultDefault renaming default → atomDefault
open std.hash.random.RandomState.Insts renaming
  CoreHashBuildHasherDefaultHasher → buildHasher
open AtomID.AtomID.Insts renaming CoreCmpEq → atomIdEq, CoreHashHash → atomIdHash

/-! `get_atoms` computes three atoms when it is called (storage stats, keys per uid, crash stats)
and reads eleven from the stored map. For the three computed atoms the Rust source arms a watch
point with `wd::watch` and keeps it (`_wp`) to the end of the arm; the translation discards it at
once. Dropping a watch point disarms it, which locks the state of the watchdog and panics when that
lock is poisoned (keystore2/watchdog/src/lib.rs:42-45, 325-331). The model runs no destructor
(idealisation I1) and the watch helpers are opaque (idealisation I8), so a statement about a
returning path takes the outcome `w` of `watch` and the premise that the drop of `w` returns
(`WatchDropReturns`) as hypotheses; the disarm itself is not represented. No statement assumes
that `watch` returns. -/

/-- dropped effect: the watch point is disarmed when it drops at the end of the arm; the model
does not represent the disarm (idealisation I1).
conditional: for the atom number 10103 (`STORAGE_STATS`), when `pull_storage_stats` returns,
`get_atoms` returns `Ok v`, where `v` has, in the order of the storage types that the pull reads,
one `StorageStats` atom with the count 0 for each read that succeeded (`storageAtoms stat`): its
storage type is the type that was read, and its size and unused size are the two sizes that the
read returned (`stat t = some (size, unused)`); a failed read is skipped. In the Rust source this
path takes no lock. Hypotheses: `watch` returns `w`, and so does the drop of `w`
(`WatchDropReturns`); the contract for `pull_storage_stats` with the observation `stat` of its
reads; the pull returns (a returning path).
Intent: the caller `get_atoms` (metrics_store.rs:133-138, the computed atoms) and the code of
`pull_storage_stats` (metrics_store.rs:603-613: a failed read is logged and skipped; 616-629: one
read per storage type) and of the read (database.rs:1226, 1229-1238, 1290-1299: the result has the
storage type that was read); IKeystoreMetrics.aidl:27-38 (the pull returns an array of atoms). -/
theorem MetricsStore_get_atoms_storage_stats_ok
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id = 10103#i32) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch
      (toStr "MetricsStore::get_atoms calling pull_storage_stats") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : DatabaseKeystoreDb.WatchDropReturns drops w)
    (stat : Storage.Storage → Option (Std.I32 × Std.I32)) (hpc : PullStorageStatsContract stat)
    (r : core.result.Result (alloc.vec.Vec Atom) anyhow.Error)
    (hpull : metrics_store.pull_storage_stats = ok r) :
    ∃ v, metrics_store.MetricsStore.get_atoms self atom_id = ok (ROk v) ∧
      v.val = storageAtoms stat := by
  sorry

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

/-- boundary(pull_keys_per_uid): the pull reads the per-UID query from the thread-local database.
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
    ∃ v, metrics_store.MetricsStore.get_atoms self atom_id = ok (ROk v) ∧
      keysPerUidCallbackCell q.key = some q.cell ∧
      List.Forall₂ KeysPerUidAtomOf (keysPerUidRowsOf q.outcome) v.val ∧
      (∀ row ∈ keysPerUidRowsOf q.outcome, 5 < row.2.val) ∧
      (∀ e, q.outcome = .Err e → v.val = []) ∧
      (∀ queried, q.outcome = .Ok queried → q.supported stock sqlOwn intact →
        ObservedUidRows (keyEntries q.db.conn) q.selected queried.val) := by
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

/-- boundary(rustutils::android::system_properties::read): the statement pins the property that is
read and the outcome of the read; the property store is ambient state.
dropped effect: the watch point is disarmed when it drops at the end of the arm; the model does
not represent the disarm (idealisation I1).
conditional: for the atom number 10125 (`CRASH_STATS`), if the property `keystore.crash_count`
holds a text `t` that `str::parse::<i32>` reads as `c`, `get_atoms` returns one atom: the payload
`CrashStats` with `count_of_crash_events` equal to `c`, and the count 0. Hypotheses: the contract
for `read_keystore_crash_count`; the assumption about `KeystoreAtom::default`; `watch` returns
`w`, and so does the drop of `w` (`WatchDropReturns`); the read returns `Some(t)`.
Intent: the caller `get_atoms` (metrics_store.rs:143-151: one `CrashStats` atom with the count of
crash events, the other fields default) and the doc comment of `update_keystore_crash_sysprop`
(metrics_store.rs:813-815: the property counts the crashes since boot); the default of
`KeystoreAtom` (count 0). -/
theorem MetricsStore_get_atoms_crash_stats_some (root : anyhow.Error → ErrRoot)
    (hrc : ReadKeystoreCrashCountContract root) (hka : KeystoreAtomDefaultSpec)
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id = 10125#i32) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch
      (toStr "MetricsStore::get_atoms calling read_keystore_crash_count") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : DatabaseKeystoreDb.WatchDropReturns drops w)
    (t : String) (c : Int)
    (hread : rustutils.android.system_properties.read metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY =
      ok (ROk (some t)))
    (hc : parseI32 t = some c) :
    ∃ (v : alloc.vec.Vec Atom) (n : Std.I32),
      metrics_store.MetricsStore.get_atoms self atom_id = ok (ROk v) ∧
      n.val = c ∧
      v.val = [{ payload := (KeystoreAtomPayload.KeystoreAtomPayload.CrashStats
        ({ count_of_crash_events := n } : CrashStats.CrashStats)), count := 0#i32 }] := by
  sorry

/-- boundary(rustutils::android::system_properties::read): the statement pins the property that is
read and the outcome of the read; the property store is ambient state.
dropped effect: the watch point is disarmed when it drops at the end of the arm; the model does
not represent the disarm (idealisation I1).
conditional: for the atom number 10125, if the property `keystore.crash_count` is absent,
`get_atoms` returns an error built from a message. Its root cause is not a keystore2 error
(`root e = ErrRoot.other`); the message is not stated (idealisation I6). Hypotheses: the contract
for `read_keystore_crash_count`; `watch` returns `w`, and so does the drop of `w`
(`WatchDropReturns`); the read returns `None`; the assumptions about `format_err` (an error that it
returns has the class `other`) and `must_use` (it returns its argument); the call of `format_err`
on the literal "Crash count property is not set" (metrics_store.rs:152) returns `e0`. The
translation erases the arguments of
`format_err`, so the statement takes the outcome of this call as a hypothesis; on a literal the call
does not format.
Intent: the doc comment of `read_keystore_crash_count` and the caller `get_atoms`
(metrics_store.rs:144-153): an unset crash-count property is an error, not an empty list. -/
theorem MetricsStore_get_atoms_crash_stats_none (root : anyhow.Error → ErrRoot)
    (hrc : ReadKeystoreCrashCountContract root)
    (hfe : AnyhowFormatErrSpec root) (hmu : AnyhowMustUseSpec)
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id = 10125#i32) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch
      (toStr "MetricsStore::get_atoms calling read_keystore_crash_count") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : DatabaseKeystoreDb.WatchDropReturns drops w)
    (hread : rustutils.android.system_properties.read metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY =
      ok (ROk none))
    (e0 : anyhow.Error) (hfmt : anyhow.__private.format_err () = ok e0) :
    ∃ e, metrics_store.MetricsStore.get_atoms self atom_id = ok (RErr e) ∧
      root e = ErrRoot.other := by
  sorry

/-- boundary(rustutils::android::system_properties::read): the statement pins the property that is
read and the outcome of the read; the property store is ambient state.
dropped effect: the watch point is disarmed when it drops at the end of the arm; the model does
not represent the disarm (idealisation I1).
conditional: for the atom number 10125, if the read of the property `keystore.crash_count` fails,
`get_atoms` returns an error whose root cause is the error of the read, which is not a keystore2
error (`root e = ErrRoot.other`); no context is added. Hypotheses: the contract for
`read_keystore_crash_count`; `watch` returns `w`, and so does the drop of `w`
(`WatchDropReturns`); the read returns an error.
Intent: the caller `get_atoms` (metrics_store.rs:145, the `?` passes the error of the read on) and
`read_keystore_crash_count` (metrics_store.rs:854: a failed read is an error). -/
theorem MetricsStore_get_atoms_crash_stats_err (root : anyhow.Error → ErrRoot)
    (hrc : ReadKeystoreCrashCountContract root)
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id = 10125#i32) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch
      (toStr "MetricsStore::get_atoms calling read_keystore_crash_count") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : DatabaseKeystoreDb.WatchDropReturns drops w)
    (x : rustutils.android.system_properties.PropertyWatcherError)
    (hread : rustutils.android.system_properties.read metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY =
      ok (RErr x)) :
    ∃ e, metrics_store.MetricsStore.get_atoms self atom_id = ok (RErr e) ∧
      root e = ErrRoot.other := by
  sorry

/-- boundary(rustutils::android::system_properties::read): the statement pins the property that is
read and the outcome of the read; the property store is ambient state.
dropped effect: the watch point is disarmed when it drops at the end of the arm; the model does
not represent the disarm (idealisation I1).
conditional: for the atom number 10125, if the property `keystore.crash_count` holds a text that
`str::parse::<i32>` rejects, `get_atoms` returns an error whose root cause is the parse error,
which is not a keystore2 error (`root e = ErrRoot.other`). Hypotheses: the contract for
`read_keystore_crash_count`; `watch` returns `w`, and so does the drop of `w`
(`WatchDropReturns`); the read returns `Some(t)` and `parseI32 t` is `none`.
Intent: `read_keystore_crash_count` (metrics_store.rs:852: the parse error is returned) and the
caller `get_atoms` (metrics_store.rs:145, the `?` passes it on). -/
theorem MetricsStore_get_atoms_crash_stats_unparsable (root : anyhow.Error → ErrRoot)
    (hrc : ReadKeystoreCrashCountContract root)
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id = 10125#i32) (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch
      (toStr "MetricsStore::get_atoms calling read_keystore_crash_count") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : DatabaseKeystoreDb.WatchDropReturns drops w)
    (t : String)
    (hread : rustutils.android.system_properties.read metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY =
      ok (ROk (some t)))
    (hc : parseI32 t = none) :
    ∃ e, metrics_store.MetricsStore.get_atoms self atom_id = ok (RErr e) ∧
      root e = ErrRoot.other := by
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

/-- conditional: for the atom number 10125, if `read_keystore_crash_count` fails with `x` (for
example a panic in the read of the property `keystore.crash_count`), `get_atoms` fails with the
same `x`.
Hypotheses: `watch` returns, and `read_keystore_crash_count` fails.
Intent: the caller `get_atoms` (metrics_store.rs:145: the crash count is read first, and a panic in
the read is not caught). -/
theorem MetricsStore_get_atoms_crash_stats_fail
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id = 10125#i32)
    (hw : ∃ w, watchdog_helper.watchdog.watch
      (toStr "MetricsStore::get_atoms calling read_keystore_crash_count") = ok w)
    (x : Error)
    (hread : metrics_store.read_keystore_crash_count = fail x) :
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

/-- conditional: for one of the eleven stored atom numbers, if the store has no inner map for
`atom_id`, `get_atoms` returns the empty vector. Hypotheses: the outcomes of `lock`, of the
`deref` of the guard (the outer map `hm`), of `get` (no entry), and the assumption about
`Option::map_or`. -/
theorem MetricsStore_get_atoms_absent
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id.val ∈ storedAtomIds) (g : MutexGuard AtomStore) (hm : AtomStore)
    (hlock : Mutex.lock self.metrics_store = ok (ROk g))
    (hd : guardDeref g = ok hm)
    (hget : getAtom hm atom_id = ok none) (hmo : OptionMapOrSpec) :
    ∃ v, metrics_store.MetricsStore.get_atoms self atom_id = ok (ROk v) ∧ v.val = [] := by
  sorry

/-- conditional: for one of the eleven stored atom numbers, if the store has the inner map
`inner` for `atom_id`, `get_atoms` returns one atom for each pair `(payload, count)` of `inner`,
in the order of its iterator (`entries`): the payload, cloned, with the count of the pair. In
the Rust source this path only reads the store. Hypotheses: the outcomes of `lock`, `deref` and
`get`; the assumptions about `Option::map_or`, `HashMap::iter`, `Iterator::map`, `Map::next` and
the clone of a payload, for the views `entries` and `seqOf`; and that the vector length fits in
a `usize`. -/
theorem MetricsStore_get_atoms_present
    (entries : AtomMap → List (AtomPayload × Std.I32))
    (seqOf : AtomIter → List (AtomPayload × Std.I32))
    (hit : HashMapIterSpec entries seqOf) (hmap : IteratorMapSpec) (hnext : MapNextSpec seqOf)
    (hcl : AtomPayloadCloneSpec) (hmo : OptionMapOrSpec)
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id.val ∈ storedAtomIds) (g : MutexGuard AtomStore) (hm : AtomStore)
    (inner : AtomMap)
    (hlock : Mutex.lock self.metrics_store = ok (ROk g))
    (hd : guardDeref g = ok hm)
    (hget : getAtom hm atom_id = ok (some inner))
    (hlen : (entries inner).length ≤ Std.Usize.max) :
    ∃ v, metrics_store.MetricsStore.get_atoms self atom_id = ok (ROk v) ∧
      v.val = (entries inner).map (fun pc => ({ payload := pc.1, count := pc.2 } : Atom)) := by
  sorry

/-- conditional: for an atom number that is neither computed nor stored (`computedAtomIds`,
`storedAtomIds`), `get_atoms` returns an error built from a message, whose root cause is not a
keystore2 error (`root e = ErrRoot.other`). In the Rust source this path takes no lock. The text
of the message is not stated. Hypotheses: the assumptions about `format` and about
`Error::msg` for a `String`. -/
theorem MetricsStore_get_atoms_unrecognized (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hmsg : AnyhowErrorMsgStringSpec root)
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (h : atom_id.val ∉ computedAtomIds ++ storedAtomIds) :
    ∃ e, metrics_store.MetricsStore.get_atoms self atom_id = ok (RErr e) ∧
      root e = ErrRoot.other := by
  sorry

open metrics_store.MetricsStore.get_atoms.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0HashMapKeystoreAtomPayloadI32RandomStateGlobalResultVecKeystoreAtomError
    → atomsClosure in
/-- conditional: the closure that `get_atoms` passes to `Option::map_or` (metrics_store.rs:169-177),
on an inner map `inner`, returns `Ok v`, where `v` has one atom for each pair `(payload, count)` of
`inner`, in the order of its iterator (`entries`): the payload, cloned, with the count of the pair.
Hypotheses: the assumptions about `HashMap::iter`, `Iterator::map`, `Map::next` and the clone of a
payload, for the views `entries` and `seqOf`; and that the vector length fits in a `usize`.
Intent: the doc comment metrics_store.rs:127-129 (the atom objects stored for the atom number) and
the code metrics_store.rs:169-177. -/
theorem MetricsStore_get_atoms_closure
    (entries : AtomMap → List (AtomPayload × Std.I32))
    (seqOf : AtomIter → List (AtomPayload × Std.I32))
    (hit : HashMapIterSpec entries seqOf) (hmap : IteratorMapSpec) (hnext : MapNextSpec seqOf)
    (hcl : AtomPayloadCloneSpec) (inner : AtomMap)
    (hlen : (entries inner).length ≤ Std.Usize.max) :
    ∃ v, atomsClosure.call_once () inner = ok (ROk v) ∧
      v.val = (entries inner).map (fun pc => ({ payload := pc.1, count := pc.2 } : Atom)) := by
  sorry

end Keystore2Verify.MetricsStore
