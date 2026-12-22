/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.MetricsStore

/-!
# Open intent statements for `MetricsStore`

Each `def` here states an intended behaviour as a `Prop`. None has a proof, and no theorem assumes
any of them. The proved statements about the same functions are in `Proofs/`.
-/

namespace Keystore2Verify.MetricsStore
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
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

/-- dropped write: the count that the intended behaviour increments through the mutex guard is not
written back by the translation (idealisation I2); no statement claims the counts that the store
holds afterwards.
conditional: when both maps are full (`250 ≤ i.val` and `250 ≤ i1.val`), `atom` is new in the inner
map (`entry` gives a vacant entry), the overflow atom object of `atom_id` is already in the
overflow map (`entry` gives an occupied entry `o2`), and its count `c` returned by `or_insert` is
`i32::MAX`, the intended increment of that count overflows and `insert_atom` fails with an integer
overflow, as for an overflow map that is not full (`insert_atom_overflow_count_overflow`). Unlike
`insert_atom_full_overflow_existing_ok` (which states only that `insert_atom` logs and returns `()`
when both maps are full), this open statement adds the vacant-inner-entry observation (`hnew`), the
occupied-overflow-entry observation (`hent3`), the `or_insert` count observation (`hins`), and
`c.val = 2 ^ 31 - 1` (`hc`) to pin the intended count update. Hypotheses: the outcomes of
the calls on the intended path, in the order of the Rust source, together with those entry and
count observations.
open: verification of this intended behaviour is incomplete
Intent: the doc comments metrics_store.rs:84-92 (the count of an atom object that is already in
the inner map is incremented) and metrics_store.rs:120-125 (the overflow atom object of an atom is
created once the atom has more than 250 atom objects, and counted afterwards). -/
def insert_atom_full_overflow_existing_count_overflow_intent : Prop :=
  ∀ (self : metrics_store.MetricsStore) (atom_id : Std.I32) (atom : AtomPayload)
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
    (hc : c.val = 2 ^ 31 - 1),
    metrics_store.MetricsStore.insert_atom self atom_id atom = fail Error.integerOverflow

/-- **Spec theorem for
`keystore2::metrics_store::{keystore2::metrics_store::MetricsStore}::insert_atom`**

dropped write: the count that the intended behaviour increments through the mutex guard is not
written back by the translation (idealisation I2); no statement claims the counts that the store
holds afterwards.
conditional: if the inner map of `atom_id` has 250 or more entries and already holds the atom
object `atom`, with the count `c` below `i32::MAX`, `insert_atom` returns `()`: the count of that
object is incremented, as for an inner map that is not full, and the overflow atom is not counted.
Hypotheses: the outcomes of `lock`, `deref_mut`, the `entry` call and `or_default` on the outer map
and `len` of the inner map; that `atom` is in the full inner map (`entry` on it gives an occupied
entry) and that `or_insert` on that entry returns its count `c`.
open: verification of this intended behaviour is incomplete
Intent: the doc comments metrics_store.rs:87-90 (when an atom object is inserted, the count of an
object that is already in the inner map is incremented) and metrics_store.rs:120-125 (the overflow
atom is created only when the number of atom objects created for an atom exceeds 250). -/
def insert_atom_full_existing_ok_intent : Prop :=
  ∀ (self : metrics_store.MetricsStore) (atom_id : Std.I32) (atom : AtomPayload)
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
    (hc : c.val < 2 ^ 31 - 1),
    metrics_store.MetricsStore.insert_atom self atom_id atom ⦃ (result : Unit) =>
      result = () ⦄

/-- dropped write: the count that the intended behaviour increments through the mutex guard is not
written back by the translation (idealisation I2); no statement claims the counts that the store
holds afterwards.
conditional: the same as `insert_atom_full_existing_ok` (`atom` is already in the full inner map),
but its count `c` is `i32::MAX`: the increment of that count overflows and `insert_atom` fails with
an integer overflow, as for an inner map that is not full (`insert_atom_count_overflow`).
open: verification of this intended behaviour is incomplete
Intent: the doc comments metrics_store.rs:87-90 (the count of an atom object that is already in
the inner map is incremented) and metrics_store.rs:120-125 (the overflow atom only for atom objects
created beyond the limit of 250). -/
def insert_atom_full_existing_count_overflow_intent : Prop :=
  ∀ (self : metrics_store.MetricsStore) (atom_id : Std.I32) (atom : AtomPayload)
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
    (hc : c.val = 2 ^ 31 - 1),
    metrics_store.MetricsStore.insert_atom self atom_id atom = fail Error.integerOverflow

end Keystore2Verify.MetricsStore

namespace Keystore2Verify.MetricsStore
open Aeneas Aeneas.Std Result keystore2

/-- **Spec theorem for `keystore2::metrics_store::round_logarithmic`**

conditional: in the highest decade, round to the nearest bucket and cap the result at
`i64::MAX`. The streaming metrics callers use ten buckets and a minimum increment of one,
so this decade returns the cap.
open: verification of this intended behaviour is incomplete
Intent: the helper's documentation at metrics_store.rs:767-770, its cap at line 784, and the
streaming metrics calls at lines 761-762. -/
def round_logarithmic_high_bucket_intent : Prop :=
  ∀ (_hil : U64Ilog10Spec) (_hpow : U64PowSpec)
    (val : Std.U64) (buckets_per_decade : Std.U32) (min_step no_round_threshold : Std.U64)
    (_hgt : no_round_threshold.val < val.val) (_hval : 10 ^ 19 ≤ val.val)
    (_hb : 0 < buckets_per_decade.val),
    metrics_store.round_logarithmic val buckets_per_decade min_step no_round_threshold
      ⦃ (result : Std.I64) =>
      result.val = (min (roundLogRounded val.val buckets_per_decade.val min_step.val)
        (2 ^ 63 - 1) : Nat) ∧
      (buckets_per_decade.val = 10 → min_step.val = 1 → result.val = 2 ^ 63 - 1) ⦄

end Keystore2Verify.MetricsStore
