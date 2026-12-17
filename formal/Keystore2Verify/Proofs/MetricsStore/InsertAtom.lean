import Keystore2Verify.Specs.Defs.MetricsStore
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorem for `keystore2::metrics_store::MetricsStore::insert_atom`

`insert_atom` counts one atom object in the store under its atom number: the count of an
object that the inner map already holds is incremented, and a new object is inserted with
count 1 while the inner map has fewer than 250 objects; a new object for a full map is
counted under the overflow atom instead. The translation does not write the changed map
back, so the statements say when `insert_atom` returns and when it fails.

Source: "keystore2/src/metrics_store.rs"
-/

/-! `insert_atom` locks the store and counts `atom` under `atom_id`. The translation does not write
the modified map back: the function returns `()` and the `back` functions of the library calls are
dropped. So the statements say when `insert_atom` returns `()` and when it fails; they say nothing
about the counts that the store holds afterwards. The spec theorem takes, as one nested triple,
that every call on the path returns; each separate statement names the outcome of every call that
its path evaluates. In the Rust source the lock is taken first on every path. -/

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

/-- **Spec theorem for `keystore2::metrics_store::{keystore2::metrics_store::MetricsStore}::insert_atom`**

boundary(MutexGuard::deref_mut): the statement pins the outcomes of the `deref_mut` of the guard
and of the map calls through it on each path (BD-049).
dropped write: the count that the Rust source increments through the mutex guard
(`*atom_count += 1`) is not written back by the translation (idealisation I2), nor are the inner
and overflow maps that `entry(..).or_default()` creates through it; no statement claims the counts
that the store holds afterwards.
conditional: `insert_atom` returns `()` on every path that does not panic. The lock is taken first
on every path. If the inner map of `atom_id` (`m`, made by `entry(atom_id).or_default()`) has
fewer than 250 entries (`i`), the count of `atom` in it (`c`, given by `or_insert`) is incremented.
Otherwise, for a new `atom`, the overflow map (the inner map of `KEYSTORE2_ATOM_WITH_OVERFLOW`,
`m2`) is taken: if it has fewer than 250 entries (`i1`), the count of the overflow atom object of
`atom_id` in it is incremented; if it is full too and does not hold that overflow atom object yet
(`entry` on it gives a vacant entry), nothing is counted and the call logs an error, if the log
level allows it. The statement covers an inner map with fewer than 250 entries, and, when the inner
map has 250 or more entries, an `atom` that it does not hold yet (a new object: `entry` on it gives
a vacant entry). An `atom` that a full inner map already holds is covered by
`insert_atom_full_existing_uses_overflow` and the separate open statements
`insert_atom_full_existing_ok` and `insert_atom_full_existing_count_overflow`; an overflow atom
object that a full overflow map already holds, by `insert_atom_full_overflow_existing_ok` and the
separate open statement `insert_atom_full_overflow_existing_count_overflow`.
Hypotheses: `lock` returns a guard (a poison error panics, `insert_atom_poisoned`); every call on
the path returns: `deref_mut`, `entry` and `or_default` on the outer map, `len` of the inner map,
and then either `entry` and `or_insert` on the inner map, or the second `deref_mut`, the constant
`KEYSTORE2_ATOM_WITH_OVERFLOW`, `entry` and `or_default` on the outer map and `len` of the overflow
map, then `entry` and `or_insert` on the overflow map when it is not full; when the inner map is
full, that `atom` is a new object (`entry` on it gives a vacant entry, an observation of the map);
the count that `or_insert` returns is below `i32::MAX`, since its increment overflows otherwise
(`insert_atom_count_overflow`, `insert_atom_overflow_count_overflow`); when both maps are full,
the overflow atom object of `atom_id` is new in the overflow map (`entry` on it gives a vacant
entry, an observation of the map) and the returning-log assumption
`ExternalsMore.LogCallReturnsSpec` at target `"keystore2::metrics_store"` and level `Error`
(logging is disabled by the static or the runtime level, or it is enabled and `loc` and `log`
return).
Intent: the doc comment metrics_store.rs:184 (the atom is counted in the store under its atom
number) and the limit `SINGLE_ATOM_STORE_MAX_SIZE` (metrics_store.rs:125) with the overflow atom
(metrics_store.rs:188-205).
Intent: the doc comments metrics_store.rs:87-90 (an atom object that is not yet in the inner map is
inserted) and metrics_store.rs:120-125 (the overflow atom is created when the number of atom objects
created for an atom exceeds the limit `SINGLE_ATOM_STORE_MAX_SIZE`, 250), and the code
metrics_store.rs:188-205.
Intent: the doc comments metrics_store.rs:84-92 (an atom object that is not yet in the inner map
is inserted) and metrics_store.rs:120-125 (at most 250 atom objects for an atom; a new object
beyond that is counted under the overflow atom, whose map has the same limit), so a new object for
two full maps is not counted. -/
@[step]
theorem insert_atom_spec (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (atom : AtomPayload)
    (h_lock : ∃ g, Mutex.lock self.metrics_store = ok (.Ok g))
    (h_path : ∀ g, Mutex.lock self.metrics_store = ok (.Ok g) →
      guardDerefMut g ⦃ (hm, dmb) =>
      HashMap.entry atomIdEq atomIdHash buildHasher hm atom_id ⦃ (e, eb) =>
      entryOrDefault (hashMapDefault AtomPayload Std.I32 randomStateDefault) e ⦃ (m, odb) =>
      HashMap.len m ⦃ (i : Std.Usize) =>
        (i.val < 250 → AtomIncrementReady m atom) ∧
        (250 ≤ i.val →
          AtomEntryVacant m atom ∧ OverflowAtomInsertReady atom_id (dmb (eb (odb m)))) ⦄ ⦄ ⦄ ⦄) :
    insert_atom self atom_id atom ⦃ (result : Unit) =>
      result = () ⦄ := by
  obtain ⟨g, hg⟩ := h_lock
  obtain ⟨hm, dmb, hdm, hp1⟩ := Keystore2Verify.SpecStyle.spec_pair_iff.mp (h_path g hg)
  obtain ⟨e, eb, hent, hp2⟩ := Keystore2Verify.SpecStyle.spec_pair_iff.mp hp1
  obtain ⟨m, odb, hod, hp3⟩ := Keystore2Verify.SpecStyle.spec_pair_iff.mp hp2
  obtain ⟨i, hlen, hlt_spec, hge_spec⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hp3
  unfold insert_atom SINGLE_ATOM_STORE_MAX_SIZE
  simp only [hg, bind_ok, core.result.Result.unwrap, hdm, uncurry_apply_pair, hent, hod, hlen]
  by_cases hi : i.val < 250
  · have hlt : i < 250#usize := by scalar_tac
    obtain ⟨e1, e1b, hent1, hor1⟩ := Keystore2Verify.SpecStyle.spec_pair_iff.mp (hlt_spec hi)
    obtain ⟨c, cb, hins1, hc_lt⟩ := Keystore2Verify.SpecStyle.spec_pair_iff.mp hor1
    obtain ⟨c1, hc1, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (IScalar.add_spec (x := c) (y := 1#i32) (by scalar_tac) (by scalar_tac))
    simp only [hlt, ↓reduceIte, hent1, bind_ok, uncurry_apply_pair, hins1, hc1]
    exact Keystore2Verify.SpecStyle.spec_of_ok rfl trivial
  · have hnlt : ¬ (i < 250#usize) := by scalar_tac
    obtain ⟨_, hover⟩ := hge_spec (by omega)
    obtain ⟨hm2, dmb2, hdm2, hp4⟩ := Keystore2Verify.SpecStyle.spec_pair_iff.mp hover
    obtain ⟨ai, hai, hp5⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hp4
    obtain ⟨e2, eb2, hent2, hp6⟩ := Keystore2Verify.SpecStyle.spec_pair_iff.mp hp5
    obtain ⟨m2, odb2, hod2, hp7⟩ := Keystore2Verify.SpecStyle.spec_pair_iff.mp hp6
    obtain ⟨i1, hlen2, hlt2_spec, hge2_spec⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hp7
    simp only [hnlt, ↓reduceIte, hdm2, bind_ok, uncurry_apply_pair, hai, hent2, hod2, hlen2]
    by_cases hi1 : i1.val < 250
    · have hlt2 : i1 < 250#usize := by scalar_tac
      obtain ⟨e3, e3b, hent3, hor3⟩ := Keystore2Verify.SpecStyle.spec_pair_iff.mp (hlt2_spec hi1)
      obtain ⟨c, cb, hins3, hc_lt⟩ := Keystore2Verify.SpecStyle.spec_pair_iff.mp hor3
      obtain ⟨c1, hc1, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
        (IScalar.add_spec (x := c) (y := 1#i32) (by scalar_tac) (by scalar_tac))
      simp only [hlt2, ↓reduceIte, hent3, bind_ok, uncurry_apply_pair, hins3, hc1]
      exact Keystore2Verify.SpecStyle.spec_of_ok rfl trivial
    · have hnlt2 : ¬ (i1 < 250#usize) := by scalar_tac
      obtain ⟨_, hlog⟩ := hge2_spec (by omega)
      simp only [hnlt2, ↓reduceIte]
      rcases hlog with (hfalse | ⟨htrue, lf, hmax, hdyn⟩) | ⟨htrue, ⟨lf, hmax, hdyn⟩, l, hloc, hapi⟩
      · simp [hfalse]
      · simp [htrue, hmax, hdyn]
      · have hfrom : core.fmt.Arguments.from_str
            (toStr "In insert_atom: Maximum storage limit reached for overflow atom.") = ok () := rfl
        have hapi' := hapi () ()
        simp only [htrue, ↓reduceIte, hmax, bind_ok, hdyn, hfrom, hloc]
        erw [Std.bind_ok]
        exact Keystore2Verify.SpecStyle.spec_of_ok hapi' trivial

end keystore2.metrics_store.MetricsStore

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

/-- dropped write: no count is written on this path; the counts that the other paths write through
the mutex guard are not applied by the translation (idealisation I2).
conditional: if `Mutex::lock` returns a poison error `p`, `insert_atom` fails with a panic (the
`unwrap` of the lock result). Hypothesis: the outcome of `lock`.
Intent: the doc comment metrics_store.rs:184 (the atom is counted in the store under its atom
number) and the limit `SINGLE_ATOM_STORE_MAX_SIZE` (metrics_store.rs:125) with the overflow atom
(metrics_store.rs:188-205). -/
theorem insert_atom_poisoned
    (self : metrics_store.MetricsStore) (atom_id : Std.I32) (atom : AtomPayload)
    (p : PoisonError (MutexGuard AtomStore))
    (hlock : Mutex.lock self.metrics_store = ok (RErr p)) :
    metrics_store.MetricsStore.insert_atom self atom_id atom = fail Error.panic := by
  unfold metrics_store.MetricsStore.insert_atom
  simp [hlock, core.result.Result.unwrap]

/-- dropped write: the count that the Rust source increments through the mutex guard
(`*atom_count += 1`) is not written back by the translation (idealisation I2); no statement claims
the counts that the store holds afterwards.
conditional: the same as `insert_atom_count_ok`, but the count `c` is `i32::MAX`: the
increment overflows and `insert_atom` fails with an integer overflow.
Intent: the doc comment metrics_store.rs:184 (the atom is counted in the store under its atom
number) and the limit `SINGLE_ATOM_STORE_MAX_SIZE` (metrics_store.rs:125) with the overflow atom
(metrics_store.rs:188-205). -/
theorem insert_atom_count_overflow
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
    metrics_store.MetricsStore.insert_atom self atom_id atom = fail Error.integerOverflow := by
  have hover : c + 1#i32 = fail Error.integerOverflow := by
    have : c = 2147483647#i32 := IScalar.val_eq_imp _ _ hc
    subst this
    change IScalar.tryMk .I32 (2147483647 + 1) = fail Error.integerOverflow
    simp [IScalar.tryMk, IScalar.tryMkOpt]
  unfold metrics_store.MetricsStore.insert_atom
    metrics_store.MetricsStore.SINGLE_ATOM_STORE_MAX_SIZE
  simp [hlock, core.result.Result.unwrap, hdm, hent, hod, hlen, hi, hent2, hins, hover]

/-- dropped write: the count that the Rust source increments through the mutex guard
(`*atom_count += 1`) is not written back by the translation (idealisation I2); no statement claims
the counts that the store holds afterwards.
conditional: the same as `insert_atom_overflow_ok` (`atom` is a new object for the full inner
map), but the count `c` is `i32::MAX`: the increment overflows and `insert_atom` fails with an
integer overflow.
Intent: the doc comments metrics_store.rs:87-90 and metrics_store.rs:120-125 (the overflow atom
counts a new atom object when the inner map is full), and the code metrics_store.rs:188-205. -/
theorem insert_atom_overflow_count_overflow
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
    metrics_store.MetricsStore.insert_atom self atom_id atom = fail Error.integerOverflow := by
  have _ := hnew
  have hover : c + 1#i32 = fail Error.integerOverflow := by
    have : c = 2147483647#i32 := IScalar.val_eq_imp _ _ hc
    subst this
    change IScalar.tryMk .I32 (2147483647 + 1) = fail Error.integerOverflow
    simp [IScalar.tryMk, IScalar.tryMkOpt]
  unfold metrics_store.MetricsStore.insert_atom
    metrics_store.MetricsStore.SINGLE_ATOM_STORE_MAX_SIZE
  simp [hlock, core.result.Result.unwrap, hdm, hent, hod, hlen, Nat.not_lt.mpr hi, hdm2, hai, he2,
    hod2, hlen2, hi1, hent3, hins, hover]

/-- **Spec theorem for `keystore2::metrics_store::{keystore2::metrics_store::MetricsStore}::insert_atom`**

dropped write: no count is written on this path; the counts that the other paths write through
the mutex guard are not applied by the translation (idealisation I2), nor are the inner and
overflow maps that `entry(..).or_default()` creates through it; no statement claims the counts
that the store holds afterwards.
conditional: when both the inner map of `atom_id` and the overflow map have 250 or more entries,
`insert_atom` logs an error (if the log level allows it) and returns `()` without incrementing
the overflow map entry (`metrics_store.rs:196-205`). Hypotheses: the outcomes of `lock`,
`deref_mut`, `entry`, `or_default`, and `len` for both maps (`250 ≤ i.val` and `250 ≤ i1.val`),
the map observations for `atom` and the overflow atom object of `atom_id`, and the returning-log
assumption `ExternalsMore.LogCallReturnsSpec` at target `"keystore2::metrics_store"` and level
`Error`.
Intent: the limit `SINGLE_ATOM_STORE_MAX_SIZE` (metrics_store.rs:125) and the full-map branch
(metrics_store.rs:196-205). -/
theorem insert_atom_full_overflow_existing_ok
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
    (hc : c.val < 2 ^ 31 - 1)
    (hlog : ExternalsMore.LogCallReturnsSpec (toStr "keystore2::metrics_store") log.Level.Error) :
    metrics_store.MetricsStore.insert_atom self atom_id atom ⦃ (result : Unit) =>
      result = () ⦄ := by
  have _ := hnew
  have _ := hent3
  have _ := hins
  have _ := hc
  have hnlt : ¬ (i < 250#usize) := by scalar_tac
  have hnlt1 : ¬ (i1 < 250#usize) := by scalar_tac
  unfold metrics_store.MetricsStore.insert_atom
    metrics_store.MetricsStore.SINGLE_ATOM_STORE_MAX_SIZE
  simp only [hlock, bind_ok, core.result.Result.unwrap, hdm, uncurry_apply_pair, hent, hod, hlen,
    hnlt, ↓reduceIte, hdm2, hai, he2, hod2, hlen2, hnlt1]
  rcases hlog with (hfalse | ⟨htrue, lf, hmax, hdyn⟩) | ⟨htrue, ⟨lf, hmax, hdyn⟩, l, hloc, hapi⟩
  · simp [hfalse]
  · simp [htrue, hmax, hdyn]
  · have hfrom : core.fmt.Arguments.from_str
        (toStr "In insert_atom: Maximum storage limit reached for overflow atom.") = ok () := rfl
    have hapi' := hapi () ()
    simp only [htrue, ↓reduceIte, hmax, bind_ok, hdyn, hfrom, hloc]
    erw [Std.bind_ok]
    exact Keystore2Verify.SpecStyle.spec_of_ok hapi' trivial

/-- dropped write: the count that the intended behaviour increments through the mutex guard is not
written back by the translation (idealisation I2); no statement claims the counts that the store
holds afterwards.
conditional: the same as `insert_atom_full_overflow_existing_ok` (both maps full, `atom` new, the
overflow atom object of `atom_id` already in the overflow map), but its count `c` is `i32::MAX`: the
increment of that count overflows and `insert_atom` fails with an integer overflow, as for an
overflow map that is not full (`insert_atom_overflow_count_overflow`). Hypotheses: the outcomes of
the calls on the intended path, in the order of the Rust source, with the occupied entry of the
overflow atom object (an observation of the map) and the count `c` that `or_insert` returns for it.
open: verification of this intended behaviour is incomplete
Intent: the doc comments metrics_store.rs:84-92 (the count of an atom object that is already in
the inner map is incremented) and metrics_store.rs:120-125 (the overflow atom object of an atom is
created once the atom has more than 250 atom objects, and counted afterwards). -/
theorem insert_atom_full_overflow_existing_count_overflow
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
    metrics_store.MetricsStore.insert_atom self atom_id atom = fail Error.integerOverflow := by
  sorry

/-- **Spec theorem for `keystore2::metrics_store::{keystore2::metrics_store::MetricsStore}::insert_atom`**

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
theorem insert_atom_full_existing_ok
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
      result = () ⦄ := by
  sorry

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
theorem insert_atom_full_existing_count_overflow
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
    metrics_store.MetricsStore.insert_atom self atom_id atom = fail Error.integerOverflow := by
  sorry

/-- dropped write: the count that the Rust source increments through the mutex guard
(`*atom_count += 1`) is not written back by the translation (idealisation I2), nor are the inner
and overflow maps that `entry(..).or_default()` creates through it; no statement claims the counts
that the store holds afterwards.
conditional: when the inner map of `atom_id` has 250 or more entries (`250 ≤ i.val`),
`insert_atom` checks `atom_count_map.len() < SINGLE_ATOM_STORE_MAX_SIZE` before looking up `atom`
(`metrics_store.rs:188-205`), so even when `atom` is already present in the inner map
(`Entry.Occupied o`), execution enters the overflow branch (`OverflowAtomInsertReady`) and returns
`()`. Hypotheses: the outcomes of `lock`, `deref_mut`, `entry`, `or_default`, and `len` on the
outer and inner maps with `250 ≤ i.val`, the observation that `atom` is already in `m`, and
`OverflowAtomInsertReady atom_id (dmb (eb (odb m)))` for the overflow branch.
Intent: the length check and overflow branch in `metrics_store.rs:188-205`. -/
theorem insert_atom_full_existing_uses_overflow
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
    (hover : OverflowAtomInsertReady atom_id (dmb (eb (odb m)))) :
    metrics_store.MetricsStore.insert_atom self atom_id atom ⦃ (result : Unit) =>
      result = () ⦄ := by
  have _ := hent2
  have hnlt : ¬ (i < 250#usize) := by scalar_tac
  obtain ⟨hm2, dmb2, hdm2, hp4⟩ := Keystore2Verify.SpecStyle.spec_pair_iff.mp hover
  obtain ⟨ai, hai, hp5⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hp4
  obtain ⟨e2, eb2, he2, hp6⟩ := Keystore2Verify.SpecStyle.spec_pair_iff.mp hp5
  obtain ⟨m2, odb2, hod2, hp7⟩ := Keystore2Verify.SpecStyle.spec_pair_iff.mp hp6
  obtain ⟨i1, hlen2, hlt2_spec, hge2_spec⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hp7
  unfold metrics_store.MetricsStore.insert_atom
    metrics_store.MetricsStore.SINGLE_ATOM_STORE_MAX_SIZE
  simp only [hlock, bind_ok, core.result.Result.unwrap, hdm, uncurry_apply_pair, hent, hod, hlen,
    hnlt, ↓reduceIte, hdm2, hai, he2, hod2, hlen2]
  by_cases hi1 : i1.val < 250
  · have hlt2 : i1 < 250#usize := by scalar_tac
    obtain ⟨e3, e3b, hent3, hor3⟩ := Keystore2Verify.SpecStyle.spec_pair_iff.mp (hlt2_spec hi1)
    obtain ⟨c, cb, hins3, hc_lt⟩ := Keystore2Verify.SpecStyle.spec_pair_iff.mp hor3
    simp only [hlt2, ↓reduceIte, hent3, bind_ok, uncurry_apply_pair, hins3]
    step
  · have hnlt2 : ¬ (i1 < 250#usize) := by scalar_tac
    obtain ⟨_, hlog⟩ := hge2_spec (by omega)
    simp only [hnlt2, ↓reduceIte]
    rcases hlog with (hfalse | ⟨htrue, lf, hmax, hdyn⟩) | ⟨htrue, ⟨lf, hmax, hdyn⟩, l, hloc, hapi⟩
    · simp [hfalse]
    · simp [htrue, hmax, hdyn]
    · have hfrom : core.fmt.Arguments.from_str
          (toStr "In insert_atom: Maximum storage limit reached for overflow atom.") = ok () := rfl
      have hapi' := hapi () ()
      simp only [htrue, ↓reduceIte, hmax, bind_ok, hdyn, hfrom, hloc]
      erw [Std.bind_ok]
      exact Keystore2Verify.SpecStyle.spec_of_ok hapi' trivial

end Keystore2Verify.MetricsStore
