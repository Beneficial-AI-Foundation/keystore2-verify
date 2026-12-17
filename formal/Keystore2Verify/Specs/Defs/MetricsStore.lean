/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Specs.Defs.Globals
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

/-!
# Definitions for the statements about `metrics_store.rs`

Value tables of the bitmap functions, the arithmetic of the two rounding functions, and the new
assumptions about external functions that the statements need. Nothing here is an axiom.

An assumption is a `Prop` that a theorem takes as an explicit hypothesis. The shared observations
are the views `entries` and `seqOf` of a hash map and of its iterator, and the classifier `root`
of `Externals.lean`. Idealisation for every assumption of this file: allocation never fails.
-/

namespace Keystore2Verify.MetricsStore
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open keystore2.core.num.U64 renaming ilog10 → u64Ilog10, pow → u64Pow
open keystore2.core.num.U32 renaming ilog10 → u32Ilog10, pow → u32Pow
open keystore2.core.time.Duration renaming as_millis → durationAsMillis
open anyhow.error.Error renaming msg → anyhowMsg
open alloc.string.String.Insts renaming CoreFmtDisplay → stringDisplay, CoreFmtDebug → stringDebug
open std.collections.hash.map
open std.hash.random
open Aeneas.Std.core.iter.adapters.map
open keystore2.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
  renaming next → mapNext
open keystore2.core.iter.traits.iterator.Iterator.map renaming default → iteratorMapDefault
open keystore2.core.option.Option renaming map_or → optionMapOr
open Aeneas.Std.core.borrow.Borrow renaming Blanket → borrowBlanket

/-! ## Value tables -/

/-- The bit that `compute_padding_mode_bitmap` sets for a padding mode number: `none` for a number
that is not listed. The numbers are the AIDL values of `PaddingMode` (NONE 1, RSA_OAEP 2,
RSA_PSS 3, RSA_PKCS1_1_5_ENCRYPT 4, RSA_PKCS1_1_5_SIGN 5, PKCS7 64). -/
def paddingBitPos : Int → Option Nat
  | 1 => some 0
  | 2 => some 1
  | 3 => some 2
  | 4 => some 3
  | 5 => some 4
  | 64 => some 5
  | _ => none

/-- The bit that `compute_digest_bitmap` sets for a digest number (NONE 0, MD5 1, SHA1 2,
SHA_2_224 3, SHA_2_256 4, SHA_2_384 5, SHA_2_512 6). -/
def digestBitPos : Int → Option Nat
  | 0 => some 0
  | 1 => some 1
  | 2 => some 2
  | 3 => some 3
  | 4 => some 4
  | 5 => some 5
  | 6 => some 6
  | _ => none

/-- The bit that `compute_block_mode_bitmap` sets for a block mode number (ECB 1, CBC 2, CTR 3,
GCM 32). -/
def blockModeBitPos : Int → Option Nat
  | 1 => some 1
  | 2 => some 2
  | 3 => some 3
  | 32 => some 4
  | _ => none

/-- The bit that `compute_purpose_bitmap` sets for a key purpose number (ENCRYPT 0, DECRYPT 1,
SIGN 2, VERIFY 3, WRAP_KEY 5, AGREE_KEY 6, ATTEST_KEY 7). -/
def purposeBitPos : Int → Option Nat
  | 0 => some 1
  | 1 => some 2
  | 2 => some 3
  | 3 => some 4
  | 5 => some 5
  | 6 => some 6
  | 7 => some 7
  | _ => none

/-- The atom numbers that `get_atoms` reads from the stored map. -/
def storedAtomIds : List Int :=
  [10118, 10119, 10120, 10121, 10122, 10123, 10124, 10267, 10268, 10270, 10271]

/-- The atom numbers that `get_atoms` computes when it is called, and does not read from the
map: `STORAGE_STATS`, `KEYS_PER_UID` and `CRASH_STATS`. -/
def computedAtomIds : List Int := [10103, 10248, 10125]

/-! ## Arithmetic of the two rounding functions -/

/-- Mathematical rounding increment, the larger of the decade width per bucket and the
minimum increment.
Domain: positive values and nonzero bucket counts; call sites: metrics_store.rs:780-782. -/
def roundLogStep (val buckets minStep : Nat) : Nat :=
  max (10 ^ (Nat.log 10 val + 1) / buckets) minStep

/-- Round to the nearest multiple of the mathematical increment, with ties rounded up.
Domain: positive increments; call sites: metrics_store.rs:783. -/
def roundLogRounded (val buckets minStep : Nat) : Nat :=
  (val + roundLogStep val buckets minStep / 2) / roundLogStep val buckets minStep *
    roundLogStep val buckets minStep

/-- The step of `round_latency` for a millisecond count `ms` (already capped): 5 up to 10 ms, 10
up to 100 ms, and half the largest power of ten at most `ms` above that. -/
def latencyStep (ms : Nat) : Nat :=
  if ms ≤ 10 then 5 else if ms ≤ 100 then 10 else 10 ^ Nat.log 10 ms / 2

/-- The result of `round_latency` for a duration of `n` whole milliseconds: `n` is capped at
`i32::MAX`, then rounded to the nearest multiple of the step, halves rounding up. -/
def roundLatencyNat (n : Nat) : Nat :=
  let ms := min n (2 ^ 31 - 1)
  (ms + latencyStep ms / 2) / latencyStep ms * latencyStep ms

/-- The count that `update_keystore_crash_sysprop` writes: the stored count plus one, or 0 if the
property is absent. -/
def crashCountNext : Option Std.I32 → Result Std.I32
  | none => ok 0#i32
  | some c => c + 1#i32

/-- The value of the decimal digits `ds`, most significant first. -/
def digitsValue (ds : List Char) : Nat :=
  ds.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0

/-- What `str::parse::<i32>` makes of a text: the number when the text is an optional `+` or `-`
followed by at least one ASCII digit and nothing else, and the number is in the `i32` range;
`none` (an error) otherwise (an empty text, a sign alone, any other character, white space, or a
number out of range). Leading zeros are allowed. Source: `core/src/num/mod.rs`,
`i32::from_str_radix` with radix 10. -/
def parseI32 (s : String) : Option Int :=
  let (neg, ds) : Bool × List Char := match s.toList with
    | '+' :: t => (false, t)
    | '-' :: t => (true, t)
    | t => (false, t)
  let v : Int := if neg then -(digitsValue ds : Int) else (digitsValue ds : Int)
  if ds ≠ [] ∧ ds.all Char.isDigit ∧ -2 ^ 31 ≤ v ∧ v < 2 ^ 31 then some v else none

/-- What `read_keystore_crash_count` makes of the value `p` of the property `keystore.crash_count`
that a read returned: `some none` for an absent property, `some (some c)` for a text that
`str::parse::<i32>` reads as `c`, and `none` (an error) for a text that it rejects
(metrics_store.rs:850-856). -/
def crashCountOf : Option String → Option (Option Int)
  | none => some none
  | some t => (parseI32 t).map some

/-! ## Assumptions about external functions

Each assumption is a `Prop` over the function as a parameter. The closed `...Spec` instance
applies it to the extracted symbol. The power assumptions cover base 10 and the exponents that
the callers reach. -/

/-- Assumption about an external function `ilog10` on `u64`: for a positive argument it returns
`⌊log₁₀ v⌋` and does not panic. Nothing is assumed for 0, where Rust panics. Source:
`core/src/num/uint_macros.rs`, `ilog10` (panics only for 0).
Domain: positive arguments; call sites: metrics_store.rs:780 (through `U64Ilog10Spec`). -/
def U64Ilog10Assumption (ilog10 : Std.U64 → Result Std.U32) : Prop :=
  ∀ v : Std.U64, 0 < v.val → ∃ e, ilog10 v = ok e ∧ e.val = Nat.log 10 v.val

/-- Closed instance of `U64Ilog10Assumption` for `u64::ilog10` (record id
`ks2-ext-core-num-u64-ilog10`).
Domain: positive arguments (the rounding branch of `round_logarithmic`, `val` above the
threshold); call sites: metrics_store.rs:780. -/
def U64Ilog10Spec : Prop := U64Ilog10Assumption u64Ilog10

/-- Assumption about an external function `pow` on `u64`, for base 10 and the exponents 1 to 20
(the exponents `round_logarithmic` reaches). If `10^e` fits in a `u64` the call returns it. If it
does not fit, the checked multiplication panics, represented by Aeneas as `fail .integerOverflow`.
The recorded Android target enables integer overflow checks. Source: `core/src/num/uint_macros.rs`,
`pow`.
Domain: base 10 and the exponents 1 to 20; call sites: metrics_store.rs:781 (through
`U64PowSpec`). -/
def U64PowTenAssumption (pow : Std.U64 → Std.U32 → Result Std.U64) : Prop :=
  ∀ e : Std.U32, 1 ≤ e.val → e.val ≤ 20 →
    (10 ^ e.val < 2 ^ 64 → ∃ r, pow 10#u64 e = ok r ∧ r.val = 10 ^ e.val) ∧
    (2 ^ 64 ≤ 10 ^ e.val → pow 10#u64 e = fail .integerOverflow)

/-- Closed instance of `U64PowTenAssumption` for `u64::pow` (record id
`ks2-ext-core-num-u64-pow`).
Domain: base 10 and the exponents 1 to 20; call sites: metrics_store.rs:781. -/
def U64PowSpec : Prop := U64PowTenAssumption u64Pow

/-- Assumption about an external function `ilog10` on `u32`: for an argument of at least 101 (the
values that `round_latency` passes) it returns `⌊log₁₀ v⌋` and does not panic. Source:
`core/src/num/uint_macros.rs`, `ilog10`.
Domain: arguments of at least 101; call sites: metrics_store.rs:798 (through `U32Ilog10Spec`). -/
def U32Ilog10Assumption (ilog10 : Std.U32 → Result Std.U32) : Prop :=
  ∀ v : Std.U32, 101 ≤ v.val → ∃ e, ilog10 v = ok e ∧ e.val = Nat.log 10 v.val

/-- Closed instance of `U32Ilog10Assumption` for `u32::ilog10` (record id
`ks2-ext-core-num-u32-ilog10`).
Domain: arguments of at least 101 (the last branch of `round_latency`); call sites:
metrics_store.rs:798. -/
def U32Ilog10Spec : Prop := U32Ilog10Assumption u32Ilog10

/-- Assumption about an external function `pow` on `u32`, for base 10 and the exponents 2 to 9
(the exponents `round_latency` reaches). The call returns `10^e` and does not panic. Source:
`core/src/num/uint_macros.rs`, `pow` (`10^9 < 2^32`).
Domain: base 10 and the exponents 2 to 9; call sites: metrics_store.rs:798 (through
`U32PowSpec`). -/
def U32PowTenAssumption (pow : Std.U32 → Std.U32 → Result Std.U32) : Prop :=
  ∀ e : Std.U32, 2 ≤ e.val → e.val ≤ 9 → ∃ r, pow 10#u32 e = ok r ∧ r.val = 10 ^ e.val

/-- Closed instance of `U32PowTenAssumption` for `u32::pow` (record id
`ks2-ext-core-num-u32-pow`).
Domain: base 10 and the exponents 2 to 9; call sites: metrics_store.rs:798. -/
def U32PowSpec : Prop := U32PowTenAssumption u32Pow

/-- Assumption about an external function `as_millis`, over the observation `millis` of a
duration as a whole number of milliseconds, for a duration whose observed number fits in a `u128`:
the call does not panic and returns that number. The premise is the range of the result type;
every `Duration` meets it (at most `u64::MAX` seconds, so fewer than `2^75` milliseconds), so it
leaves out only values that an observation `millis` admits and no `Duration` has.
Source: `core/src/time.rs`, `Duration::as_millis` (`secs * 1000 + nanos / 1_000_000` as a `u128`,
which cannot overflow: a duration has at most `u64::MAX` seconds).
Domain: durations whose observed number of milliseconds is at most `u128::MAX`; call sites:
metrics_store.rs:794 (through `DurationAsMillisSpec`). -/
def DurationAsMillisAssumption (millis : core.time.Duration → Nat)
    (as_millis : core.time.Duration → Result Std.U128) : Prop :=
  ∀ d, millis d ≤ Std.U128.max → ∃ m, as_millis d = ok m ∧ m.val = millis d

/-- Closed instance of `DurationAsMillisAssumption` for `Duration::as_millis` (record id
`ks2-ext-core-time-duration-as-millis`).
Domain: durations whose observed number of milliseconds is at most `u128::MAX` (every `Duration`);
call sites: metrics_store.rs:794. -/
def DurationAsMillisSpec (millis : core.time.Duration → Nat) : Prop :=
  DurationAsMillisAssumption millis durationAsMillis

/-- `anyhow::__private::format_err`: the shared assumption about this external function,
`ExternalsMore.AnyhowFormatErrSpec`: an error that the call returns has the class `other`. The
statement takes the outcome of its call on the literal as a hypothesis.
Domain: errors that the call returns; call sites: metrics_store.rs:152. -/
abbrev AnyhowFormatErrSpec (root : anyhow.Error → ErrRoot) : Prop :=
  ExternalsMore.AnyhowFormatErrSpec root

/-- `anyhow::__private::must_use` never panics and returns its argument: the shared assumption about
this external function, `ExternalsMore.AnyhowMustUseSpec` (record id
`ks2-ext-anyhow-private-must-use`, one closed assumption for every file).
Domain: every `anyhow::Error`; call sites: all translated uses (not restricted). -/
abbrev AnyhowMustUseSpec : Prop := ExternalsMore.AnyhowMustUseSpec

/-- `anyhow::Error::msg` at `String`: the shared assumption about this external function,
`DatabaseKeystoreDb.AnyhowErrorMsgSpec`. The call never panics and the error it returns comes
from a message, so its class under `root` is `other`.
Domain: every `String`;
call sites: all translated uses (not restricted). -/
abbrev AnyhowErrorMsgStringSpec (root : anyhow.Error → ErrRoot) : Prop :=
  DatabaseKeystoreDb.AnyhowErrorMsgSpec root

/-! ## The map of counted atoms

`get_atoms` reads the inner map of one atom number through `HashMap::iter`, `Iterator::map` and
`collect`. The observation `entries` lists the pairs of an inner map in the order in which its
iterator yields them, and `seqOf` lists the pairs that an iterator has still to yield. -/

section AtomMaps

open android_security_metrics.aidl.android.security.metrics
open KeystoreAtomPayload.KeystoreAtomPayload.Insts.CoreCloneClone renaming clone → payloadClone
open metrics_store.MetricsStore.get_atoms.closure.closure.Insts renaming
  CoreOpsFunctionFnMutTuplePairShared0KeystoreAtomPayloadShared1I32KeystoreAtom →
    atomClosureFnMut
open Iter.Insts renaming
  CoreIterTraitsIteratorIteratorPairSharedAKSharedAV → atomIterInst

/-- The key type of an inner map: an atom payload. -/
abbrev AtomPayload : Type := KeystoreAtomPayload.KeystoreAtomPayload

/-- An atom with its count. -/
abbrev Atom : Type := KeystoreAtom.KeystoreAtom

/-- The inner map type: payloads with their counts. -/
abbrev AtomMap : Type :=
  HashMap AtomPayload Std.I32 RandomState
    alloc.alloc.Global

/-- The iterator type of an inner map. -/
abbrev AtomIter : Type := Iter AtomPayload Std.I32

/-- Assumption about an external function `HashMap::iter` on an inner map. It never panics. The
iterator it returns yields the pairs `entries m`, once each, in this order. Source:
`std/src/collections/hash/map.rs`, `HashMap::iter` (an iterator over the table, no allocation).
The map type `M` and the iterator type `I` are parameters of the shape only; the closed instance
`HashMapIterSpec` fixes the inner map and its iterator.
Domain: every inner map of the closed instance;
call sites: all translated uses (not restricted). -/
def HashMapIterAssumption {M I : Type} (entries : M → List (AtomPayload × Std.I32))
    (seqOf : I → List (AtomPayload × Std.I32))
    (iter : M → Result I) : Prop :=
  ∀ m, ∃ it, iter m = ok it ∧ seqOf it = entries m

/-- Closed instance of `HashMapIterAssumption` for `HashMap::iter` (record id
`ks2-ext-std-collections-hash-map-hashmap-iter`).
Domain: every inner map;
call sites: all translated uses (not restricted). -/
def HashMapIterSpec (entries : AtomMap → List (AtomPayload × Std.I32))
    (seqOf : AtomIter → List (AtomPayload × Std.I32)) : Prop :=
  HashMapIterAssumption entries seqOf HashMap.iter

/-- Assumption about an external function `Iterator::map` at the iterator of an inner map and the
closure of `get_atoms`. It never panics and pairs the iterator with the closure. Source:
`core/src/iter/traits/iterator.rs`, `Iterator::map` (`Map::new(self, f)`).
Domain: the closed instance; call sites: metrics_store.rs:172 (through `IteratorMapSpec`). -/
def IteratorMapAssumption
    (map : AtomIter → Unit → Result (Map AtomIter Unit)) : Prop :=
  ∀ it : AtomIter, map it () = ok ⟨it, ()⟩

/-- Closed instance of `IteratorMapAssumption` for `Iterator::map` (record id
`ks2-ext-core-iter-traits-iterator-iterator-map-default`).
Domain: the inner closure of `get_atoms`; call sites: metrics_store.rs:172. -/
def IteratorMapSpec : Prop :=
  IteratorMapAssumption
    (iteratorMapDefault (atomIterInst AtomPayload Std.I32)
      atomClosureFnMut)

/-- The shape of the assumption about an external function `Map::next` at an iterator of type `I`
and the closure of `get_atoms`; the closed instance `MapNextSpec` fixes `I` to the iterator of an
inner map (`HashMap::iter`, which is fused). If the iterator has nothing left, `next` returns
`none` and an iterator that still has nothing left (the iterator of a `HashMap` is fused).
Otherwise, if the closure gives `a` for the next pair `p`, `next` returns `a` and the iterator that
has the rest still to yield; if the closure fails, `next` fails with the same error.
Source: `core/src/iter/adapters/map.rs`, `Map::next`, and `std/src/collections/hash/map.rs`,
`FusedIterator for Iter`.
Domain: the closed instance; call sites: metrics_store.rs:176 (through `collect` and
`MapNextSpec`). -/
def MapNextAssumption {I : Type} (seqOf : I → List (AtomPayload × Std.I32))
    (next : Map I Unit →
      Result (Option Atom × Map I Unit)) : Prop :=
  ∀ it : I,
    (seqOf it = [] → ∃ it', next ⟨it, ()⟩ = ok (none, ⟨it', ()⟩) ∧ seqOf it' = []) ∧
    (∀ p rest a, seqOf it = p :: rest → atomClosureFnMut.call_mut () p = ok (a, ()) →
      ∃ it', next ⟨it, ()⟩ = ok (some a, ⟨it', ()⟩) ∧ seqOf it' = rest) ∧
    (∀ p rest err, seqOf it = p :: rest → atomClosureFnMut.call_mut () p = fail err →
      next ⟨it, ()⟩ = fail err)

/-- Closed instance of `MapNextAssumption` for `Map::next` (record id
`ks2-ext-core-iter-adapters-map-map-insts-coreitertraitsiteratoriterator-next`).
Domain: the iterator of an inner map and the inner closure of `get_atoms`; call sites:
metrics_store.rs:176 (through `collect`). -/
def MapNextSpec (seqOf : AtomIter → List (AtomPayload × Std.I32)) : Prop :=
  MapNextAssumption seqOf
    (mapNext
      (atomIterInst AtomPayload Std.I32) atomClosureFnMut)

/-- Assumption about an external function `clone` on an atom payload: it never panics and returns
an equal value. Source: the generated `KeystoreAtomPayload` derives `Clone`, which clones each
field (fvs-harness/aidl/android_security_metrics/src/lib.rs:324-341). Idealisation: allocation
never fails.
Domain: every payload;
call sites: all translated uses (not restricted). -/
def AtomPayloadCloneAssumption (clone : AtomPayload → Result AtomPayload) : Prop :=
  ∀ p, clone p = ok p

/-- Closed instance of `AtomPayloadCloneAssumption` for `Clone::clone` of the AIDL parcelable
`android_security_metrics::KeystoreAtomPayload`.
Domain: every payload;
call sites: all translated uses (not restricted). -/
def AtomPayloadCloneSpec : Prop :=
  AtomPayloadCloneAssumption payloadClone

open metrics_store.MetricsStore.get_atoms.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0HashMapKeystoreAtomPayloadI32RandomStateGlobalResultVecKeystoreAtomError
    → mapClosureFnOnce

/-- Assumption about an external function `Option::map_or`, for a closure whose call is
`call_once` and a default of the form `Ok v`. For `None` it returns the default value and drops
the closure, which is stated only for a closure type in `ExternalsMore.DropSafe`. For `Some x` it
returns what the closure gives for `x` and drops the default, which is stated only for a default
`Ok v` with `v` of a type in `DropSafe` (an `Err` default could hold an error whose destructor runs
other code). The call itself does not panic.
Domain: closure types in `DropSafe`, and defaults `Ok v` with `v` of a type in `DropSafe`;
call sites: metrics_store.rs:167 (through `OptionMapOrSpec`). -/
def OptionMapOrAssumption {T V E F : Type}
    (call_once : F → T → Result (core.result.Result V E))
    (map_or : Option T → core.result.Result V E → F → Result (core.result.Result V E)) : Prop :=
  (ExternalsMore.DropSafe F → ∀ d f, map_or none d f = ok d) ∧
    (ExternalsMore.DropSafe V → ∀ x (v : V) f, map_or (some x) (.Ok v) f = call_once f x)

/-- Closed instance of `OptionMapOrAssumption` for `Option::map_or` at the closure that
`get_atoms` passes (record id `ks2-ext-core-option-option-map-or`). The closure captures nothing
(`DropSafe.captureless`) and the default is `Ok(Vec::<KeystoreAtom>::new())`
(`DropSafe.keystoreAtoms`).
Domain: the closure and the default of `get_atoms`; call sites: metrics_store.rs:167. -/
def OptionMapOrSpec : Prop :=
  OptionMapOrAssumption mapClosureFnOnce.call_once (optionMapOr mapClosureFnOnce)

/-- The type of the outer map of the store: atom numbers with their inner maps. -/
abbrev AtomStore : Type :=
  HashMap Std.I32 AtomMap RandomState
    alloc.alloc.Global

open RandomState.Insts renaming
  CoreHashBuildHasherDefaultHasher → buildHasher in
open AtomID.AtomID.Insts renaming CoreCmpEq → atomIdEq, CoreHashHash → atomIdHash in
/-- The call of `HashMap::get` on the outer map, with the instances that `get_atoms` passes. -/
noncomputable abbrev getAtom (hm : AtomStore) (atom_id : Std.I32) : Result (Option AtomMap) :=
  HashMap.get atomIdEq atomIdHash buildHasher
    (borrowBlanket Std.I32) atomIdHash atomIdEq hm atom_id

end AtomMaps

section InsertAtomPath
open android_security_metrics.aidl.android.security.metrics
open std.sync.poison.mutex
open MutexGuard.Insts.CoreOpsDerefDerefMut renaming deref_mut → guardDerefMut
open RandomState.Insts renaming
  CoreHashBuildHasherDefaultHasher → buildHasher, CoreDefaultDefault → randomStateDefault
open EntryAKVGlobal renaming or_default → entryOrDefault
open HashMapKVSGlobal.Insts renaming CoreDefaultDefault → hashMapDefault
open AtomID.AtomID.Insts renaming CoreCmpEq → atomIdEq, CoreHashHash → atomIdHash
open KeystoreAtomPayload.KeystoreAtomPayload.Insts renaming
  CoreCmpEq → payloadEq, CoreHashHash → payloadHash

/-- `m.entry(key)` in `insert_atom` gives a vacant entry: `key` is new in the inner map `m`. -/
def AtomEntryVacant (m : AtomMap) (key : AtomPayload) : Prop :=
  HashMap.entry payloadEq payloadHash buildHasher m key ⦃ (e, _eb) => ∃ v, e = Entry.Vacant v ⦄

/-- `*m.entry(key).or_insert(0) += 1` in `insert_atom` returns: the count is below `i32::MAX`. -/
def AtomIncrementReady (m : AtomMap) (key : AtomPayload) : Prop :=
  HashMap.entry payloadEq payloadHash buildHasher m key ⦃ (e, _eb) =>
  Entry.or_insert e 0#i32 ⦃ (c, _cb) => c.val < 2 ^ 31 - 1 ⦄ ⦄

/-- The overflow branch of `insert_atom`, from the guard `g` on, returns for `atom_id`. -/
def OverflowAtomInsertReady (atom_id : Std.I32) (g : MutexGuard AtomStore) : Prop :=
  guardDerefMut g ⦃ (hm2, _dmb2) =>
  AtomID.AtomID.KEYSTORE2_ATOM_WITH_OVERFLOW ⦃ (ai : Std.I32) =>
  HashMap.entry atomIdEq atomIdHash buildHasher hm2 ai ⦃ (e2, _eb2) =>
  entryOrDefault (hashMapDefault AtomPayload Std.I32 randomStateDefault) e2 ⦃ (m2, _odb2) =>
  HashMap.len m2 ⦃ (i1 : Std.Usize) =>
    (i1.val < 250 →
      AtomIncrementReady m2 (.Keystore2AtomWithOverflow { atom_id := atom_id })) ∧
    (250 ≤ i1.val →
      AtomEntryVacant m2 (.Keystore2AtomWithOverflow { atom_id := atom_id }) ∧
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::metrics_store") log.Level.Error) ⦄ ⦄ ⦄ ⦄ ⦄

end InsertAtomPath

/-! ## The opaque keystore2 functions that `get_atoms` calls

The translation keeps `read_keystore_crash_count`, `pull_storage_stats` and `pull_keys_per_uid`
opaque. Each contract below says what a returned value is, from the source of the function, and
only as much as the statements need. -/

section Contracts
open android_security_metrics.aidl.android.security.metrics
open KeystoreAtom.KeystoreAtom.Insts.CoreDefaultDefault renaming default → atomDefault
open rustutils.android.system_properties renaming PropertyWatcherError → PropWatchErr

/-- The shape of an assumption about an external function, over the `default` of `KeystoreAtom`:
the call never panics and returns an atom whose `count` is 0. Its payload is not stated: the
caller replaces it.
Domain: the closed instance; call sites: metrics_store.rs:150 (through
`KeystoreAtomDefaultSpec`). -/
def KeystoreAtomDefaultAssumption (default : Result Atom) : Prop :=
  ∃ ka, default = ok ka ∧ ka.count = 0#i32

/-- Assumption about an external function: `Default::default` of the AIDL parcelable
`android_security_metrics::KeystoreAtom`.
It is `KeystoreAtomDefaultAssumption` at the extracted symbol. Source: the generated code of
KeystoreAtom.aidl (fvs-harness/aidl/android_security_metrics/src/lib.rs:315-321: `count` is
`Default::default()`, 0 for an `i32`).
Domain: the one call; call sites: metrics_store.rs:150 (`..Default::default()` in `get_atoms`). -/
def KeystoreAtomDefaultSpec : Prop := KeystoreAtomDefaultAssumption atomDefault

/-- Unproved assumption about keystore2 code: `read_keystore_crash_count` (metrics_store.rs:850-856)
(the shape of the contract, over a function parameter),
over the classifier `root`, the property read `read` and the function
`f`. When the read of `keystore.crash_count` returns `x`, the call returns, and:
* an absent property gives `Ok(None)`;
* a text that `str::parse::<i32>` reads as `c` (`crashCountOf`) gives `Ok(Some(c))`;
* a text that it rejects gives an error whose root cause is the `ParseIntError`, which is none of
  the classified types (`other`);
* a failed read gives an error whose root cause is of class `other`: the `PropertyWatcherError`,
  or the source of the two variants that have one in rustutils at android-17.0.0_r1
  (`BadNameError` holds a `NulError`, `BadCString` a `Utf8Error`, both `#[from]`), none of which
  is a classified type.
Once the read has returned, the call parses, converts the error with `From` and adds a context
message, none of which panics. Idealisation: allocation never fails.
Intent: the doc comments of `read_keystore_crash_count` (metrics_store.rs:849) and of its caller
`update_keystore_crash_sysprop` (metrics_store.rs:813-815: when the property is absent the count
is 0, when it is present it is incremented); the caller `get_atoms` (metrics_store.rs:143-153).
Domain: runs in which the property read returns; call sites: metrics_store.rs:145, 817. -/
def ReadKeystoreCrashCountAssumption {Err : Type} (root : Err → ErrRoot)
    (read : Str → Result (core.result.Result (Option String) PropWatchErr))
    (f : Result (core.result.Result (Option Std.I32) Err)) : Prop :=
  ∀ x, read metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY = ok x → ∃ r, f = ok r ∧
    match x with
    | .Ok p => (∀ c, crashCountOf p = some c → ∃ o, r = .Ok o ∧ o.map (·.val) = c) ∧
        (crashCountOf p = none → ∃ e, r = .Err e ∧ root e = ErrRoot.other)
    | .Err _ => ∃ e, r = .Err e ∧ root e = ErrRoot.other

/-- Unproved assumption about keystore2 code: `read_keystore_crash_count` (record
`ks2-ext-metrics-store-read-keystore-crash-count`), the contract
`ReadKeystoreCrashCountAssumption` at the opaque function, with the extracted property read
`rustutils::android::system_properties::read` (one read per statement, idealisation I3).
Intent: metrics_store.rs:849, 813-815, 143-153.
Domain: runs in which the property read returns; call sites: metrics_store.rs:145, 817. -/
def ReadKeystoreCrashCountContract (root : anyhow.Error → ErrRoot) : Prop :=
  ReadKeystoreCrashCountAssumption root rustutils.android.system_properties.read
    metrics_store.read_keystore_crash_count

open rustutils.android.system_properties renaming read → readProperty, write → writeProperty in
/-- Once the crash count reads as `o`: `o + 1`, `to_string`, `deref` and the write return. -/
def CrashCountUpdateContract : Prop :=
  (∀ (p : Option String) (o : Option Std.I32),
    readProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok p) →
    crashCountOf p = some (o.map (·.val)) → crashCountNext o ⦃ fun _ => True ⦄) ∧
  (∀ (p : Option String) (o : Option Std.I32) (n : Std.I32),
    readProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok p) →
    crashCountOf p = some (o.map (·.val)) → crashCountNext o = ok n →
    ExternalsMore.ToStringSpec ∧ ExternalsMore.StringDerefSpec) ∧
  (∀ (p : Option String) (o : Option Std.I32) (n : Std.I32),
    readProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok p) →
    crashCountOf p = some (o.map (·.val)) → crashCountNext o = ok n →
    ∀ s1 : Str, s1.val = ExternalsMore.utf8Bytes (ExternalsMore.decimal n.val) →
      writeProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY s1 ⦃ fun _ => True ⦄)

open rustutils.android.system_properties renaming read → readProperty, write → writeProperty in
/-- The read of `keystore.crash_count` fails, or `str::parse::<i32>` rejects its text. -/
def CrashCountReadOrParseFailed : Prop :=
  (∃ x, readProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Err x)) ∨
  (∃ (p : Option String), readProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok p) ∧
    crashCountOf p = none)

open rustutils.android.system_properties renaming read → readProperty, write → writeProperty in
/-- The crash count reads as `o`, `o + 1` gives `n`, and the write of the text of `n` fails. -/
def CrashCountWriteFailed : Prop :=
  ∃ (p : Option String) (o : Option Std.I32) (n : Std.I32) (s1 : Str) (e : PropWatchErr),
    readProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok p) ∧
    crashCountOf p = some (o.map (·.val)) ∧ crashCountNext o = ok n ∧
    s1.val = ExternalsMore.utf8Bytes (ExternalsMore.decimal n.val) ∧
    writeProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY s1 = ok (.Err e)

/-- The storage types that `pull_storage_stats` reads, in its order (metrics_store.rs:616-629):
`DATABASE` (15), the tables and indexes 1 to 10, `AUTH_TOKEN` (11), then 12 and 13, numbered as
in Storage.aidl. Each type is read once. -/
def pulledStorageTypes : List Storage.Storage :=
  [15#i32, 1#i32, 2#i32, 3#i32, 4#i32, 5#i32, 6#i32, 7#i32, 8#i32, 9#i32, 10#i32, 11#i32, 12#i32,
    13#i32]

/-- The atoms that `pull_storage_stats` returns for the outcomes `stat` of its reads: in the order
of `pulledStorageTypes`, for each storage type `t` whose read succeeded with the sizes
`stat t = some (size, unused)`, one atom `StorageStats { storage_type: t, size, unused_size }`
with the count 0. The storage type of the atom is the type that was read; only the two sizes come
from the read. A type whose read failed (`stat t = none`) adds nothing. -/
def storageAtoms (stat : Storage.Storage → Option (Std.I32 × Std.I32)) : List Atom :=
  pulledStorageTypes.filterMap fun t =>
    (stat t).map fun p =>
      ({ payload := KeystoreAtomPayload.KeystoreAtomPayload.StorageStats
           { storage_type := t, size := p.1, unused_size := p.2 },
         count := 0#i32 } : Atom)

/-- Unproved assumption about keystore2 code: `pull_storage_stats` (metrics_store.rs:601-632)
(the shape of the contract, over a function parameter),
over the observation `stat` and the function `f`. `stat t` is the
outcome of the read `db.get_storage_stat(t)` that the call makes for the storage type `t` on the
thread's database (one read per type, idealisation I3): `some (size, unused)` when it returned
`Ok(s)` with `s.size = size` and `s.unused_size = unused`, `none` when it returned an error. When
the call returns `r`, `r` is `Ok(v)` with `v` the atoms `storageAtoms stat`: each read that
succeeded adds one atom of the storage type that was read, with the two sizes it returned and the
count 0, in the order of `pulledStorageTypes`; a failed read is logged and adds nothing. So the
storage types of the atoms are distinct, and each names the read that gave its sizes. The call
returns no error. A run that panics (the thread's database cannot be initialised or is already
borrowed, a watch point panics) does not return and is not stated. The sizes themselves are SQLite
state (the page counts of the schema, `dbstat`) or the size of the auth token table, which the
model does not represent: they stay observed.
Intent: the code of the function (metrics_store.rs:603-613: the closure `append` logs a failed
read and adds nothing; 616-629: one read per storage type, in this order; the function ends with
`Ok(atom_vec)`); the code of the read (database.rs:1226, 1229-1238, 1240-1252, 1290-1299: the
result of `get_storage_stat(t)` has the storage type `t`, `DATABASE` for the total size); the
caller `get_atoms` (metrics_store.rs:133-138) and IKeystoreMetrics.aidl:27-38 (an array of atoms;
errors are reported as service specific errors).
Domain: runs that return (Rust also calls it at maintenance.rs:456, in `dump_state`, which the
translation keeps opaque, so no translated call); call sites: metrics_store.rs:137. -/
def PullStorageStatsAssumption {Err : Type} (stat : Storage.Storage → Option (Std.I32 × Std.I32))
    (f : Result (core.result.Result (alloc.vec.Vec Atom) Err)) : Prop :=
  ∀ r, f = ok r → ∃ v, r = .Ok v ∧ v.val = storageAtoms stat

/-- Unproved assumption about keystore2 code: `pull_storage_stats` (record
`ks2-ext-metrics-store-pull-storage-stats`), the contract `PullStorageStatsAssumption` at the
opaque function: one atom of the storage type that was read, with its two observed sizes, per
successful read, in the order of `pulledStorageTypes`.
Intent: metrics_store.rs:603-613, 616-629, 133-138; database.rs:1226, 1229-1238, 1240-1252,
1290-1299; IKeystoreMetrics.aidl:27-38.
Domain: runs that return (Rust also calls it at maintenance.rs:456, in `dump_state`, which the
translation keeps opaque, so no translated call); call sites: metrics_store.rs:137. -/
def PullStorageStatsContract (stat : Storage.Storage → Option (Std.I32 × Std.I32)) : Prop :=
  PullStorageStatsAssumption stat metrics_store.pull_storage_stats

/-- The atom `a` is the one that `pull_keys_per_uid` makes of the row `(uid, count)`:
`KeysPerUid { uid, key_count }` with the count 0, where `key_count` is `count`, or `i32::MAX` when
`count` does not fit in an `i32` (metrics_store.rs:643-650). -/
def KeysPerUidAtomOf (row : Std.I32 × Std.Usize) (a : Atom) : Prop :=
  a.count = 0#i32 ∧ ∃ k : Std.I32,
    a.payload =
      KeystoreAtomPayload.KeystoreAtomPayload.KeysPerUid { uid := row.1, key_count := k } ∧
    k.val = ((min row.2.val (2 ^ 31 - 1) : Nat) : Int)

/-- Stored `namespace` cell of a `persistent.keyentry` row, with its SQLite storage class, for
SQLite `GROUP BY namespace` and for the `i32` decoding by `rusqlite` (database.rs:1046-1053,
1321-1339).
* `null`: SQL `NULL` (all NULLs form one group and fail `i32` decoding).
* `int z`: an INTEGER holding `z` (it decodes as `i32` when `z` fits in an `i32`).
* `realInt z`: a REAL whose numeric value is exactly the integer `z`. SQLite groups it with
  `int z` by numeric equality (the metrics counting rule), but `rusqlite`'s `FromSql for i32`
  rejects a REAL with `InvalidType`.
* `other tag`: any other SQLite value (non-integral REAL, TEXT, BLOB), with distinct `tag` values
  for SQLite-distinct values (all fail `i32` decoding). -/
inductive SqlNamespace where
  | null
  | int (z : Int)
  | realInt (z : Int)
  | other (tag : Nat)
deriving DecidableEq

/-- The group of a stored `namespace` cell under SQLite `GROUP BY namespace` (database.rs:1323):
an INTEGER `z` and an integral REAL `z.0` are in the one numeric group `num z`, and `NULL` and each
`other tag` form their own groups. -/
inductive SqlNamespaceGroup where
  | null
  | num (z : Int)
  | other (tag : Nat)
deriving DecidableEq

/-- The SQLite `GROUP BY` group of a stored `namespace` cell. -/
def SqlNamespace.groupKey : SqlNamespace → SqlNamespaceGroup
  | .null => .null
  | .int z => .num z
  | .realInt z => .num z
  | .other tag => .other tag

/-- The stored domain and namespace of each keyentry at the query snapshot. Each list
element represents one table row, including rows in any lifecycle state. For `domain`, an INTEGER
or a REAL whose numeric value is exactly an integer gives `some` of that integer, and every other
cell gives `none`. For `namespace`, `SqlNamespace` preserves SQL `NULL`, the storage class of
INTEGER and integral REAL values, and distinct other values under SQLite numeric equality with no
text conversion. -/
abbrev KeyEntryDomains := List (Option Int × SqlNamespace)

/-- Count the APP rows of this SQLite `GROUP BY` group before limiting or decoding the results
(database.rs:1320-1339). APP has domain number zero. Equal INTEGER and integral REAL values are in
the same group `num z` and contribute to the same count. -/
def appNamespaceCount (table : KeyEntryDomains) (gk : SqlNamespaceGroup) : Nat :=
  table.countP (fun row => decide (row.1 = some 0 ∧ row.2.groupKey = gk))

/-- Count the APP rows of this `i32` UID before grouping, limiting, or decoding the results
(database.rs:1320-1339). APP has domain number zero. Equal INTEGER and integral REAL values
contribute to the same count. -/
def appKeyCount (table : KeyEntryDomains) (uid : Std.I32) : Nat :=
  appNamespaceCount table (.num uid.val)

/-- One group that `SELECT namespace, COUNT(*) ... GROUP BY namespace ORDER BY COUNT(*) DESC
LIMIT 10` returns (database.rs:1320-1330): its `GROUP BY` group `key`, the stored cell `rep` that
SQLite returns as column 0 for the group (the cell of one APP row of the group), and its
`COUNT(*)` `count`. -/
structure SqlSelectedGroup where
  /-- Normalized `GROUP BY` namespace group key. -/
  key : SqlNamespaceGroup
  /-- Representative stored namespace cell returned by SQLite for this group. -/
  rep : SqlNamespace
  /-- `COUNT(*)` number of APP rows in this group. -/
  count : Nat
deriving DecidableEq

/-- The SQLite groups selected by `WHERE domain = 0 GROUP BY namespace ORDER BY COUNT(*) DESC
LIMIT 10` before Rust decodes any row or tests the threshold `count > 5` (database.rs:1320-1330).
Every group has positive count matching `appNamespaceCount`, its cell `rep` is the stored cell of an
APP row of the group, at most 10 distinct groups are chosen in nonincreasing count order, and any
omitted nonempty APP group is excluded only when 10 groups with counts at least as large were chosen
(ties at the cutoff are unordered). -/
def SqlSelectedGroups (table : KeyEntryDomains) (chosen : List SqlSelectedGroup) : Prop :=
  chosen.length ≤ 10 ∧
    (∀ g ∈ chosen,
      0 < g.count ∧
      g.count = appNamespaceCount table g.key ∧
      (some 0, g.rep) ∈ table ∧
      g.rep.groupKey = g.key) ∧
    chosen.Pairwise (fun a b => b.count ≤ a.count) ∧
    (chosen.map SqlSelectedGroup.key).Nodup ∧
    ∀ gk, 0 < appNamespaceCount table gk → gk ∉ chosen.map SqlSelectedGroup.key →
      chosen.length = 10 ∧ ∀ g ∈ chosen, appNamespaceCount table gk ≤ g.count

/-- Rust decodes a SQL-selected group `g` via `row.get::<_, i32>(0)` and `row.get::<_, usize>(1)`
(database.rs:1333-1334). Both conversions must succeed: the returned cell `g.rep` must be an
INTEGER fitting in `i32` (so `NULL`, out-of-range integers such as `2147483648`, integral REALs
such as `7.0`, and other values fail) and `count` must fit in `usize`. -/
def SqlGroupDecodable (g : SqlSelectedGroup) (row : Std.I32 × Std.Usize) : Prop :=
  g.rep = .int row.1.val ∧ g.count = row.2.val

/-- Successful output of `per_uid_counts(10, 5)` on `table` for the SQL selection `chosen`: SQLite
selects `chosen` via `ORDER BY COUNT(*) DESC LIMIT 10`, the returned cell of every chosen group
(even those with count at most 5) decodes as `(uid : i32, count : usize)`, and Rust retains those
with `5 < count` in the same order. When the returned cell of any chosen group fails to decode (for
example `NULL`, an integer outside `i32`, or an integral REAL), no decoded list exists, so
`SqlRowsAt` is unsatisfiable and the whole query must fail. -/
def SqlRowsAt (table : KeyEntryDomains) (chosen : List SqlSelectedGroup)
    (rows : List (Std.I32 × Std.Usize)) : Prop :=
  SqlSelectedGroups table chosen ∧
    ∃ decoded,
      List.Forall₂ SqlGroupDecodable chosen decoded ∧
      rows = decoded.filter (fun row => decide (5 < row.2.val))

/-- Successful output of `per_uid_counts(10, 5)` on `table` for some SQL selection (`SqlRowsAt`).
On a table whose APP groups are all REAL, every selection fails to decode, so no successful output
exists. -/
def KeysPerUidRows (table : KeyEntryDomains) (rows : List (Std.I32 × Std.Usize)) : Prop :=
  ∃ chosen, SqlRowsAt table chosen rows

/-- Successful output of `per_uid_counts(10, 5)` on `table` for the SQL selection `selected` that
the query execution produced (`SqlRowsAt`). On a group with both INTEGER and integral REAL cells,
the selection fixes which cell SQLite returned, so the output decodes only when that cell is the
INTEGER one. -/
def ObservedUidRows (table : KeyEntryDomains) (selected : Option (List SqlSelectedGroup))
    (rows : List (Std.I32 × Std.Usize)) : Prop :=
  ∃ chosen, selected = some chosen ∧ SqlRowsAt table chosen rows

/-- The callback argument supplied by the thread-local key during this metrics pull
(metrics_store.rs:637, idealisation I3). An access that supplies no cell is observed as
`none`. -/
noncomputable opaque keysPerUidCallbackCell :
    std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
    Option (core.cell.RefCell database.KeystoreDB) := Classical.choice inferInstance

/-- The thread-local access and query observed during one metrics pull (metrics_store.rs:635-641).
The record describes the borrow, the returned query and the SQL selection of that query execution.
The pull contract selects the record whose key and cell agree with the independently observed
callback argument. -/
structure KeysPerUidQuery where
  /-- Thread-local key backing `globals::DB`. -/
  key : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB)
  /-- `RefCell<KeystoreDB>` supplied to the thread-local callback. -/
  cell : core.cell.RefCell database.KeystoreDB
  /-- Borrowed `KeystoreDB` value on which `per_uid_counts` runs. -/
  db : database.KeystoreDB
  borrowed : ∃ rm back f₁ f₂, globals.DB = ok key ∧
    core.cell.RefCell.borrow_mut cell = ok (rm, back) ∧
    core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut rm = ok (db, f₁, f₂)
  /-- Result returned by `KeystoreDB::per_uid_counts db 10 5`. -/
  outcome : core.result.Result (alloc.vec.Vec (Std.I32 × Std.Usize)) anyhow.Error
  returned : ∃ db', database.KeystoreDB.per_uid_counts db 10#usize 5#usize = ok (outcome, db')
  /-- The ordered groups that SQLite selected in this query execution, before `Row::get` and the
  test `count > 5` (database.rs:1320-1339), or `none` when SQLite produced no selection. -/
  selected : Option (List SqlSelectedGroup)

/-- `sqlOwn c` observes how SQLite resolves and runs the statement prepared by
`per_uid_counts` on connection `c` in the transaction that supplies the observed rows
(database.rs:1318-1339). SQLite evaluates this statement through the database file's
current schema. The name `persistent.keyentry` resolves to the ordinary keystore table, `domain`
and `namespace` resolve to its stored columns, and SQLite uses its built-in comparisons and
`COUNT(*)`. `intact` observes the file at the same read, including agreement between the rows of
that table and its indexes (database.rs:1046-1078). Both observations concern the database before
the statement delivers rows. -/
def KeysPerUidQuery.supported (q : KeysPerUidQuery) (stock sqlOwn : rusqlite.Connection → Prop)
    (intact : database.KeystoreDB → Prop) : Prop :=
  DatabaseKeystoreDb.KeystoreConn stock q.db.conn ∧ sqlOwn q.db.conn ∧ intact q.db

/-- On a successful query the caller maps the returned vector in order. A query error is
logged and replaced by an empty vector (metrics_store.rs:635-644). -/
def keysPerUidRowsOf {E : Type} :
    core.result.Result (alloc.vec.Vec (Std.I32 × Std.Usize)) E → List (Std.I32 × Std.Usize)
  | .Ok v => v.val
  | .Err _ => []

/-- Unproved assumption about keystore2 code: the contract shape for `pull_keys_per_uid`.
Every returning pull maps its query rows to atoms in order. The query keeps counts strictly
above five. A failed query returns no atoms. On a successful query over the supported store,
the counts and the ten highest eligible groups are determined by the independently observed
keyentry table before the read, and the returned rows decode the cells of the SQL selection
`selected` of that query execution (`ObservedUidRows`).
Intent: database.rs:1311-1343, metrics_store.rs:73-79, 139-142, 634-653.
Domain: returning pulls, with the SQL row invariant when the query uses the current keystore
schema on an intact file; call sites: metrics_store.rs:141. -/
def PullKeysPerUidAssumption {K C E Err : Type} (observe : K → Option C) (key : K) (cell : C)
    (outcome : core.result.Result (alloc.vec.Vec (Std.I32 × Std.Usize)) E)
    (table : KeyEntryDomains) (selected : Option (List SqlSelectedGroup)) (supported : Prop)
    (f : Result (core.result.Result (alloc.vec.Vec Atom) Err)) : Prop :=
  observe key = some cell ∧
  ∀ r, f = ok r → ∃ v, r = .Ok v ∧
    (∀ row ∈ keysPerUidRowsOf outcome, 5 < row.2.val) ∧
    (∀ e, outcome = .Err e → v.val = []) ∧
    (∀ queried, outcome = .Ok queried → supported →
      ObservedUidRows table selected queried.val) ∧
    List.Forall₂ KeysPerUidAtomOf (keysPerUidRowsOf outcome) v.val

/-- Unproved assumption about keystore2 code: `pull_keys_per_uid` (record
`ks2-ext-metrics-store-pull-keys-per-uid`). The pull emits one atom for each row of this pull’s
observed query. The correspondence between the Rust closure’s cell and `q.cell` is assumed here.
`keyEntries` observes the domain and namespace of every stored keyentry with its SQLite storage
class (`KeyEntryDomains`) on the borrowed connection in the same transaction snapshot as that
query, before SQL selects its groups. `q.selected` is the selection of groups and returned cells
that SQLite made in that query execution. A successful query decodes every returned cell as an
INTEGER; an integral REAL cell (or `NULL`, or an integer outside `i32`) fails the whole query. A
query error gives an empty vector.
Intent: metrics_store.rs:73-79, 139-142, 634-653 and database.rs:1311-1343.
Domain: returning pulls. For the SQL row invariant, the borrowed keystore connection evaluates this
query through the current keystore schema of the intact file (`q.supported`);
call sites: metrics_store.rs:141. -/
def PullKeysPerUidContract (q : KeysPerUidQuery) (stock sqlOwn : rusqlite.Connection → Prop)
    (intact : database.KeystoreDB → Prop)
    (keyEntries : rusqlite.Connection → KeyEntryDomains) : Prop :=
  PullKeysPerUidAssumption keysPerUidCallbackCell q.key q.cell q.outcome (keyEntries q.db.conn)
    q.selected (q.supported stock sqlOwn intact)
    metrics_store.pull_keys_per_uid

end Contracts

section GetAtoms
open android_security_metrics.aidl.android.security.metrics
open std.sync.poison std.sync.poison.mutex
open MutexGuard.Insts.CoreOpsDerefDeref renaming deref → guardDeref
open rustutils.android.system_properties renaming read → readProperty

/-- `wd::watch(msg)` returns, any point it returns can be dropped, and `pull` holds on return. -/
def ComputedAtomsContract (drops : watchdog_rs.WatchPoint → Prop) (msg : Str) (pull : Prop) :
    Prop :=
  watchdog_helper.watchdog.watch msg
    ⦃ (w : Option watchdog_rs.WatchPoint) => DatabaseKeystoreDb.WatchDropReturns drops w ⦄ ∧
  ∀ w, watchdog_helper.watchdog.watch msg = ok w → pull

/-- Some observed query meets the `pull_keys_per_uid` contract, and `pull_keys_per_uid` returns. -/
def KeysPerUidPullReady : Prop :=
  (∃ (q : KeysPerUidQuery) (stock sqlOwn : rusqlite.Connection → Prop)
      (intact : database.KeystoreDB → Prop)
      (keyEntries : rusqlite.Connection → KeyEntryDomains),
    PullKeysPerUidContract q stock sqlOwn intact keyEntries) ∧
  metrics_store.pull_keys_per_uid ⦃ fun _ => True ⦄

/-- The store calls of `get_atoms` for a stored atom number (lock, `deref`, `get`) return. -/
def StoredAtomsContract (entries : AtomMap → List (AtomPayload × Std.I32))
    (seqOf : AtomIter → List (AtomPayload × Std.I32)) (self : metrics_store.MetricsStore)
    (atom_id : Std.I32) : Prop :=
  (∃ g, Mutex.lock self.metrics_store = ok (.Ok g)) ∧
  (∀ g, Mutex.lock self.metrics_store = ok (.Ok g) →
    guardDeref g ⦃ (hm : AtomStore) => getAtom hm atom_id ⦃ fun _ => True ⦄ ⦄) ∧
  OptionMapOrSpec ∧
  (∀ g hm inner, Mutex.lock self.metrics_store = ok (.Ok g) → guardDeref g = ok hm →
    getAtom hm atom_id = ok (some inner) →
    HashMapIterSpec entries seqOf ∧ IteratorMapSpec ∧ MapNextSpec seqOf ∧
      (∀ it, std.collections.hash.map.HashMap.iter inner = ok it → seqOf it ≠ [] →
        AtomPayloadCloneSpec) ∧
      (entries inner).length ≤ Std.Usize.max)

/-- `get_atoms` for `STORAGE_STATS` returns what `pull_storage_stats` returns. -/
def StorageAtomsOutcome (stat : Storage.Storage → Option (Std.I32 × Std.I32))
    (result : core.result.Result (alloc.vec.Vec Atom) anyhow.Error) : Prop :=
  metrics_store.pull_storage_stats = ok result ∧
    ∃ v, result = .Ok v ∧ v.val = storageAtoms stat

/-- `get_atoms` for `KEYS_PER_UID` returns what `pull_keys_per_uid` returns: one atom per row. -/
def KeysPerUidAtomsOutcome (result : core.result.Result (alloc.vec.Vec Atom) anyhow.Error) :
    Prop :=
  metrics_store.pull_keys_per_uid = ok result ∧
    ∀ q stock sqlOwn intact keyEntries,
      PullKeysPerUidContract q stock sqlOwn intact keyEntries →
      ∃ v, result = .Ok v ∧ List.Forall₂ KeysPerUidAtomOf (keysPerUidRowsOf q.outcome) v.val

/-- `get_atoms` for `CRASH_STATS`: one atom for a count `c`, else an error of root `other`. -/
def CrashAtomsOutcome (root : anyhow.Error → ErrRoot)
    (result : core.result.Result (alloc.vec.Vec Atom) anyhow.Error) : Prop :=
  (∀ (t : String) (c : Int),
    readProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok (some t)) →
    parseI32 t = some c →
    ∃ (v : alloc.vec.Vec Atom) (n : Std.I32), result = .Ok v ∧ n.val = c ∧
      v.val = [{ payload := (KeystoreAtomPayload.KeystoreAtomPayload.CrashStats
        ({ count_of_crash_events := n } : CrashStats.CrashStats)), count := 0#i32 }]) ∧
  (readProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok none) →
    ∃ e, result = .Err e ∧ root e = ErrRoot.other) ∧
  (∀ x, readProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Err x) →
    ∃ e, result = .Err e ∧ root e = ErrRoot.other) ∧
  (∀ (t : String),
    readProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY = ok (.Ok (some t)) →
    parseI32 t = none →
    ∃ e, result = .Err e ∧ root e = ErrRoot.other)

/-- `get_atoms` for a stored atom number: the atoms of its inner map, or none if it has no map. -/
def StoredAtomsOutcome (entries : AtomMap → List (AtomPayload × Std.I32))
    (self : metrics_store.MetricsStore) (atom_id : Std.I32)
    (result : core.result.Result (alloc.vec.Vec Atom) anyhow.Error) : Prop :=
  (∀ g hm, Mutex.lock self.metrics_store = ok (.Ok g) →
    guardDeref g = ok hm → getAtom hm atom_id = ok none →
    ∃ v, result = .Ok v ∧ v.val = []) ∧
  (∀ g hm inner, Mutex.lock self.metrics_store = ok (.Ok g) → guardDeref g = ok hm →
    getAtom hm atom_id = ok (some inner) →
    ∃ v, result = .Ok v ∧
      v.val = (entries inner).map (fun pc => ({ payload := pc.1, count := pc.2 } : Atom)))

end GetAtoms

end Keystore2Verify.MetricsStore
