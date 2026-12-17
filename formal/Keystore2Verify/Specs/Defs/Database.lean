/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Specs.Defs.Globals

/-!
# Definitions for the statements about the types of `database.rs`

The statements cover the items of `database.rs` before line 1000: the metadata maps, the key
entry, `DateTime`, `BootTime`, `AuthTokenEntry` and their derived trait methods. This file holds

* the order of the variants and the lexicographic order of byte sequences, which describe what the
  derived `Ord` and `PartialOrd` return;
* new assumptions about external functions that these statements need. Each is a `Prop`. Nothing
  here is an axiom and nothing is proved.

Observations. `HashMap` is an opaque type. The view `view : HashMap → i64 → Option V` gives the
value stored under a key. The view of a `SystemTime` is the number of nanoseconds since the Unix
epoch (negative before it), and the view of a `Duration` is its number of nanoseconds. A theorem
takes a view once and passes it to every assumption it needs.
-/

open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

namespace Keystore2Verify.Database

open alloc.vec.Vec.Insts.CoreCmpOrd renaming cmp → vecCmp
open Array.Insts.CoreCmpOrd renaming cmp → arrayCmp
open core.option.Option.Insts.CoreDefaultDefault renaming default → optionDefault
open alloc.vec.Vec.Insts.CoreDefaultDefault renaming default → vecDefault
open core.option.Option.Insts.CoreCmpPartialEqOption renaming eq → optionEqFn
open std.hash.random.RandomState.Insts
  renaming CoreHashBuildHasherDefaultHasher → rsBuildHasher, CoreDefaultDefault → rsDefault
open std.hash.random
open core.borrow
open core.ops.function
open core.slice.iter
open core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT renaming any → iterAny
open std.time
open core.time
open core.time.Duration.Insts.CoreCmpPartialOrdDuration renaming partial_cmp → durationPartialCmp
open core.option
open core.num.error
open database.BlobMetaData.Insts renaming CoreCmpPartialEqBlobMetaData → blobMetaDataEqInst
open core.result.Result.Insts.AnyhowContext renaming with_context → withContext
open anyhow.context.ext
open rusqlite.error.Error.Insts renaming CoreErrorError → rusqliteErrorError
open anyhow.kind
open std.collections.hash.set
open std.sync.poison.mutex
open std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut
  renaming deref_mut → guardDerefMut
open alloc.vec.partial_eq.PartialEqVec renaming eq → vecPartialEq
open key_parameter.KeyParameter.Insts renaming CoreCmpPartialEqKeyParameter → keyParameterEq
open I64.Insts.CoreConvertTryFromU128TryFromIntError renaming try_from → i64TryFromU128
open U64.Insts.CoreConvertTryFromI64TryFromIntError renaming try_from → u64TryFromI64


/-! ## Variant order

The derived `PartialOrd` and `Ord` compare the variants by their position in the declaration, then
the fields of equal variants in order. -/

/-- Position of a `KeyType` variant. -/
def keyTypeRank : database.KeyType → Nat
  | .Client => 0
  | .Super => 1

/-- Position of a `KeyLifeCycle` variant. -/
def keyLifeCycleRank : database.KeyLifeCycle → Nat
  | .Existing => 0
  | .Live => 1
  | .Unreferenced => 2

/-- Position of a `BlobState` variant. -/
def blobStateRank : database.BlobState → Nat
  | .Current => 0
  | .Superseded => 1
  | .Orphaned => 2

/-- Position of an `EncryptedBy` variant. -/
def encryptedByRank : database.EncryptedBy → Nat
  | .Password => 0
  | .KeyId _ => 1

/-- Position of a `KeyMetaEntry` variant. -/
def keyMetaEntryRank : database.KeyMetaEntry → Nat
  | .CreationDate _ => 0
  | .AttestationExpirationDate _ => 1
  | .AttestationMacedPublicKey _ => 2
  | .AttestationRawPubKey _ => 3
  | .Sec1PublicKey _ => 4

/-- Position of a `BlobMetaEntry` variant. -/
def blobMetaEntryRank : database.BlobMetaEntry → Nat
  | .EncryptedBy _ => 0
  | .Salt _ => 1
  | .Iv _ => 2
  | .AeadTag _ => 3
  | .KmUuid _ => 4
  | .PublicKey _ => 5
  | .MaxBootLevel _ => 6

/-- The lexicographic order of two byte sequences (the `Ord` of `[u8]`, `Vec<u8>` and `[u8; N]`):
the first differing byte decides, and a proper prefix is smaller. -/
def lexCmp : List Std.U8 → List Std.U8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys =>
    match compare a.val b.val with
    | .eq => lexCmp xs ys
    | o => o

/-- The result of `KeyMetaEntry::cmp`: the variants are compared first, then the payloads of
equal variants. -/
def keyMetaEntryCmp : database.KeyMetaEntry → database.KeyMetaEntry → Ordering
  | .CreationDate x, .CreationDate y => compare x.val y.val
  | .AttestationExpirationDate x, .AttestationExpirationDate y => compare x.val y.val
  | .AttestationMacedPublicKey x, .AttestationMacedPublicKey y => lexCmp x.val y.val
  | .AttestationRawPubKey x, .AttestationRawPubKey y => lexCmp x.val y.val
  | .Sec1PublicKey x, .Sec1PublicKey y => lexCmp x.val y.val
  | a, b => compare (keyMetaEntryRank a) (keyMetaEntryRank b)

/-- The result of `BlobMetaEntry::cmp`: the variants are compared first, then the payloads of
equal variants. -/
def blobMetaEntryCmp : database.BlobMetaEntry → database.BlobMetaEntry → Ordering
  | .EncryptedBy x, .EncryptedBy y =>
    match x, y with
    | .KeyId i, .KeyId j => compare i.val j.val
    | a, b => compare (encryptedByRank a) (encryptedByRank b)
  | .Salt x, .Salt y => lexCmp x.val y.val
  | .Iv x, .Iv y => lexCmp x.val y.val
  | .AeadTag x, .AeadTag y => lexCmp x.val y.val
  | .KmUuid x, .KmUuid y => lexCmp x.val y.val
  | .PublicKey x, .PublicKey y => lexCmp x.val y.val
  | .MaxBootLevel x, .MaxBootLevel y => compare x.val y.val
  | a, b => compare (blobMetaEntryRank a) (blobMetaEntryRank b)

/-- The result of `EncryptedBy::cmp`. -/
def encryptedByCmp : database.EncryptedBy → database.EncryptedBy → Ordering
  | .KeyId i, .KeyId j => compare i.val j.val
  | a, b => compare (encryptedByRank a) (encryptedByRank b)

/-- The big-endian number of a list of bytes, first byte most significant. -/
def beNat (bs : List Std.U8) : Nat := leNat bs.reverse

/-! ## Assumptions about external functions

Each assumption `XAssumption` is a `Prop` over the function it models, given as a parameter.
`XSpec` is the instance at the extracted symbol. A theorem takes the `Spec`. An observation
(a view, a classifier, a time view) stays a parameter of the `Spec`. -/

/-- Assumption about the `cmp` of `Vec<u8>`: it never panics and returns the lexicographic
order.
Domain: every pair of byte vectors; call sites: all translated uses (not restricted). -/
def VecU8CmpAssumption (cmp : alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8 → Result Ordering) :
    Prop :=
  ∀ a b, ∃ o, cmp a b = ok o ∧ o = lexCmp a.val b.val

/-- Assumption about `Vec<u8>::cmp` (record `ks2-ext-alloc-vec-vec-insts-corecmpord-cmp`), with
the global allocator and the order of `u8`. Source: `alloc/src/vec/mod.rs`, `Ord for Vec`
(`Ord::cmp(&**self, &**other)`), and `core/src/slice/cmp.rs`, `Ord for [T]` (the first differing
element decides, then the length).
Domain: every pair of byte vectors; call sites: all translated uses (not restricted). -/
def VecU8CmpSpec : Prop :=
  VecU8CmpAssumption (vecCmp alloc.alloc.Global core.cmp.OrdU8)

/-- Assumption about the `cmp` of `[u8; 16]`: it never panics and returns the lexicographic
order.
Domain: every pair of 16-byte arrays; call sites: all translated uses (not restricted). -/
def ArrayU8Cmp16Assumption
    (cmp : Array Std.U8 16#usize → Array Std.U8 16#usize → Result Ordering) : Prop :=
  ∀ a b, ∃ o, cmp a b = ok o ∧ o = lexCmp a.val b.val

/-- Assumption about `<[u8; 16]>::cmp` (record `ks2-ext-array-insts-corecmpord-cmp`), with the
order of `u8`. Source: `core/src/array/mod.rs`, `Ord for [T; N]` (`Ord::cmp(&&self[..],
&&other[..])`).
Domain: every pair of 16-byte arrays; call sites: all translated uses (not restricted). -/
def ArrayU8Cmp16Spec : Prop :=
  ArrayU8Cmp16Assumption (arrayCmp core.cmp.OrdU8)

/-- Assumption about the `default` of `Option`: it never panics and returns `None`. The shape is
`Globals.OptionDefaultAssumption`; this name is an abbreviation of it.
Domain: every payload type; call sites: all translated uses (not restricted). -/
abbrev OptionDefaultAssumption {T : Type} (default : Result (Option T)) : Prop :=
  Globals.OptionDefaultAssumption default

/-- Assumption about `Option::default` (record
`ks2-ext-core-option-option-insts-coredefaultdefault-default`) for the type `T`. `T` is free:
`default` runs no code of `T`. Source: `core/src/option.rs`, `Default for Option` (`None`).
Domain: every payload type; call sites: all translated uses (not restricted). -/
def OptionDefaultSpec (T : Type) : Prop :=
  OptionDefaultAssumption (optionDefault T)

/-- Assumption about the `default` of `Vec`: it never panics and returns the empty vector.
Domain: every element type; call sites: all translated uses (not restricted). -/
def VecDefaultAssumption {T : Type} (default : Result (alloc.vec.Vec T)) : Prop :=
  ∃ v, default = ok v ∧ v.val = []

/-- Assumption about `Vec::default` (record
`ks2-ext-alloc-vec-vec-insts-coredefaultdefault-default`) for the type `T`. `T` is free: `default`
runs no code of `T` and allocates nothing. Source: `alloc/src/vec/mod.rs`, `Default for Vec`
(`Vec::new()`).
Domain: every element type; call sites: all translated uses (not restricted). -/
def VecDefaultSpec (T : Type) : Prop :=
  VecDefaultAssumption (vecDefault T)

/-- Assumption about the `eq` of `Option`, for a comparison `pe` of the payloads. Two `None` are
equal, a `None` and a `Some` differ, and two `Some` are equal exactly when the payload comparison
says so (a failure of that comparison is a failure of `eq`).
Domain: every payload comparison and every pair of options; call sites: all translated uses (not
restricted). -/
def OptionEqAssumption {T : Type} (pe : core.cmp.PartialEq T T)
    (eq : Option T → Option T → Result Bool) : Prop :=
  (eq none none = ok true) ∧
  (∀ y, eq none (some y) = ok false) ∧
  (∀ x, eq (some x) none = ok false) ∧
  (∀ x y, eq (some x) (some y) = pe.eq x y)

/-- Assumption about `Option::eq` (record
`ks2-ext-core-option-option-insts-corecmppartialeqoption-eq`) for the comparison `pe`. Source:
`core/src/option.rs`, the derived `PartialEq for Option` (`Some(l) == Some(r)` calls `l == r`).
Domain: every payload comparison and every pair of options; call sites: all translated uses (not
restricted). -/
def OptionEqSpec {T : Type} (pe : core.cmp.PartialEq T T) : Prop :=
  OptionEqAssumption pe (optionEqFn pe)

open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open HardwareAuthToken.HardwareAuthToken.Insts.CoreCloneClone
  renaming clone → hardwareAuthTokenClone

/-- Assumption about the `clone` of a hardware auth token: it never panics and returns an equal
token. Idealisation: allocation never fails (the clone copies the `mac` vector).
Domain: every token; call sites: all translated uses (not restricted). -/
def HardwareAuthTokenCloneAssumption (clone : HardwareAuthToken.HardwareAuthToken →
    Result HardwareAuthToken.HardwareAuthToken) : Prop :=
  ∀ t, clone t = ok t

/-- The clone of a `HardwareAuthToken` never panics and returns an equal token: the shared
assumption about this external function, `ExternalsMore.HardwareAuthTokenCloneSpec`.
Idealisation: allocation never fails (the clone copies the `mac` vector).
Domain: every token; call sites: all translated uses (not restricted). -/
abbrev HardwareAuthTokenCloneSpec : Prop := ExternalsMore.HardwareAuthTokenCloneSpec

/-! ### `HashMap<i64, V>`

Observation: `view m k` is the value under the key `k` (`None` if there is none). Every `Spec`
below is stated at the instances the code uses: `EqI64`, `Hash` of `i64` and the random state of
the standard library. The view of a real map has a finite support. -/

section HashMap
open std.collections.hash.map
open HashMap.Insts.CoreCmpPartialEqHashMap renaming eq → hashMapEqFn
open HashMapKVSGlobal.Insts.CoreDefaultDefault renaming default → hashMapDefault

/-- A hash map from `i64` with the default hasher and the global allocator. -/
abbrev I64Map (V : Type) : Type := HashMap Std.I64 V RandomState alloc.alloc.Global

/-- A view of a map from `i64`. -/
abbrev MetaView (V : Type) : Type := I64Map V → Std.I64 → Option V

/-- `HashMap::get` at the instances of the code. -/
noncomputable abbrev hmGet {V : Type} (m : I64Map V) (k : Std.I64) : Result (Option V) :=
  HashMap.get core.cmp.EqI64 I64.Insts.CoreHashHash rsBuildHasher
    (Borrow.Blanket Std.I64) I64.Insts.CoreHashHash core.cmp.EqI64 m k

/-- `HashMap::insert` at the instances of the code. -/
noncomputable abbrev hmInsert {V : Type} (m : I64Map V) (k : Std.I64) (v : V) :
    Result (Option V × I64Map V) :=
  HashMap.insert core.cmp.EqI64 I64.Insts.CoreHashHash rsBuildHasher m k v

/-- `HashMap::eq` at the instances of the code, for a comparison `pe` of the values. -/
noncomputable abbrev hmEq {V : Type} (pe : core.cmp.PartialEq V V) (m n : I64Map V) :
    Result Bool :=
  hashMapEqFn core.cmp.EqI64 I64.Insts.CoreHashHash pe rsBuildHasher m n

/-- Assumption about the `get` of a map: it never panics and returns the value under the key.
Domain: every map from `i64` and every key; call sites: all translated uses (not restricted). -/
def HashMapGetAssumption {V : Type} (view : MetaView V)
    (get : I64Map V → Std.I64 → Result (Option V)) : Prop :=
  ∀ m k, get m k = ok (view m k)

/-- Assumption about `HashMap::get` (record `ks2-ext-std-collections-hash-map-hashmap-get`). The
keys are `i64`, whose `Hash` and `Eq` run no code that can panic. Source:
`std/src/collections/hash/map.rs`, `HashMap::get`.
Domain: every map from `i64` and every key; call sites: all translated uses (not restricted). -/
def HashMapGetSpec {V : Type} (view : MetaView V) : Prop :=
  HashMapGetAssumption view hmGet

/-- The shape of the assumption about the `insert` of a map: `insert m k v` never panics. It returns
the value that `m` held under `k` (if any) and a new map. In the new map `k` holds `v` and every
other key is unchanged. Idealisation: allocation never fails.
Source: `std/src/collections/hash/map.rs`, `HashMap::insert`.
Domain: the closed instance `HashMapInsertSpec` (keys `i64`, hasher `RandomState`); call sites:
database/utils.rs:227. -/
def HashMapInsertAssumption {V M : Type} (view : M → Std.I64 → Option V)
    (insert : M → Std.I64 → V → Result (Option V × M)) : Prop :=
  ∀ m k v, ∃ m', insert m k v = ok (view m k, m') ∧ view m' k = some v ∧
    ∀ j, j ≠ k → view m' j = view m j

/-- Assumption about `HashMap::insert` (record
`ks2-ext-std-collections-hash-map-hashmap-insert`).
Domain: maps from `i64`; call sites: database/utils.rs:227 (`KeyMetaData::add` and
`BlobMetaData::add`). -/
def HashMapInsertSpec {V : Type} (view : MetaView V) : Prop :=
  HashMapInsertAssumption view hmInsert

/-- `HashMap::default` at maps from `i64` with the hasher `RandomState`: the shared assumption
about this external function, `ExternalsMore.HashMapDefaultSpec`, with the property that no key
holds a value (seen through `view`). If the hasher seed is available, the call never panics and
returns an empty map.
Domain: maps from `i64`; call sites: database.rs:139-162, 210-238 (the derived `Default` of
`KeyMetaData` and `BlobMetaData`), database.rs:708 (the derived `Default` of `KeyEntry`). -/
abbrev HashMapDefaultSpec (V : Type) (view : MetaView V) : Prop :=
  ExternalsMore.HashMapDefaultSpec Std.I64 V (fun m => ∀ k, view m k = none)

/-- Assumption about the `eq` of maps, for a comparison `pe` of the values. If `pe` never fails,
then `eq` never panics, and it returns `true` exactly when the two maps have the same keys and
equal values under each key.
Domain: value comparisons that never fail (the premise), every pair of maps from `i64`;
call sites: database.rs:141, 212. -/
def HashMapEqAssumption {V : Type} (view : MetaView V) (pe : core.cmp.PartialEq V V)
    (eq : I64Map V → I64Map V → Result Bool) : Prop :=
  (∀ a b, ∃ r, pe.eq a b = ok r) →
  ∀ m n, ∃ r, eq m n = ok r ∧
    (r = true ↔ ∀ k, (view m k = none ∧ view n k = none) ∨
      ∃ a b, view m k = some a ∧ view n k = some b ∧ pe.eq a b = ok true)

/-- Assumption about `HashMap::eq` (record
`ks2-ext-std-collections-hash-map-hashmap-insts-corecmppartialeqhashmap-eq`) for the comparison
`pe` of the values. Source: `std/src/collections/hash/map.rs`, `PartialEq for HashMap` (equal
lengths, then each entry of one map is looked up in the other and compared with `pe`). The two
calls are those of the derived `PartialEq` of `KeyMetaData` and `BlobMetaData` (the attributes at
the two lines below), whose value comparisons are the derived `eq` of `KeyMetaEntry` and
`BlobMetaEntry`.
Domain: value comparisons that never fail (the premise), every pair of maps from `i64`;
call sites: database.rs:141, 212. -/
def HashMapEqSpec {V : Type} (view : MetaView V) (pe : core.cmp.PartialEq V V) : Prop :=
  HashMapEqAssumption view pe (hmEq pe)

end HashMap

/-! ### Error context -/

/-- The shape of `Result::with_context` at a captureless metadata message closure.
An `Ok` keeps its value. When the closure returns a message on `Err x`, the result
is an error with the same root class. `ready x` observes a finite, stable cause walk
and normal return from any error provider used when attaching the context.
Source: anyhow 1.0.102, src/context.rs:19-30, 58-67.
Domain: the metadata closures, whose unused drop returns normally, with allocation under
I5 and returning library calls under I7; call sites: database/utils.rs:188-192. -/
def WithContextAssumption {T E C Err : Type} (ready : E → Prop) (rootE : E → ErrRoot)
    (root : Err → ErrRoot) (ctx : core.result.Result T E → Result (core.result.Result T Err))
    (message : Result C) : Prop :=
  (∀ v, ctx (.Ok v) = ok (.Ok v)) ∧
  (∀ x c, ready x → message = ok c → ∃ e, ctx (.Err x) = ok (.Err e) ∧ root e = rootE x)

/-! ### Slice iterators -/

/-- Assumption about the `any` of a slice iterator, for a closure whose state is not changed.
If the closure with the state `c` returns `(p x, c)` for each element `x` left in the iterator (a
total predicate `p` that leaves the state unchanged), then `any` never panics, returns `true`
exactly when some element that is left satisfies `p`, and the returned iterator has left the
elements after the first one that satisfies `p`, or none if no element does. A closure that fails
or changes its state is outside this assumption. `any` takes the closure by value and drops it
when it returns, so the assumption is stated only for a closure type in `ExternalsMore.DropSafe`.
Source: `core/src/slice/iter/macros.rs`, `Iterator::any` of a slice iterator.
Domain: total predicates that leave the closure state unchanged, at closure types in `DropSafe`;
call sites: database.rs:888, legacy_importer.rs:906, remote_provisioning.rs:76 (through
`IterAnySpec`). -/
def IterAnyAssumption {T F : Type} (inst : FnMut F T Bool)
    (any : Iter T → F → Result (Bool × Iter T)) : Prop :=
  ExternalsMore.DropSafe F → ∀ (it : Iter T) (c : F) (p : T → Bool),
    (∀ x ∈ List.drop it.i it.slice.val, inst.call_mut c x = ok (p x, c)) →
    ∃ it', any it c = ok ((List.drop it.i it.slice.val).any p, it') ∧
      List.drop it'.i it'.slice.val =
        ((List.drop it.i it.slice.val).dropWhile (fun x => !p x)).drop 1

/-- Assumption about `Iter::any` on a slice iterator (record
`ks2-ext-core-slice-iter-iter-insts-coreitertraitsiteratoriteratorsharedat-any`) for the closure
`inst`. The closure instance is a parameter, so the assumption covers every `any` of a slice
iterator in the translation: the predicates of `AuthTokenEntry::satisfies` (two shared references),
of `augment_legacy_characteristics_file_with_key_characteristics` (a shared reference) and of
`is_asymmetric_key` (no capture), each of a type in `DropSafe`.
Domain: total predicates that leave the closure state unchanged, at closure types in `DropSafe`;
call sites: database.rs:888, legacy_importer.rs:906, remote_provisioning.rs:76. -/
def IterAnySpec {T F : Type} (inst : FnMut F T Bool) : Prop :=
  IterAnyAssumption inst (iterAny inst)

/-! ### Time

For `SystemTime` and `Duration` the views are nanoseconds. The assumptions only cover the calls
of `DateTime::now`, `DateTime::try_from` and `DateTime::try_into`. The shapes take the types of
times, durations and errors as parameters (`Tm`, `Du`, `E`); the closed instances fix them at
`SystemTime`, `Duration` and `SystemTimeError`, which the translation keeps opaque. -/

/-- The shape of the assumption about `SystemTime::UNIX_EPOCH`, over the observation `nanos` of a
time: the constant exists and is at 0 nanoseconds.
Domain: the constant; call sites: all translated uses (not restricted). -/
def UnixEpochAssumption {Tm : Type} (nanos : Tm → Int) (epoch : Result Tm) : Prop :=
  ∃ e, epoch = ok e ∧ nanos e = 0

/-- Assumption about `SystemTime::UNIX_EPOCH` (record `ks2-ext-std-time-systemtime-unix-epoch`).
Source: `std/src/time.rs`, `SystemTime::UNIX_EPOCH` (1970-01-01 00:00:00 UTC, the time 0 of the
Unix `Timespec`).
Domain: the constant; call sites: all translated uses (not restricted). -/
def UnixEpochSpec (nanos : SystemTime → Int) : Prop :=
  UnixEpochAssumption nanos SystemTime.UNIX_EPOCH

/-- The shape of the assumption about `duration_since`. `a.duration_since(b)` never panics. If `b`
is not later than `a`, it returns the `Duration` between them, and if `b` is later, it returns an
error.
Domain: every pair of times; call sites: all translated uses (not restricted). -/
def DurationSinceAssumption {Tm Du E : Type} (nanos : Tm → Int) (dnanos : Du → Nat)
    (since : Tm → Tm → Result (core.result.Result Du E)) : Prop :=
  ∀ a b,
    (nanos b ≤ nanos a → ∃ d, since a b = ok (.Ok d) ∧
      (dnanos d : Int) = nanos a - nanos b) ∧
    (nanos a < nanos b → ∃ e, since a b = ok (.Err e))

/-- Assumption about `SystemTime::duration_since` (record
`ks2-ext-std-time-systemtime-duration-since`). Source: `std/src/time.rs`,
`SystemTime::duration_since`, and `std/src/sys/pal/unix/time.rs`, `Timespec::sub_timespec` (`Ok`
of the difference when `self >= other`, `Err` otherwise).
Domain: every pair of times; call sites: all translated uses (not restricted). -/
def DurationSinceSpec (nanos : SystemTime → Int) (dnanos : Duration → Nat) : Prop :=
  DurationSinceAssumption nanos dnanos SystemTime.duration_since

/-- The shape of the assumption about `as_millis`, for a duration whose number of whole
milliseconds (seen through `dnanos`) fits in a `u128`: the call never panics and returns that
number. The premise is the range of the result type; every `Duration` meets it (at most `u64::MAX`
seconds, so fewer than `2^75` milliseconds), so it leaves out only values that an observation
`dnanos` admits and no `Duration` has.
Domain: durations whose number of whole milliseconds is at most `u128::MAX`; call sites:
database.rs:419, 479; enforcements.rs:670; id_rotation.rs:66, 67 (through
`DurationAsMillisSpec`). -/
def DurationAsMillisAssumption {Du : Type} (dnanos : Du → Nat)
    (as_millis : Du → Result Std.U128) : Prop :=
  ∀ d, dnanos d / 1000000 ≤ Std.U128.max →
    ∃ m, as_millis d = ok m ∧ m.val = dnanos d / 1000000

/-- Assumption about `Duration::as_millis` (record `ks2-ext-core-time-duration-as-millis`).
Source: `core/src/time.rs`, `Duration::as_millis` (`secs as u128 * 1000 + nanos / 1_000_000`,
which fits in a `u128`).
Domain: durations whose number of whole milliseconds is at most `u128::MAX` (every `Duration`);
call sites: database.rs:419, 479; enforcements.rs:670; id_rotation.rs:66, 67. -/
def DurationAsMillisSpec (dnanos : Duration → Nat) : Prop :=
  DurationAsMillisAssumption dnanos Duration.as_millis

/-- Assumption about `i64::try_from(u128)`: the conversion never panics. It keeps the value if it
fits, and returns an error otherwise.
Domain: every `u128`; call sites: all translated uses (not restricted). -/
def I64TryFromU128Assumption
    (try_from : Std.U128 → Result (core.result.Result Std.I64 TryFromIntError)) :
    Prop :=
  ∀ m : Std.U128,
    (m.val ≤ Std.I64.max → ∃ v, try_from m = ok (.Ok v) ∧ v.val = m.val) ∧
    (Std.I64.max < m.val → ∃ e, try_from m = ok (.Err e))

/-- Assumption about `i64::try_from(u128)` (record
`ks2-ext-i64-insts-coreconverttryfromu128tryfrominterror-try-from`). Source:
`core/src/convert/num.rs`, `try_from_upper_bounded!` (`Err` above `i64::MAX`).
Domain: every `u128`; call sites: all translated uses (not restricted). -/
def I64TryFromU128Spec : Prop :=
  I64TryFromU128Assumption i64TryFromU128

/-- Assumption about `u64::try_from(i64)`: the conversion never panics. It keeps the value if it
is not negative, and returns an error otherwise.
Domain: every `i64`; call sites: all translated uses (not restricted). -/
def U64TryFromI64Assumption
    (try_from : Std.I64 → Result (core.result.Result Std.U64 TryFromIntError)) :
    Prop :=
  ∀ m : Std.I64,
    (0 ≤ m.val → ∃ v, try_from m = ok (.Ok v) ∧ v.val = m.val) ∧
    (m.val < 0 → ∃ e, try_from m = ok (.Err e))

/-- Assumption about `u64::try_from(i64)` (record
`ks2-ext-u64-insts-coreconverttryfromi64tryfrominterror-try-from`). Source:
`core/src/convert/num.rs`, `try_from_lower_bounded!` (`Err` below 0).
Domain: every `i64`; call sites: all translated uses (not restricted). -/
def U64TryFromI64Spec : Prop :=
  U64TryFromI64Assumption u64TryFromI64

/-- The shape of the assumption about `from_millis`: it never panics and returns the duration of
that many milliseconds.
Domain: every `u64`; call sites: all translated uses (not restricted). -/
def DurationFromMillisAssumption {Du : Type} (dnanos : Du → Nat)
    (from_millis : Std.U64 → Result Du) : Prop :=
  ∀ m, ∃ d, from_millis m = ok d ∧ dnanos d = m.val * 1000000

/-- Assumption about `Duration::from_millis` (record
`ks2-ext-core-time-duration-from-millis`). Source: `core/src/time.rs`, `Duration::from_millis`
(the seconds `millis / 1000` and the remainder in nanoseconds; no overflow).
Domain: every `u64`; call sites: all translated uses (not restricted). -/
def DurationFromMillisSpec (dnanos : Duration → Nat) : Prop :=
  DurationFromMillisAssumption dnanos Duration.from_millis

/-- The shape of the assumption about the `partial_cmp` of durations: it never panics and returns
`Some` of the order of the two durations.
Domain: every pair of durations; call sites: all translated uses (not restricted). -/
def DurationPartialCmpAssumption {Du : Type} (dnanos : Du → Nat)
    (partial_cmp : Du → Du → Result (Option Ordering)) : Prop :=
  ∀ a b, partial_cmp a b = ok (some (compare (dnanos a) (dnanos b)))

/-- Assumption about `Duration::partial_cmp` (record
`ks2-ext-core-time-duration-insts-corecmppartialordduration-partial-cmp`). Source:
`core/src/time.rs`, the derived `PartialOrd` of `Duration` (seconds, then nanoseconds).
Domain: every pair of durations; call sites: all translated uses (not restricted). -/
def DurationPartialCmpSpec (dnanos : Duration → Nat) : Prop :=
  DurationPartialCmpAssumption dnanos durationPartialCmp

/-- The shape of the assumption about the `checked_sub` of durations: it never panics. If the
second duration is not longer than the first, it returns the difference, and otherwise it returns
`None`.
Domain: every pair of durations; call sites: all translated uses (not restricted). -/
def DurationCheckedSubAssumption {Du : Type} (dnanos : Du → Nat)
    (checked_sub : Du → Du → Result (Option Du)) : Prop :=
  ∀ a b,
    (dnanos b ≤ dnanos a →
      ∃ d, checked_sub a b = ok (some d) ∧ dnanos d + dnanos b = dnanos a) ∧
    (dnanos a < dnanos b → checked_sub a b = ok none)

/-- Assumption about `Duration::checked_sub` (record `ks2-ext-core-time-duration-checked-sub`).
Source: `core/src/time.rs`, `Duration::checked_sub` (`None` when the result would be negative).
Domain: every pair of durations; call sites: all translated uses (not restricted). -/
def DurationCheckedSubSpec (dnanos : Duration → Nat) : Prop :=
  DurationCheckedSubAssumption dnanos Duration.checked_sub

/-- The earliest time that a `SystemTime` can hold on a Unix target, in nanoseconds since the
epoch: the seconds `tv_sec` are an `i64` and the nanoseconds `tv_nsec` are in `0..10^9`. -/
def unixNanosMin : Int := -(2 ^ 63) * 1000000000

/-- The latest time that a `SystemTime` can hold on a Unix target, in nanoseconds since the
epoch (see `unixNanosMin`). -/
def unixNanosMax : Int := (2 ^ 63 - 1) * 1000000000 + 999999999

/-- The shape of the assumption about the `checked_sub` of a `SystemTime` and a `Duration`, for the
times that a `SystemTime` can hold, from `lo` to `hi` nanoseconds: it never panics; when the
earlier time at the given distance is in that range it returns `Some` of it, and otherwise `None`.
Domain: the range of the closed instance `SystemTimeCheckedSubSpec` (the Unix range); call sites:
database.rs:463. -/
def SystemTimeCheckedSubAssumption {Tm Du : Type} (nanos : Tm → Int) (dnanos : Du → Nat)
    (lo hi : Int) (checked_sub : Tm → Du → Result (Option Tm)) : Prop :=
  ∀ t d,
    (lo ≤ nanos t - dnanos d ∧ nanos t - dnanos d ≤ hi →
      ∃ t', checked_sub t d = ok (some t') ∧ nanos t' = nanos t - dnanos d) ∧
    (nanos t - dnanos d < lo ∨ hi < nanos t - dnanos d → checked_sub t d = ok none)

/-- Assumption about `SystemTime::checked_sub` (record
`ks2-ext-std-time-systemtime-checked-sub`): `SystemTimeCheckedSubAssumption` with the range of
a Unix `SystemTime`. Target assumption: Android is a Unix target. Source:
`std/src/sys/pal/unix/time.rs`, `Timespec::checked_sub_duration` (seconds by
`checked_sub_unsigned`, then one borrow by `checked_sub`).
Domain: Unix targets; call sites: database.rs:463. -/
def SystemTimeCheckedSubSpec (nanos : SystemTime → Int) (dnanos : Duration → Nat) : Prop :=
  SystemTimeCheckedSubAssumption nanos dnanos unixNanosMin unixNanosMax SystemTime.checked_sub

/-- The shape of the assumption about the `checked_add` of a `SystemTime` and a `Duration`, for the
times that a `SystemTime` can hold, from `lo` to `hi` nanoseconds: it never panics; when the later
time at the given distance is in that range it returns `Some` of it, and otherwise `None`.
Domain: the range of the closed instance `SystemTimeCheckedAddSpec` (the Unix range), every time
and duration; call sites: all translated uses (not restricted). -/
def SystemTimeCheckedAddAssumption {Tm Du : Type} (nanos : Tm → Int) (dnanos : Du → Nat)
    (lo hi : Int) (checked_add : Tm → Du → Result (Option Tm)) : Prop :=
  ∀ t d,
    (lo ≤ nanos t + dnanos d ∧ nanos t + dnanos d ≤ hi →
      ∃ t', checked_add t d = ok (some t') ∧ nanos t' = nanos t + dnanos d) ∧
    (nanos t + dnanos d < lo ∨ hi < nanos t + dnanos d → checked_add t d = ok none)

/-- Assumption about `SystemTime::checked_add` (record
`ks2-ext-std-time-systemtime-checked-add`): `SystemTimeCheckedAddAssumption` with the range of
a Unix `SystemTime`. Target assumption: Android is a Unix target. Source:
`std/src/sys/pal/unix/time.rs`, `Timespec::checked_add_duration` (seconds by
`checked_add_unsigned`, then one carry by `checked_add`). The translated calls are those of
`DateTime::try_into` and of `had_factory_reset_since_id_rotation` in `id_rotation.rs`.
Domain: Unix targets, every time and duration; call sites: all translated uses (not restricted).
-/
def SystemTimeCheckedAddSpec (nanos : SystemTime → Int) (dnanos : Duration → Nat) : Prop :=
  SystemTimeCheckedAddAssumption nanos dnanos unixNanosMin unixNanosMax SystemTime.checked_add

/-- Assumption about `Option::and_then` (record `ks2-ext-core-option-option-and-then`) for the
closure instance `inst`: the shared assumption `ExternalsMore.OptionAndThenAssumption`, whose
`None` case is stated only for a closure type in `ExternalsMore.DropSafe` (the two closures of
`DateTime::try_into` have the type `SystemTime`, `DropSafe.systemTime`). The closure instance is a
parameter, so the assumption covers every `and_then` of an `Option` in the translation; at a closure
type outside `DropSafe` it states only the `Some` case.
Domain: the `None` case at closure types in `DropSafe`; call sites: database.rs:463, 469;
globals.rs:111; legacy_blob.rs:823; operation.rs:596; super_key.rs:429. -/
def OptionAndThenSpec {T U F : Type} (inst : FnOnce F T (Option U)) :
    Prop :=
  ExternalsMore.OptionAndThenAssumption inst (Option.and_then inst)

/-! ### Errors of `new_from_sql` -/

open alloc.string.String.Insts renaming CoreFmtDisplay → stringDisplay
open alloc.string.String.Insts renaming CoreFmtDebug → stringDebug

/-- The field whose `impl_metadata!` arm formats a context message for `new_from_sql`
(database/utils.rs:182-195, database.rs:139-162, 210-238). -/
inductive MetadataMessage where
  | creationDate | attestationExpirationDate | attestationMacedPublicKey | attestationRawPubKey
  | sec1PublicKey | encryptedBy | salt | iv | aeadTag | kmUuid | publicKey | maxBootLevel

/-- The actual captureless formatter of each metadata arm (database/utils.rs:188-192). -/
noncomputable def MetadataMessage.inst : MetadataMessage → FnOnce Unit Unit String
  | .creationDate =>
    database.KeyMetaEntry.new_from_sql.closure.Insts.CoreOpsFunctionFnOnceTupleString
  | .attestationExpirationDate =>
    database.KeyMetaEntry.new_from_sql.closure_1.Insts.CoreOpsFunctionFnOnceTupleString
  | .attestationMacedPublicKey =>
    database.KeyMetaEntry.new_from_sql.closure_2.Insts.CoreOpsFunctionFnOnceTupleString
  | .attestationRawPubKey =>
    database.KeyMetaEntry.new_from_sql.closure_3.Insts.CoreOpsFunctionFnOnceTupleString
  | .sec1PublicKey =>
    database.KeyMetaEntry.new_from_sql.closure_4.Insts.CoreOpsFunctionFnOnceTupleString
  | .encryptedBy =>
    database.BlobMetaEntry.new_from_sql.closure.Insts.CoreOpsFunctionFnOnceTupleString
  | .salt =>
    database.BlobMetaEntry.new_from_sql.closure_1.Insts.CoreOpsFunctionFnOnceTupleString
  | .iv =>
    database.BlobMetaEntry.new_from_sql.closure_2.Insts.CoreOpsFunctionFnOnceTupleString
  | .aeadTag =>
    database.BlobMetaEntry.new_from_sql.closure_3.Insts.CoreOpsFunctionFnOnceTupleString
  | .kmUuid =>
    database.BlobMetaEntry.new_from_sql.closure_4.Insts.CoreOpsFunctionFnOnceTupleString
  | .publicKey =>
    database.BlobMetaEntry.new_from_sql.closure_5.Insts.CoreOpsFunctionFnOnceTupleString
  | .maxBootLevel =>
    database.BlobMetaEntry.new_from_sql.closure_6.Insts.CoreOpsFunctionFnOnceTupleString

/-- Assumption about `Result::with_context` (record
`ks2-ext-core-result-result-insts-anyhowcontext-with-context`) at the formatter of one
metadata field. On an error the formatter builds a string from two static names.
`rusqlite::Error` uses the default error provider, so its provider returns normally.
The root observation requires a finite cause walk with the same causes on every walk.
Source: anyhow 1.0.102, src/context.rs:19-30, 58-67; rusqlite 0.32.1, src/error.rs:339-389.
Domain: the twelve captureless metadata closures, errors with a stable returning cause walk,
allocation under I5 and returning library calls under I7; call sites: database/utils.rs:188-192
in the expansions at database.rs:139-162 and 210-238. -/
def RusqliteWithContextAssumption {T : Type} (walksSql : rusqlite.error.Error → Prop)
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (field : MetadataMessage) : Prop :=
  WithContextAssumption (T := T) walksSql rootSql root
    (fun r => withContext (StdError.Blanket rusqliteErrorError) stringDisplay field.inst r ())
    (field.inst.call_once () ())

/-- The shape of the assumption about the `new` of `anyhow::kind::Adhoc`, over the types `A` of the
kind marker and `Err` of the error: `new` of a `String` message never panics, and the error it
returns has a root cause that is none of the classified types: its class is `other`.
Idealisation: allocation never fails.
Domain: every message; call sites: all translated uses (not restricted). -/
def AnyhowAdhocNewAssumption {A Err : Type} (root : Err → ErrRoot)
    (new : A → String → Result Err) : Prop :=
  ∀ a s, ∃ e, new a s = ok e ∧ root e = ErrRoot.other

/-- Assumption about `anyhow::kind::Adhoc::new` (record `ks2-ext-anyhow-kind-adhoc-new`) at
`String`: the error that `anyhow!(msg)` builds from a message (`Error::from_adhoc`, a
`MessageError` with no source, so the error is its own root cause). Source: `anyhow` 1.0.102,
`src/kind.rs`, `Adhoc::new`, and `src/error.rs`, `Error::from_adhoc`.
Domain: every message; call sites: all translated uses (not restricted). -/
def AnyhowAdhocNewSpec (root : anyhow.Error → ErrRoot) : Prop :=
  AnyhowAdhocNewAssumption root (Adhoc.new stringDisplay stringDebug)

/-- Assumption about `anyhow::__private::must_use`: the call never panics and returns its
argument.
Domain: every error; call sites: all translated uses (not restricted). -/
def AnyhowMustUseAssumption (must_use : anyhow.Error → Result anyhow.Error) : Prop :=
  ∀ e, must_use e = ok e

/-- `anyhow::__private::must_use` never panics and returns its argument: the shared assumption about
this external function, `ExternalsMore.AnyhowMustUseSpec`.
Domain: every error; call sites: all translated uses (not restricted). -/
abbrev AnyhowMustUseSpec : Prop := ExternalsMore.AnyhowMustUseSpec

/-! ### The column of a metadata field

`new_from_sql` reads its value with `SqlField::get`, that is `Row::get` at the column index of the
field. The columns are observed as in `ExternalsMore` (`RowCells`, `SqlValue`,
`FromSqlErrorKind`). Three of the `FromSql` types are keystore2's own; the translation keeps their
`column_result` opaque because it takes a `ValueRef`, which Lean cannot translate (see the list of
opaque items in `EXTRACTION-ISSUES.md`). What they do is stated by the contracts below. -/

/-- The SQL value in the column of the field `data` (an index and a row), seen through `vref`, or
`None` when the index is not a column of the row. -/
def sqlColumn (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (data : database.utils.SqlField) : Option ExternalsMore.SqlValue :=
  (cell data.2 data.1).map vref

/-- Unproved assumption about keystore2 code: `FromSql::column_result` of `DateTime`
(database.rs:439-443), over the function `cr`, the observation `vref` of a column value and the
observation `fsk` of conversion errors. An integer column `i` gives `Ok (DateTime(i))`; any other
column gives the error `InvalidType`. The call never panics.
Intent: doc comment database.rs:393-394 (a `DateTime` is stored as an `i64` of milliseconds) and
the test `datetime` (database/tests.rs:78), which reads stored times back.
Domain: integer columns and other columns with a representable InvalidType error; call sites:
database/utils.rs:187 (through `DateTimeFromSqlContract`). -/
def DateTimeFromSqlAssumption {V FE : Type} (vref : V → ExternalsMore.SqlValue)
    (fsk : FE → ExternalsMore.FromSqlErrorKind)
    (cr : V → Result (core.result.Result database.DateTime FE)) : Prop :=
  ∀ v, (∀ i, vref v = .integer i → cr v = ok (.Ok i)) ∧
    ((¬ ∃ i, vref v = .integer i) → ∃ fe, cr v = ok (.Err fe) ∧ fsk fe = .invalidType)

/-- Unproved assumption about keystore2 code: `FromSql::column_result` of `DateTime` (record
`ks2-ext-database-datetime-insts-rusqlitetypesfrom-sqlfromsql-column-result`), the contract
`DateTimeFromSqlAssumption` at the opaque function. Rust: `Ok(Self(i64::column_result(value)?))`.
Intent: doc comment database.rs:393-394 and the test `datetime` (database/tests.rs:78).
The call is reached through `SqlField::get` (`Row::get` at the column of the field), at the read
`data.get()` of the date entries of `KeyMetaEntry::new_from_sql`, in the expansion of
`impl_metadata!` at database.rs:139-162.
Domain: observed SQLite values with InvalidType representable for nonintegers; call sites:
database/utils.rs:187. -/
def DateTimeFromSqlContract (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind) : Prop :=
  (∀ v, (¬ ∃ i, vref v = .integer i) → ∃ fe, fsk fe = .invalidType) ∧
  DateTimeFromSqlAssumption vref fsk
    database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql.column_result

/-- Unproved assumption about keystore2 code: `FromSql::column_result` of `EncryptedBy`
(database.rs:384-391), over the function `cr` and the observations `vref` and `fsk`. A `NULL`
column gives `Ok (Password)`, an integer column `i` gives `Ok (KeyId(i))`, and any other column
gives the error `InvalidType`. The call never panics.
Intent: doc comment database.rs:367-371 (`Password` is stored as `NULL`, `KeyId` as a value
convertible to `i64`).
Domain: NULL and integer columns, and other columns with a representable InvalidType error;
call sites: database/utils.rs:187 (through `EncryptedByFromSqlContract`). -/
def EncryptedByFromSqlAssumption {V FE : Type} (vref : V → ExternalsMore.SqlValue)
    (fsk : FE → ExternalsMore.FromSqlErrorKind)
    (cr : V → Result (core.result.Result database.EncryptedBy FE)) : Prop :=
  ∀ v, (vref v = .null → cr v = ok (.Ok .Password)) ∧
    (∀ i, vref v = .integer i → cr v = ok (.Ok (.KeyId i))) ∧
    ((¬ (vref v = .null ∨ ∃ i, vref v = .integer i)) →
      ∃ fe, cr v = ok (.Err fe) ∧ fsk fe = .invalidType)

/-- Unproved assumption about keystore2 code: `FromSql::column_result` of `EncryptedBy` (record
`ks2-ext-database-encryptedby-insts-rusqlitetypesfrom-sqlfromsql-column-result`), the contract
`EncryptedByFromSqlAssumption` at the opaque function. Rust: `ValueRef::Null => Ok(Password)`,
otherwise `Ok(KeyId(i64::column_result(value)?))`.
Intent: doc comment database.rs:367-371.
The call is reached through `SqlField::get` (`Row::get` at the column of the field), at the read
`data.get()` of the `EncryptedBy` entry of `BlobMetaEntry::new_from_sql`, in the expansion of
`impl_metadata!` at database.rs:210-238.
Domain: observed SQLite values with InvalidType representable for non-NULL nonintegers;
call sites: database/utils.rs:187. -/
def EncryptedByFromSqlContract (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind) : Prop :=
  (∀ v, (¬ (vref v = .null ∨ ∃ i, vref v = .integer i)) → ∃ fe, fsk fe = .invalidType) ∧
  EncryptedByFromSqlAssumption vref fsk
    database.EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql.column_result

/-- Unproved assumption about keystore2 code: `FromSql::column_result` of `Uuid`
(database.rs:345-355), over the function `cr` and the observations `vref` and `fsk`. A blob column
of 16 bytes gives `Ok` of a `Uuid` with those bytes; a blob of another length `n` gives the error
`OutOfRange(n)`; any other column gives the error `InvalidType`. The call never panics.
Idealisation: allocation never fails (the blob is first copied into a `Vec<u8>` by
`Vec::<u8>::column_result`).
Intent: the body database.rs:347-353 (the length check) and the test `test_set_blob`
(database/tests.rs:468), which stores a `KmUuid` entry and loads the same metadata back.
Domain: SQLite columns with representable blob lengths and conversion errors for InvalidType and
each rejected length; call sites: database/utils.rs:187, database.rs:2528 (through
`UuidFromSqlContract`). -/
def UuidFromSqlAssumption {V FE : Type} (vref : V → ExternalsMore.SqlValue)
    (fsk : FE → ExternalsMore.FromSqlErrorKind)
    (cr : V → Result (core.result.Result database.Uuid FE)) : Prop :=
  ∀ v,
    (∀ bs, vref v = .blob bs → bs.length = 16 → ∃ u, cr v = ok (.Ok u) ∧ u.val = bs) ∧
    (∀ bs, vref v = .blob bs → bs.length ≠ 16 →
      ∃ fe, cr v = ok (.Err fe) ∧ fsk fe = .outOfRange bs.length) ∧
    ((¬ ∃ bs, vref v = .blob bs) → ∃ fe, cr v = ok (.Err fe) ∧ fsk fe = .invalidType)

/-- Unproved assumption about keystore2 code: `FromSql::column_result` of `Uuid` (record
`ks2-ext-database-uuid-insts-rusqlitetypesfrom-sqlfromsql-column-result`), the contract
`UuidFromSqlAssumption` at the opaque function. Rust: `Vec::<u8>::column_result(value)?`, then
`OutOfRange(blob.len())` unless the length is 16, then a copy into `[u8; 16]`. Idealisation:
allocation never fails (the `Vec<u8>` that `Vec::<u8>::column_result` makes).
Intent: database.rs:347-353 and the test `test_set_blob` (database/tests.rs:468).
The call is reached through `Row::get`: at the read `data.get()` of the `KmUuid` entry of
`BlobMetaEntry::new_from_sql` (the expansion of `impl_metadata!` at database.rs:210-238), and at
the row reader of `get_key_km_uuid`.
Domain: physical SQLite blobs fit the allocation bound; the classifier represents InvalidType
for nonblobs and OutOfRange for each rejected blob length. The 16-byte conversion is defined.
Callers read the UUID through Row::get; call sites: database/utils.rs:187, database.rs:2528. -/
def UuidFromSqlContract (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind) : Prop :=
  (∀ v bs, vref v = .blob bs → (bs.length : Int) ≤ Std.Isize.max ∧
    (bs.length ≠ 16 → ∃ fe, fsk fe = .outOfRange bs.length)) ∧
  (∀ v, (¬ ∃ bs, vref v = .blob bs) → ∃ fe, fsk fe = .invalidType) ∧
  UuidFromSqlAssumption vref fsk database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql.column_result

/-! ### The premises of `new_from_sql` -/

/-- If `data.get()` at `T` gives `Ok v`, then `with_context` for `field` returns `Ok v`. -/
def MetadataContextKeepsOk {T : Type} (inst : rusqlite.types.from_sql.FromSql T)
    (field : MetadataMessage) (data : database.utils.SqlField) : Prop :=
  ∀ v, database.utils.SqlField.get inst data = ok (.Ok v) →
    withContext (StdError.Blanket rusqliteErrorError) stringDisplay field.inst (.Ok v) () =
      ok (.Ok v)

/-- The tag of `KeyMetaEntry::new_from_sql` names a variant whose column read fails. -/
def KeyMetaColumnRejected (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue) (db_tag : Std.I64)
    (data : database.utils.SqlField) : Prop :=
  ((db_tag = 0#i64 ∨ db_tag = 1#i64) ∧
    ∀ i, sqlColumn cell vref data ≠ some (.integer i)) ∨
  ((db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 4#i64) ∧
    ∀ bs, sqlColumn cell vref data ≠ some (.blob bs))

/-- The `Row::get` and `FromSql` premises of `KeyMetaEntry::new_from_sql`, per tag. -/
def KeyMetaRowReadContract (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames) (walksSql : rusqlite.error.Error → Prop)
    (rootSql : rusqlite.error.Error → ErrRoot) (db_tag : Std.I64)
    (data : database.utils.SqlField) : Prop :=
  (db_tag = 0#i64 ∨ db_tag = 1#i64 →
    ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
      database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql.column_result
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
        database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql)) ∧
  (db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 4#i64 →
    ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
      alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql.column_result
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
        alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql)) ∧
  (db_tag = 0#i64 ∨ db_tag = 1#i64 → sqlColumn cell vref data ≠ none →
    DateTimeFromSqlContract vref fsk) ∧
  (db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 4#i64 → sqlColumn cell vref data ≠ none →
    ExternalsMore.VecU8FromSqlSpec vref fsk)

/-- The `with_context` premises of `KeyMetaEntry::new_from_sql`: on `Ok`, then on a failed read. -/
def KeyMetaContextContract (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (walksSql : rusqlite.error.Error → Prop) (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) (db_tag : Std.I64) (data : database.utils.SqlField) : Prop :=
  (db_tag = 0#i64 → MetadataContextKeepsOk database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql
    .creationDate data) ∧
  (db_tag = 1#i64 → MetadataContextKeepsOk database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql
    .attestationExpirationDate data) ∧
  (db_tag = 2#i64 → MetadataContextKeepsOk alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql
    .attestationMacedPublicKey data) ∧
  (db_tag = 3#i64 → MetadataContextKeepsOk alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql
    .attestationRawPubKey data) ∧
  (db_tag = 4#i64 → MetadataContextKeepsOk alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql
    .sec1PublicKey data) ∧
  (db_tag = 0#i64 → (∀ i, sqlColumn cell vref data ≠ some (.integer i)) →
    RusqliteWithContextAssumption (T := database.DateTime) walksSql rootSql root .creationDate) ∧
  (db_tag = 1#i64 → (∀ i, sqlColumn cell vref data ≠ some (.integer i)) →
    RusqliteWithContextAssumption (T := database.DateTime) walksSql rootSql root
      .attestationExpirationDate) ∧
  (db_tag = 2#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
    RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root
      .attestationMacedPublicKey) ∧
  (db_tag = 3#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
    RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root
      .attestationRawPubKey) ∧
  (db_tag = 4#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
    RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root
      .sec1PublicKey)

/-- The formatting and `anyhow!` premises shared by the metadata readers, given the largest tag. -/
def MetaFormatContract (root : anyhow.Error → ErrRoot) (rejected : Prop) (db_tag : Std.I64)
    (maxTag : Int) : Prop :=
  (rejected → CoreFmtArgumentsFromStrNonconstSpec) ∧
  (rejected ∨ db_tag.val < 0 ∨ maxTag < db_tag.val → AllocFmtFormatSpec) ∧
  (db_tag.val < 0 ∨ maxTag < db_tag.val → AnyhowAdhocNewSpec root) ∧
  (db_tag.val < 0 ∨ maxTag < db_tag.val → AnyhowMustUseSpec)

/-- The formatting and `anyhow!` premises of `KeyMetaEntry::new_from_sql`. -/
def KeyMetaFormatContract (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (root : anyhow.Error → ErrRoot) (db_tag : Std.I64) (data : database.utils.SqlField) : Prop :=
  MetaFormatContract root (KeyMetaColumnRejected cell vref db_tag data) db_tag 4

/-- `data.get()` fails for the variant that `db_tag` names, in `BlobMetaEntry::new_from_sql`. -/
def BlobMetaColumnRejected (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue) (db_tag : Std.I64)
    (data : database.utils.SqlField) : Prop :=
  (db_tag = 0#i64 ∧ sqlColumn cell vref data ≠ some .null ∧
    ∀ i, sqlColumn cell vref data ≠ some (.integer i)) ∨
  ((db_tag = 1#i64 ∨ db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 5#i64) ∧
    ∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) ∨
  (db_tag = 4#i64 ∧ ∀ bs, sqlColumn cell vref data = some (.blob bs) → bs.length ≠ 16) ∨
  (db_tag = 6#i64 ∧ ∀ i : Std.I64, sqlColumn cell vref data = some (.integer i) →
    i.val < Std.I32.min ∨ Std.I32.max < i.val)

/-- The `Row::get` and `FromSql` premises of `BlobMetaEntry::new_from_sql`, per tag. -/
def BlobMetaRowReadContract (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames) (walksSql : rusqlite.error.Error → Prop)
    (rootSql : rusqlite.error.Error → ErrRoot) (db_tag : Std.I64)
    (data : database.utils.SqlField) : Prop :=
  (db_tag = 0#i64 →
    ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
      database.EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql.column_result
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
        database.EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql)) ∧
  (db_tag = 1#i64 ∨ db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 5#i64 →
    ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
      alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql.column_result
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
        alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql)) ∧
  (db_tag = 4#i64 →
    ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
      database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql.column_result
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
        database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql)) ∧
  (db_tag = 6#i64 →
    ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
      I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
        I32.Insts.RusqliteTypesFrom_sqlFromSql)) ∧
  (db_tag = 0#i64 → sqlColumn cell vref data ≠ none →
    EncryptedByFromSqlContract vref fsk) ∧
  (db_tag = 1#i64 ∨ db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 5#i64 →
    sqlColumn cell vref data ≠ none → ExternalsMore.VecU8FromSqlSpec vref fsk) ∧
  (db_tag = 4#i64 → sqlColumn cell vref data ≠ none → UuidFromSqlContract vref fsk) ∧
  (db_tag = 6#i64 → sqlColumn cell vref data ≠ none →
    ExternalsMore.I32FromSqlSpec vref fsk)

/-- The `with_context` premises of `BlobMetaEntry::new_from_sql`: on `Ok`, then on a failed read. -/
def BlobMetaContextContract (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (walksSql : rusqlite.error.Error → Prop) (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) (db_tag : Std.I64) (data : database.utils.SqlField) : Prop :=
  (db_tag = 0#i64 → MetadataContextKeepsOk database.EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql
    .encryptedBy data) ∧
  (db_tag = 1#i64 → MetadataContextKeepsOk alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql
    .salt data) ∧
  (db_tag = 2#i64 → MetadataContextKeepsOk alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql
    .iv data) ∧
  (db_tag = 3#i64 → MetadataContextKeepsOk alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql
    .aeadTag data) ∧
  (db_tag = 4#i64 → MetadataContextKeepsOk database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql
    .kmUuid data) ∧
  (db_tag = 5#i64 → MetadataContextKeepsOk alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql
    .publicKey data) ∧
  (db_tag = 6#i64 → MetadataContextKeepsOk I32.Insts.RusqliteTypesFrom_sqlFromSql
    .maxBootLevel data) ∧
  (db_tag = 0#i64 → sqlColumn cell vref data ≠ some .null →
    (∀ i, sqlColumn cell vref data ≠ some (.integer i)) →
    RusqliteWithContextAssumption (T := database.EncryptedBy) walksSql rootSql root .encryptedBy) ∧
  (db_tag = 1#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
    RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root .salt) ∧
  (db_tag = 2#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
    RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root .iv) ∧
  (db_tag = 3#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
    RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root .aeadTag) ∧
  (db_tag = 4#i64 →
    (∀ bs, sqlColumn cell vref data = some (.blob bs) → bs.length ≠ 16) →
    RusqliteWithContextAssumption (T := database.Uuid) walksSql rootSql root .kmUuid) ∧
  (db_tag = 5#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
    RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root .publicKey) ∧
  (db_tag = 6#i64 →
    (∀ i : Std.I64, sqlColumn cell vref data = some (.integer i) →
      i.val < Std.I32.min ∨ Std.I32.max < i.val) →
    RusqliteWithContextAssumption (T := Std.I32) walksSql rootSql root .maxBootLevel)

/-- The formatting and `anyhow!` premises of `BlobMetaEntry::new_from_sql`. -/
def BlobMetaFormatContract (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (root : anyhow.Error → ErrRoot) (db_tag : Std.I64) (data : database.utils.SqlField) : Prop :=
  MetaFormatContract root (BlobMetaColumnRejected cell vref db_tag data) db_tag 6

/-! ### Locked keys and parameters -/

/-- The set of locked key ids. -/
abbrev KeySet : Type :=
  HashSet Std.I64 RandomState alloc.alloc.Global

/-- A guard of the mutex around the set of locked key ids. -/
abbrev KeySetGuard : Type := MutexGuard KeySet

/-- `Mutex::lock` on the set of locked key ids. -/
noncomputable abbrev keySetLock (m : Mutex KeySet) :=
  Mutex.lock m

/-- `MutexGuard::deref_mut` on the guard of the set of locked key ids. -/
noncomputable abbrev keySetDerefMut (g : KeySetGuard) :=
  guardDerefMut g

/-- `HashSet::insert` on the set of locked key ids. -/
noncomputable abbrev keySetInsert (hs : KeySet) (k : Std.I64) :=
  HashSet.insert core.cmp.EqI64 I64.Insts.CoreHashHash
    rsBuildHasher hs k

/-- Assumption about an external function: `DerefMut` of `MutexGuard` (record
`ks2-ext-std-sync-poison-mutex-mutexguard-insts-coreopsderefderefmut-deref-mut`) at the set of
locked key ids, with the observation `held` of the set behind a guard now (for the guard that
`lock` returns, the set at acquisition; after a write, the guard that `back` gives holds the
written set). It is
`ExternalsMore.DerefMutAssumption` at the extracted symbol. Source: `std/src/sync/poison/mutex.rs`,
`DerefMut for MutexGuard` (a reference to the protected value, with no check).
Domain: guards of the set of locked key ids; call sites: database.rs:613-614
(`KeyIdLockDb::try_get`). -/
def KeySetDerefMutSpec (held : KeySetGuard → KeySet) : Prop :=
  ExternalsMore.DerefMutAssumption held keySetDerefMut

/-- Assumption about an external function: `HashSet::insert` (record
`ks2-ext-std-collections-hash-set-hashset-insert`) at the set of locked key ids (`i64`, whose `Eq`
is equality), with the observation `elems` of the ids in a set. It is
`ExternalsMore.HashSetInsertAssumption` at the extracted symbol. Source:
`std/src/collections/hash/set.rs`, `HashSet::insert` ("Returns whether the value was newly
inserted"). Idealisation: allocation never fails.
Domain: sets of `i64` below `usize::MAX` elements or that hold the id; call sites: database.rs:614
(`KeyIdLockDb::try_get`). -/
def KeySetInsertSpec (elems : KeySet → List Std.I64) : Prop :=
  ExternalsMore.HashSetInsertAssumption elems keySetInsert

/-- The comparison of two vectors of key parameters, as `Vec::eq` at the derived `eq` of
`KeyParameter`. -/
noncomputable abbrev keyParametersEq (a b : alloc.vec.Vec key_parameter.KeyParameter) :=
  vecPartialEq
    keyParameterEq a b

/-- The comparison of two optional key blobs (a blob and its metadata), as `Option::eq` at the
derived `eq` of the pair. -/
noncomputable abbrev blobInfoEq (a b : Option (alloc.vec.Vec Std.U8 × database.BlobMetaData)) :=
  optionEqFn (Pair.Insts.CoreCmpPartialEqPair (core.cmp.PartialEqVec core.cmp.PartialEqU8)
    blobMetaDataEqInst) a b

/-- Two metadata maps hold the same entry under every key, seen through `view`: what the derived
`eq` of `KeyMetaData` and `BlobMetaData` decides. -/
def metaEqv {V : Type} (view : MetaView V) (m n : I64Map V) : Prop :=
  ∀ k, view m k = view n k

/-- Two optional key blobs agree for the derived `eq` of `KeyEntry`: both absent, or both present
with the same bytes and blob metadata that hold the same entries (seen through `view`). -/
def blobInfoEqv (view : MetaView database.BlobMetaEntry) :
    Option (alloc.vec.Vec Std.U8 × database.BlobMetaData) →
      Option (alloc.vec.Vec Std.U8 × database.BlobMetaData) → Prop
  | none, none => True
  | some (x, m), some (y, n) => x = y ∧ metaEqv view m.data n.data
  | _, _ => False

/-- Status and signed timespec fields for one CLOCK_BOOTTIME observation. -/
structure BootClockRead where
  /-- Return status of `clock_gettime(CLOCK_BOOTTIME, ...)` (`0` on success). -/
  status : Std.I32
  /-- Signed whole seconds field (`tv_sec`) of the observed `timespec`. -/
  seconds : Std.I64
  /-- Signed nanoseconds field (`tv_nsec`) of the observed `timespec`. -/
  nanoseconds : Std.I64
deriving Inhabited

/-- The native sample observed during this invocation of `BootTime::now` (idealisation I3). -/
noncomputable opaque bootClockObservation : BootClockRead := Classical.choice inferInstance

/-- Convert a successful observation to milliseconds using checked signed arithmetic. -/
def bootClockMillis (clock : BootClockRead) (_ : clock.status.val = 0) : Result Std.I64 :=
  let product := clock.seconds.val * 1000
  let ms := product + clock.nanoseconds.val.tdiv 1000000
  if Std.I64.min ≤ product ∧ product ≤ Std.I64.max then
    if h : Std.I64.min ≤ ms ∧ ms ≤ Std.I64.max then ok (Std.I64.ofIntCore ms (by scalar_tac))
    else fail .integerOverflow
  else fail .integerOverflow

/-- Unproved assumption about keystore2 code: `utils::get_current_time_in_milliseconds` (record
`ks2-ext-utils-get-current-time-in-milliseconds`). A successful sample determines the signed
millisecond conversion.
Intent: utils.rs:512-521 and database.rs:835-837.
Domain: one CLOCK_BOOTTIME observation per call; call sites: database.rs:835-837. -/
def BootClockAssumption (clock : BootClockRead) (read : Result Std.I64) : Prop :=
  ∀ success : clock.status.val = 0, read = bootClockMillis clock success

/-- The RandomState constructor attempted by this HashMap default. Entropy failure panics in
std/src/hash/random.rs and std/src/sys/random; HashMap::with_hasher receives no seed.
Domain: the metadata maps in database.rs:139-162 and 210-238, including KeyEntry;
call sites: database.rs:139-162, 210-238, 708. -/
def MapSeedPanicAssumption {M S : Type} (seed : Result S) (mk : Result M) : Prop :=
  seed = fail .panic → mk = fail .panic

/-- HashMap default at a metadata entry type.
Domain: the seed initialization attempted in this map default; call sites: database.rs:139-162,
210-238, 708. -/
def MetaMapSeedPanicSpec (V : Type) : Prop :=
  MapSeedPanicAssumption std.hash.random.RandomState.Insts.CoreDefaultDefault.default
    (std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default Std.I64 V
      std.hash.random.RandomState.Insts.CoreDefaultDefault)

end Keystore2Verify.Database
