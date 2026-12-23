/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore

/-! # Definitions for the statements about `globals.rs` and `super_key.rs`

The hash maps, the `Option` helpers and the clones that these two files use are declared only by
their type in the translation. This file states what the statements assume about them. It contains
definitions only: nothing here is an axiom and nothing is proved.

* A hash map `HashMap K V` is opaque. An assumption takes the observation `ents`, the list of its
  `(key, value)` entries, as a parameter. Nothing is said about the order of the entries.
* An assumption says only as much as the statements need. Each assumption cites the record of the
  function it is about, and an effect (a lock, a service call, a random number) is never assumed
  here: the statements take such an outcome as an inline hypothesis.
* Idealisation: allocation never fails. An assumption that says a call does not fail holds for
  the real functions only while memory lasts.

The `Specs.Defs.SuperKey` file reuses the assumptions of this file. -/

namespace Keystore2Verify.Globals
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals
open alloc.string.String.Insts renaming CoreFmtDisplay → StringDisplay
open anyhow.Error.Insts renaming CoreConvertFrom → anyhowFrom
open binder.StatusCode.Insts renaming CoreErrorError → statusErrorError
open binder.Strong.Insts
open core.iter.adapters.map
open core.iter.adapters.map.Map.Insts
open core.iter.traits.iterator
open core.iter.traits.iterator.Iterator
open core.ops.function
open core.option
open core.option.Option.Insts
open std.collections.hash.map
open std.collections.hash.map.Values.Insts
open std.hash.random

/-! ## Hash maps -/

/-- The hash map type that both files use: the default hasher and the global allocator. -/
abbrev HMap (K V : Type) : Type :=
  HashMap K V RandomState alloc.alloc.Global

/-- The observation of a hash map: the list of its entries. -/
abbrev Entries (K V : Type) : Type := HMap K V → List (K × V)

/-- The keys of the entries `l` are pairwise different: a hash map has at most one entry for each
key. -/
def NodupKeys {K V : Type} (l : List (K × V)) : Prop := (l.map Prod.fst).Nodup

/-- The entries of `m'` are those of `m` with the key `k` bound to `v`: every entry of `m` with
another key stays, the entry with the key `k` is `(k, v)`, and `m'` has one entry for each key.
Up to the order of the entries this fixes the list `ents m'`. -/
def MapUpdate {K V M : Type} (ents : M → List (K × V)) (m m' : M) (k : K) (v : V) : Prop :=
  (∀ e, e ∈ ents m' ↔ e = (k, v) ∨ (e ∈ ents m ∧ e.1 ≠ k)) ∧ NodupKeys (ents m')

/-- Assumption about `HashMap::get` (register record
`ks2-ext-std-collections-hash-map-hashmap-get`). `get m k` never panics, and it returns `some v`
exactly when `(k, v)` is an entry. The keys of the maps in these files are compared by an `Eq`
that is equality of values. Idealisation: hashing never panics.
Domain: every map and key of the closed instances `DevicesGetSpec`, `SecLevelGetSpec`,
`SuperKey.MetaGetSpec` and `SuperKey.UserKeysGetSpec`, whose key types have a derived `Eq` and
`Hash` and whose hasher is `RandomState`;
call sites: all translated uses (not restricted). -/
def HashMapGetAssumption {K V : Type} (ents : Entries K V)
    (get : HMap K V → K → Result (Option V)) : Prop :=
  ∀ m k, ∃ r, get m k = ok r ∧ ∀ v, r = some v ↔ (k, v) ∈ ents m

/-- Assumption about `HashMap::insert` (register record
`ks2-ext-std-collections-hash-map-hashmap-insert`). Every map has one entry for each key.
`insert m k v` never panics, the map it returns binds `k` to `v` and keeps every other entry, and
it returns the value that `m` bound to `k`, if any. Idealisation: allocation never fails, and a
full map can grow. Source: `std/src/collections/hash/map.rs`, `HashMap::insert`.
This is the shape of the assumption: `MapUpdate` compares keys by Lean equality, so it fits only a
key type whose `Eq` is equality of values and whose `Hash` and `drop` run no code that can panic.
The closed instances `DevicesInsertSpec` and `SecLevelInsertSpec` fix the key types `Uuid` (a
`[u8; 16]` with derived `Eq` and `Hash`) and `SecurityLevel` (an `i32` with derived `Eq` and
`Hash`), and the hasher `RandomState`; `SuperKey.MetaInsertSpec` fixes the tag type `i64`.
Domain: every map, key and value of the closed instances;
call sites: all translated uses (not restricted). -/
def HashMapInsertAssumption {K V M : Type} (ents : M → List (K × V))
    (insert : M → K → V → Result (Option V × M)) : Prop :=
  (∀ m, NodupKeys (ents m)) ∧
  ∀ m k v, ∃ old m', insert m k v = ok (old, m') ∧ MapUpdate ents m m' k v ∧
    ∀ x, old = some x ↔ (k, x) ∈ ents m

/-- `HashMap::new` with the hasher `RandomState`: the shared assumption about this external
function, `ExternalsMore.HashMapNewSpec`, with the property that the entries `ents` of the map are
empty. If the hasher seed is available, the call never panics and returns a map with no entry.
Domain: maps with the hasher `RandomState`; call sites: globals.rs:142; enforcements.rs:164. -/
abbrev HashMapNewEmptySpec (K V : Type) (ents : Entries K V) : Prop :=
  ExternalsMore.HashMapNewSpec K V (fun m => ents m = [])

/-- `Default::default` of a hash map with the hasher `RandomState`: the shared assumption about this
external function, `ExternalsMore.HashMapDefaultSpec`, with the property that the entries `ents`
of the map are empty. If the hasher seed is available, the call never panics and returns a map
with no entry.
Domain: maps with the hasher `RandomState`; call sites: globals.rs:143; super_key.rs:284 (the
derived `Default` of `SkmState`); entropy.rs:31; apc.rs:167. -/
abbrev HashMapDefaultEmptySpec (K V : Type) (ents : Entries K V) : Prop :=
  ExternalsMore.HashMapDefaultSpec K V (fun m => ents m = [])

/-- The iterator over the values of a hash map. -/
abbrev Vals (K V : Type) : Type := Values K V

/-- Assumption about `HashMap::values` (register record
`ks2-ext-std-collections-hash-map-hashmap-values`). `values m` never panics. The values that the
returned iterator has left, `elems it` in the order of iteration, are the values of the entries of
`m`, each as many times as it occurs. Source: `std/src/collections/hash/map.rs`, `HashMap::values`
(an iterator over the table, no allocation). The map type `M` and the iterator type `I` are
parameters of the shape only; the closed instance `DevicesValuesSpec` fixes the map
`devices_by_uuid` and its `Values` iterator.
Domain: every map of the closed instance;
call sites: all translated uses (not restricted). -/
def HashMapValuesAssumption {K V M I : Type} (ents : M → List (K × V)) (elems : I → List V)
    (values : M → Result I) : Prop :=
  ∀ m, ∃ it, values m = ok it ∧ (elems it).Perm ((ents m).map Prod.snd)

/-- The shape of the assumption about `next` of the `Values` iterator (register record
`ks2-ext-std-collections-hash-map-values-insts-coreitertraitsiteratoriteratorsharedav-next`).
`next it` never panics. It returns the first value that is left and an iterator that has the
rest, or `None` when no value is left, with an iterator that still has no value left (`Values`
is fused). Source: `std/src/collections/hash/map.rs`, `Iterator for Values` and `FusedIterator for
Values`. The iterator type `I` is a parameter of the shape only; the closed instance
`DevicesValuesNextSpec` fixes the fused `Values` iterator of `devices_by_uuid`.
Domain: every iterator of the closed instance;
call sites: all translated uses (not restricted). -/
def ValuesNextAssumption {V I : Type} (elems : I → List V)
    (next : I → Result (Option V × I)) : Prop :=
  ∀ it, (elems it = [] → ∃ it', next it = ok (none, it') ∧ elems it' = []) ∧
    ∀ x xs, elems it = x :: xs → ∃ it', next it = ok (some x, it') ∧ elems it' = xs

/-! ## Iterator adapters -/

/-- Assumption about `Iterator::map` (register record
`ks2-ext-core-iter-traits-iterator-iterator-map-default`). `map i f` never panics, and it pairs the
iterator with the function. Source: `core/src/iter/traits/iterator.rs`, `Iterator::map`
(`Map::new(self, f)`).
Domain: the closed instance `DevicesMapSpec`; call sites: globals.rs:123 (through
`DevicesMapSpec`). -/
def IteratorMapAssumption {I F : Type} (map : I → F → Result (Map I F)) :
    Prop :=
  ∀ i f, map i f = ok ⟨i, f⟩

/-- Assumption about `next` of the `Map` adapter (register record
`ks2-ext-core-iter-adapters-map-map-insts-coreitertraitsiteratoriterator-next`). `next` of the
adapter takes the next item of the inner iterator and applies the function to it, as the
standard library does. Source: `core/src/iter/adapters/map.rs`, `Iterator for Map`
(`self.iter.next().map(&mut self.f)`).
Domain: the closed instance `DevicesMapNextSpec`; call sites: globals.rs:124 (through `collect`
and `DevicesMapNextSpec`). -/
def IterMapNextAssumption {I F A B : Type} (it : Iterator I A)
    (fm : FnMut F A B)
    (next : Map I F →
      Result (Option B × Map I F)) : Prop :=
  ∀ i f, next ⟨i, f⟩ = (do
    let (o, i') ← it.next i
    match o with
    | none => ok (none, ⟨i', f⟩)
    | some x => do
      let (y, f') ← fm.call_mut f x
      ok (some y, ⟨i', f'⟩))

/-! ## `Option` helpers and clones -/

/-- Assumption about an external function, over `as_ref` of an option: the call never panics and
returns the same option (the translation erases the reference that Rust's `Option<&T>` holds).
Source: `core/src/option.rs`, `Option::as_ref`.
Domain: every option, every `T`;
call sites: all translated uses (not restricted). -/
def OptionAsRefAssumption {T : Type} (as_ref : Option T → Result (Option T)) : Prop :=
  ∀ o, as_ref o = ok o

/-- Assumption about `Option::as_ref` (register record `ks2-ext-core-option-option-as-ref`):
`OptionAsRefAssumption` at the extracted symbol. The call never panics and returns the same
option.
Domain: every option, every `T`;
call sites: all translated uses (not restricted). -/
def OptionAsRefSpec (T : Type) : Prop :=
  OptionAsRefAssumption (Option.as_ref (T := T))

/-- Assumption about an external function, over the `default` of an option: the call never panics
and returns `None`. Source: `core/src/option.rs`, `Default for Option`. This is the one definition
of the shape: `Database.OptionDefaultAssumption` and `Utils.OptionDefaultAssumption` abbreviate it.
Domain: every `T`;
call sites: all translated uses (not restricted). -/
def OptionDefaultAssumption {T : Type} (default : Result (Option T)) : Prop :=
  default = ok none

/-- Assumption about `Option::default` (register record
`ks2-ext-core-option-option-insts-coredefaultdefault-default`): `OptionDefaultAssumption` at the
extracted symbol. The call never panics and returns `None`. Source: `core/src/option.rs`,
`Default for Option`.
Domain: every type;
call sites: all translated uses (not restricted). -/
def OptionDefaultSpec (T : Type) : Prop :=
  OptionDefaultAssumption (CoreDefaultDefault.default T)

/-- Assumption about an external function, over the clone `clone` of a Binder handle, a predicate
`issued` on handles (the handles that the instance covers, by where they come from), an observation
`ident` of the Binder object behind a handle and the observation `weak` of the call (`weak d`: the
largest weak count, at any time during the call `clone d`, of the native objects behind `d` that the
call counts: the NDK object `AIBinder` of the handle and, for a proxy, the `IBinder` that it holds;
the weak count also counts the strong references): the clone of a handle `d` that satisfies
`issued`, while that count stays at most `0xfffff`, never panics, and returns a handle that
satisfies `issued` and refers to the same Binder object.
The clone increments the native reference counts of the `AIBinder` (`AIBinder_incStrong`, which
increments the weak count first), and libutils terminates the process when an increment or a
release reads a count above `MAX_COUNT` (`0xfffff`; system/core `libutils/binder/RefBase.cpp`
148-159, 453-464, 502-506, 567-575, 592-596 at android-17.0.0_r1), before the clone converts the
handle. The conversion of a proxy associates its class (`AIBinder::associateClass` in
frameworks/native `libs/binder/ndk/ibinder.cpp`), which reads the interface descriptor through
`getBinder()`: that returns a copy of the strong pointer to the `IBinder`, so the count of the
`IBinder` goes up and down once more, and its release also terminates the process on such a count
(`decWeak` in `RefBase.cpp`). The two objects are counted apart, so the bound is on both. Such a
count needs more than a million live references to one object. Conversely, because libutils
`RefBase.cpp` terminates whenever a count exceeds `MAX_COUNT` (`0xfffff`), returning `ok d'`
implies `weak d ≤ 0xfffff`. No converse is stated for `issued`: whether `d` came from a generated
binder interface is a world-provenance hypothesis rather than a property enforced by every
returning clone.
Domain: handles that satisfy `issued`, Binder objects whose native objects (the `AIBinder` and the
`IBinder` it holds) keep a weak count of at most `0xfffff` during the call; call sites:
globals.rs:117, 123 (through `StrongCloneSpec`). -/
def StrongCloneAssumption {H β : Type} (issued : H → Prop) (ident : H → β) (weak : H → Nat)
    (clone : H → Result H) : Prop :=
  (∀ d, issued d → weak d ≤ 0xfffff → ∃ d', clone d = ok d' ∧ issued d' ∧ ident d' = ident d) ∧
  (∀ d d', clone d = ok d' → weak d ≤ 0xfffff)

/-- Assumption about the clone of a binder handle (register record
`ks2-ext-binder-strong-insts-corecloneclone-clone`): `StrongCloneAssumption` at the extracted
symbol. `issued d` says where `d` comes from: `d` is a handle that the `FromIBinder::try_from` that
`declare_binder_interface!` generates for the interface returned (a proxy of a remote object, or the
stub of a local one) or that the generated `new_binder` of the interface returned (a local stub); a
clone of such a handle is again one that this `try_from` returned. For such a handle the `AIBinder`
already has the class of the interface, or a class with the same interface descriptor (`try_from`
associates it, `new_binder` creates the object with it), so `FromIBinder::try_from(d.as_binder())`
succeeds and gives a handle of the same Binder object. A handle that other code builds is not
covered, even when its type is that of a generated interface: for example a proxy made with
`Proxy::from_binder` and `Strong::new` over a binder whose class was never associated, for which the
conversion fails when the object is dead or has another interface, so that the clone panics; nor is
a handle that a hand-written `FromIBinder::try_from` returned. Lean cannot write this restriction on
`inst`, because the translation has no generated instance. `ident` observes the Binder object,
which is what `Strong` compares in its `PartialEq` (`as_binder()`). Source: AOSP
`libs/binder/rust/src/binder.rs`, `Clone for Strong<I>`
(`FromIBinder::try_from(self.0.as_binder()).unwrap()`). The count premise and the run that is not
stated are those of `StrongCloneAssumption`, with the observation `weak`.
The interface type `T` is universe-polymorphic, so that the instance covers keystore2's
`dyn IKeyMintDevice` (`ExternalsMore.KeyMintDevice`, a `Type 1`).
Domain: handles that satisfy `issued`: the KeyMint devices that keystore2 stores
(globals.rs:350), all of which `connect_keymint` gets through the generated `FromIBinder::try_from`,
from the service manager or from the compat service's reply (globals.rs:247, 264), or, for KeyMint
v1 and Keymaster, from the generated `new_binder` of the compatibility wrapper (globals.rs:296, 306;
km_compat.rs:166); Binder objects whose native objects (the `AIBinder` and the `IBinder` it holds)
keep a weak count of at most `0xfffff` during the call; call sites: globals.rs:117, 123. -/
def StrongCloneSpec {T : Type _} {β : Type} (inst : binder.FromIBinder T)
    (issued : binder.Strong T → Prop) (ident : binder.Strong T → β)
    (weak : binder.Strong T → Nat) : Prop :=
  StrongCloneAssumption issued ident weak (CoreCloneClone.clone inst)

/-- Assumption about an external function `clone`: it never panics and returns an equal value.
Idealisation: allocation never fails.
Domain: the closed instance `KmHwInfoCloneSpec`; call sites: globals.rs:117 (through
`KmHwInfoCloneSpec`). -/
def CloneIdAssumption {T : Type} (clone : T → Result T) : Prop :=
  ∀ x, clone x = ok x

open android_hardware_security_keymint.aidl.android.hardware.security.keymint in
/-- The hardware information of a KeyMint device. -/
abbrev KmHwInfo : Type := KeyMintHardwareInfo.KeyMintHardwareInfo

open android_hardware_security_keymint.aidl.android.hardware.security.keymint in
open KeyMintHardwareInfo.KeyMintHardwareInfo.Insts.CoreCloneClone renaming clone → hwInfoClone in
/-- Assumption about `Clone::clone` of the KeyMint AIDL parcelable `KeyMintHardwareInfo`:
`CloneIdAssumption` at the extracted symbol. The call never panics and returns an equal value.
Source: the generated parcelable derives `Clone`, which clones each field. Idealisation:
allocation never fails.
Domain: every hardware information;
call sites: all translated uses (not restricted). -/
def KmHwInfoCloneSpec : Prop :=
  CloneIdAssumption hwInfoClone

open android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel in
/-- The security level type of KeyMint. -/
abbrev SecLevel : Type := SecurityLevel

/-! ## The map of KeyMint devices

The closed instances of the assumptions above, at the two maps of `DevicesMap<T>`. -/

/-- A KeyMint device with its hardware information, as the map `devices_by_uuid` stores it. -/
abbrev Device (T : Type _) : Type := binder.Strong T × KmHwInfo

open database.Uuid.Insts renaming CoreCmpEq → uuidEq, CoreHashHash → uuidHash
open RandomState.Insts renaming CoreHashBuildHasherDefaultHasher → rsHasher
open core.borrow.Borrow renaming Blanket → borrowSelf

/-- `HashMap::get` on `devices_by_uuid`.
Domain: every map `devices_by_uuid` of a `DevicesMap<T>` and every key, every `T`;
call sites: all translated uses (not restricted). -/
abbrev DevicesGetSpec {T : Type _} (ents : Entries database.Uuid (Device T)) : Prop :=
  HashMapGetAssumption ents
    (HashMap.get uuidEq uuidHash rsHasher (borrowSelf database.Uuid)
      uuidHash uuidEq)

open android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel in
open SecurityLevel.Insts renaming CoreCmpEq → secEq, CoreHashHash → secHash in
/-- `HashMap::get` on `uuid_by_sec_level`.
Domain: every map `uuid_by_sec_level` and every level;
call sites: all translated uses (not restricted). -/
abbrev SecLevelGetSpec (ents : Entries SecLevel database.Uuid) : Prop :=
  HashMapGetAssumption ents
    (HashMap.get secEq secHash rsHasher (borrowSelf SecLevel)
      secHash secEq)

/-- `HashMap::insert` on `devices_by_uuid`.
Domain: every map `devices_by_uuid` of a `DevicesMap<T>`, key and value, every `T`
(universe-polymorphic, so keystore2's `dyn IKeyMintDevice` too);
call sites: all translated uses (not restricted). -/
abbrev DevicesInsertSpec {T : Type _} (ents : Entries database.Uuid (Device T)) : Prop :=
  HashMapInsertAssumption ents (HashMap.insert uuidEq uuidHash rsHasher)

open android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel in
open SecurityLevel.Insts renaming CoreCmpEq → secEq, CoreHashHash → secHash in
/-- `HashMap::insert` on `uuid_by_sec_level`.
Domain: every map `uuid_by_sec_level`, level and `Uuid`;
call sites: all translated uses (not restricted). -/
abbrev SecLevelInsertSpec (ents : Entries SecLevel database.Uuid) : Prop :=
  HashMapInsertAssumption ents (HashMap.insert secEq secHash rsHasher)

open globals.DevicesMap.dev_by_sec_level.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0UuidOptionTupleStrongKeyMintHardwareInfoUuid → bySecLevelFnOnce
in
/-- `Option::and_then` at the call of `dev_by_sec_level`: on `None` it returns `None` and drops the
closure unused, and on `Some x` it returns what the closure returns on `x` (the shared assumption
`ExternalsMore.OptionAndThenAssumption` at this closure). The `None` case is stated here at this
closure only: the closure of `dev_by_sec_level` (globals.rs:111) captures `&self`, a shared
reference, so dropping it runs no code. Its translated type is also that of a closure that owns a
`DevicesMap`, whose drop could run the destructor of a handle; such a closure is not this one, and
the type is not in `ExternalsMore.DropSafe`.
Domain: the closure of `dev_by_sec_level`; call sites: globals.rs:111. -/
abbrev DevBySecLevelAndThenSpec {T : Type _} (inst : binder.FromIBinder T) : Prop :=
  (∀ f, Option.and_then (bySecLevelFnOnce inst) none f = ok none) ∧
  ExternalsMore.OptionAndThenAssumption (bySecLevelFnOnce inst)
    (Option.and_then (bySecLevelFnOnce inst))

open globals.DevicesMap.devices.closure.Insts renaming
  CoreOpsFunctionFnMutTupleShared0PairStrongKeyMintHardwareInfoPairStrongSecurityLevel →
    devicesFnMut
open Values.Insts renaming
  CoreIterTraitsIteratorIteratorSharedAV → valuesIter

/-- `HashMap::values` on `devices_by_uuid`.
Domain: every map `devices_by_uuid` of a `DevicesMap<T>`, every `T` (universe-polymorphic, so
keystore2's `dyn IKeyMintDevice` too);
call sites: all translated uses (not restricted). -/
abbrev DevicesValuesSpec {T : Type _} (ents : Entries database.Uuid (Device T))
    (elems : Vals database.Uuid (Device T) → List (Device T)) : Prop :=
  HashMapValuesAssumption ents elems HashMap.values

/-- `next` of the `Values` iterator over the devices.
Domain: every `Values` iterator of `devices_by_uuid`, every `T` (universe-polymorphic);
call sites: all translated uses (not restricted). -/
abbrev DevicesValuesNextSpec {T : Type _}
    (elems : Vals database.Uuid (Device T) → List (Device T)) : Prop :=
  ValuesNextAssumption elems
    (CoreIterTraitsIteratorIteratorSharedAV.next
      (K := database.Uuid) (V := Device T))

/-- `Iterator::map` over the values of `devices_by_uuid` with the closure of `devices`.
Domain: the closure of `devices`, every `T` (universe-polymorphic); call sites: globals.rs:123. -/
abbrev DevicesMapSpec {T : Type _} (inst : binder.FromIBinder T) : Prop :=
  IteratorMapAssumption (map.default
    (valuesIter database.Uuid (Device T)) (devicesFnMut inst))

/-- `next` of the `Map` adapter over the values of `devices_by_uuid`.
Domain: the closure of `devices`, every `T` (universe-polymorphic); call sites: globals.rs:124
(through `collect`). -/
abbrev DevicesMapNextSpec {T : Type _} (inst : binder.FromIBinder T) : Prop :=
  IterMapNextAssumption (valuesIter database.Uuid (Device T)) (devicesFnMut inst)
    (CoreIterTraitsIteratorIterator.next
      (valuesIter database.Uuid (Device T)) (devicesFnMut inst))

/-! ## The name of the remotely provisioned component -/

/-- The descriptor of the AIDL interface `IRemotelyProvisionedComponent`, as the generated code
returns it (`get_descriptor`, fvs-harness/aidl/android_hardware_security_rkp/src/lib.rs:34; the
translation defines it). -/
def rpcDescriptor : String := "android.hardware.security.keymint.IRemotelyProvisionedComponent"

/-- The service name that `get_remotely_provisioned_component_name` builds for a security level:
the descriptor followed by `/default` for `TRUSTED_ENVIRONMENT` (1) and by `/strongbox` for
`STRONGBOX` (2), and no name for any other level (globals.rs:431-449, built with `to_owned` and
`push_str` since the translation patch of these two lines; the instance names `default` and
`strongbox` of the IRemotelyProvisionedComponent HAL). -/
def rpcInstanceName (sl : SecLevel) : Option String :=
  if sl = 1#i32 then some (rpcDescriptor ++ "/default")
  else if sl = 2#i32 then some (rpcDescriptor ++ "/strongbox")
  else none

/-! ## Errors and context calls -/

open android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode in
/-- The error code of KeyMint. -/
abbrev KmErrorCode : Type := ErrorCode

open android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode in
/-- Assumption about an external constant: `ErrorCode::HARDWARE_TYPE_UNAVAILABLE` of the KeyMint
AIDL enum `ErrorCode` is -68. It is `ExternalsMore.AidlConstAssumption` at the extracted symbol.
Source: ErrorCode.aidl (fvs-harness/aidl/android_hardware_security_keymint/src/lib.rs:180).
Domain: the constant; call sites: globals.rs:450. -/
def HardwareTypeUnavailableSpec : Prop :=
  ExternalsMore.AidlConstAssumption ErrorCode.HARDWARE_TYPE_UNAVAILABLE (-68)#i32

/-- The error `e` has the root cause `error::Error::Km(ec)`. -/
def KmRoot (root : anyhow.Error → ErrRoot) (ec : KmErrorCode) (e : anyhow.Error) : Prop :=
  root e = ErrRoot.ks (error.Error.Km ec)

open core.result.Result.Insts.AnyhowContext in
open anyhow.context.ext.StdError renaming Blanket → StdBlanket in
open error.Error.Insts renaming CoreErrorError → KsErrorError in
/-- A call `Err(keystore2_error).context(format!(..))` on a result that holds a `T`. The root
cause of the new error is the keystore2 error, and an `Ok` stays `Ok`.
Domain: every keystore2 error (no variant of `error::Error` has a source, error.rs, so the context
error's cause chain ends at it), every `String` context, every `T`;
call sites: all translated uses (not restricted). -/
abbrev KsCtxSpec (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ResultContextAssumption (fun x => ErrRoot.ks x) root
    (context (T := T) (StdBlanket KsErrorError) StringDisplay)

open core.result.Result.Insts.AnyhowContext in
open anyhow.context.ext.StdError renaming Blanket → StdBlanket in
open rustutils.android.system_properties.PropertyWatcherError.Insts
  renaming CoreErrorError → WatcherErrorError in
/-- A call `r.context(..)` with a `String` message on a result that holds a `T` and a property
watcher error. The new error has no class that the model knows (`ErrRoot.other`), and an `Ok`
stays `Ok`.
Domain: every `PropertyWatcherError` and every `String` context. In rustutils at
android-17.0.0_r1 the only variants of `PropertyWatcherError` with a source are `BadNameError` (a
`NulError`) and `BadCString` (a `Utf8Error`), so no keystore2 error can be the root cause of any
of them (and `wait_for_value` wraps the result of its read callback in `Ok`);
call sites: all translated uses (not restricted). -/
abbrev WatcherCtxSpec (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ResultContextAssumption (fun _ => ErrRoot.other) root
    (context (T := T) (StdBlanket WatcherErrorError) StringDisplay)

/-- Assumption about `anyhow::Error::from` at a binder status code (register record
`ks2-ext-anyhow-error-insts-coreconvertfrom-from`). The call never panics and the root cause of
the error is not a class that the model knows (`ErrRoot.other`). Idealisation: allocation never
fails.
Domain: every binder `StatusCode` (an `i32` newtype with no source);
call sites: all translated uses (not restricted). -/
def StatusCodeFromSpec (root : anyhow.Error → ErrRoot) : Prop :=
  ErrorFromAssumption root (fun _ => ErrRoot.other)
    (anyhowFrom statusErrorError).«from»

/-- State of the single shared `BOOT_COMPLETED` atomic flag (globals.rs:455, 460-482):
`value` is the boolean flag value (initially `false`) and `released` records whether
`await_boot_completed` has completed its successful `watch_for_boot_completed` loop and executed
`BOOT_COMPLETED.store(true, Ordering::Release)`. -/
structure BootFlagState where
  /-- Current boolean value stored in `BOOT_COMPLETED`. -/
  value : Bool
  /-- Whether `await_boot_completed` has performed the `Ordering::Release` store of `true`. -/
  released : Bool
deriving DecidableEq

/-- Process-start state of `BOOT_COMPLETED`: `AtomicBool::new(false)` before boot completion
(globals.rs:455). -/
def BootFlagState.init : BootFlagState :=
  { value := false, released := false }

/-- Successful post-watch transition of `await_boot_completed` (globals.rs:472-477): once
`watch_for_boot_completed` returns `Ok(())`, the flag is stored as `true` with
`Ordering::Release`. -/
def BootFlagReleaseTransition (_pre post : BootFlagState)
    (storeOrd : core.sync.atomic.Ordering) : Prop :=
  storeOrd = core.sync.atomic.Ordering.Release ∧ post = { value := true, released := true }

/-- Observation of the shared `BOOT_COMPLETED` atomic flag across `await_boot_completed` and
`boot_completed` (globals.rs:455-482). -/
structure BootFlagObs where
  /-- Initial state of `BOOT_COMPLETED` at process start. -/
  initial : BootFlagState
  /-- Atomic memory ordering used when `await_boot_completed` stores `true`. -/
  storeOrdering : core.sync.atomic.Ordering
  /-- Post-state of `BOOT_COMPLETED` after `watch_for_boot_completed` succeeds. -/
  afterWatch : BootFlagState → BootFlagState
  /-- Boolean value returned by an atomic load at a given flag state and memory ordering. -/
  loadVal : BootFlagState → core.sync.atomic.Ordering → Bool

/-- Unproved assumption about keystore2 code: the shared `BOOT_COMPLETED` atomic flag across
`globals::BOOT_COMPLETED`, `AtomicBool::load(..., Ordering::Acquire)` in `boot_completed`, and
the `Ordering::Release` store in `globals::await_boot_completed` (globals.rs:455-482):
* the shared flag starts at `BootFlagState.init` (`value = false`, `released = false`);
* when `await_boot_completed` returns normally (after `watch_for_boot_completed` succeeds), it
  transitions the flag by `BootFlagReleaseTransition` (storing `true` with `Ordering::Release`);
* an `Acquire` load at state `s` observes `obs.loadVal s Ordering.Acquire = s.value` (before the
  watch completes, `false` is observed and `true` is not forced; after the `Release` store
  happens-before the `Acquire` load, `true` is observed and `false` is rejected).
Intent: globals.rs:454-482 (boot completion flag and its Release/Acquire synchronization) and
gc.rs:138-149 (GC skips permanent state changes until `boot_completed()` returns `true`).
Domain: runs of `boot_completed` at state `s` (before or synchronized-after `await_boot_completed`'s
`Release` store), with `await_boot_completed` as the sole writer of `BOOT_COMPLETED`;
call sites: globals.rs:461. -/
def BootFlagAssumption (obs : BootFlagObs) (s : BootFlagState)
    (bootStatic : Result (core.sync.atomic.Atomic Bool (core.sync.atomic.private.Align1 Std.U8)))
    (loadFn : core.sync.atomic.Atomic Bool (core.sync.atomic.private.Align1 Std.U8) →
      core.sync.atomic.Ordering → Result Bool)
    (awaitFn : Result Unit) : Prop :=
  obs.initial = BootFlagState.init ∧
  (awaitFn = ok () → ∀ pre, BootFlagReleaseTransition pre (obs.afterWatch pre) obs.storeOrdering) ∧
  (∀ st, obs.loadVal st core.sync.atomic.Ordering.Acquire = st.value) ∧
  (∀ a b, bootStatic = ok a → loadFn a core.sync.atomic.Ordering.Acquire = ok b →
    b = obs.loadVal s core.sync.atomic.Ordering.Acquire)

/-- Unproved assumption about keystore2 code: `globals::BOOT_COMPLETED`, `AtomicBool::load`, and
`globals::await_boot_completed` (record `ks2-ext-globals-await-boot-completed`), the closed
instance of `BootFlagAssumption` at snapshot `s`.
Intent: globals.rs:454-482 and gc.rs:138-149.
Domain: runs of `boot_completed` at state `s` (before or synchronized-after `await_boot_completed`'s
`Release` store), with `await_boot_completed` as the sole writer of `BOOT_COMPLETED`;
call sites: globals.rs:461. -/
def BootFlagContract (obs : BootFlagObs) (s : BootFlagState) : Prop :=
  BootFlagAssumption obs s globals.BOOT_COMPLETED core.sync.atomic.AtomicBoolAlign1U8.load
    globals.await_boot_completed

end Keystore2Verify.Globals
