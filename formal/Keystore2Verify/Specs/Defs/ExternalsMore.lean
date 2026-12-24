/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals

/-!
# Assumptions about external functions that several spec files share

An assumption here is used by the statements of more than one Rust file. Each closed assumption
cites one externals record, and is the only closed proposition that cites it. The spec files use it
through an abbreviation of their own. Nothing here is an axiom and nothing is proved.
-/

namespace Keystore2Verify.ExternalsMore
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- Assumption about an external function, over the function `clone`: `clone t` never panics and
returns a value equal to `t`.
Domain: every `HardwareAuthToken`; call sites: all translated uses (not restricted). -/
def HardwareAuthTokenCloneAssumption
    (clone : HardwareAuthToken.HardwareAuthToken →
      Result HardwareAuthToken.HardwareAuthToken) : Prop :=
  ∀ t, clone t = ok t

/-- Assumption about an external function: `Clone::clone` of the KeyMint AIDL parcelable
`HardwareAuthToken`.
It is `HardwareAuthTokenCloneAssumption` at the extracted symbol. Idealisation: allocation never
fails (the clone copies the `mac` vector). Source: the AIDL stand-in derives `Clone` for
`HardwareAuthToken`, and a derived clone copies each field.
Domain: every `HardwareAuthToken`; call sites: all translated uses (not restricted). -/
def HardwareAuthTokenCloneSpec : Prop :=
  HardwareAuthTokenCloneAssumption HardwareAuthToken.HardwareAuthToken.Insts.CoreCloneClone.clone

/-- Assumption about an external function, over the function `must_use`: the call never panics and
returns its argument.
Domain: every `anyhow::Error`; call sites: all translated uses (not restricted). -/
def AnyhowMustUseAssumption (must_use : anyhow.Error → Result anyhow.Error) : Prop :=
  ∀ e : anyhow.Error, must_use e = ok e

/-- Assumption about an external function: `anyhow::__private::must_use` (record
`ks2-ext-anyhow-private-must-use`) never panics and returns its argument. It is
`AnyhowMustUseAssumption` at the extracted symbol. Source: `anyhow` 1.0.102, src/lib.rs:698-700
(`__private::must_use` returns the error it is given).
Domain: every `anyhow::Error`; call sites: all translated uses (not restricted). -/
def AnyhowMustUseSpec : Prop := AnyhowMustUseAssumption anyhow.__private.must_use

/-! ## Values that are dropped

The translation runs no destructor: dropping a value has no effect in the model and cannot panic.
A Rust destructor can panic or have an effect. An assumption about a function that drops a value
it was given (an unused closure, predicate, context or default) states that case only for a type
in the list `DropSafe`, as a premise `DropSafe F → …`; for any other type it states nothing there.
Each constructor of `DropSafe` is one type that keystore2 passes to such a function, and says why
dropping a value of that type runs no code that can panic. No constructor leaves a type parameter
free in that type: the translation erases references, so a closure that borrows a value has the
type of a closure that owns it, and an owned value of a generic type can run any destructor.
The constructors are Lean types, and distinct Rust types with the same Lean representation share
them: `AppUid` and `KeyIdGuard` are both `i64` in the translation, so a closure that captures
`&uid` and one that owns a key id guard have the same type. So no constructor is a type that is
also the translated type of a value whose destructor runs code (`KeyIdGuard`, the one such type
that the translation defines, database.rs:629). Where such a type is passed, an assumption takes a
premise on the value that its drop returns (`drops f`, as for the closure of
`read_generic_blob_decrypt_with`), or states the case at the closure instance
(`Globals.DevBySecLevelAndThenSpec`, `DatabaseKeystoreDb.WithTransactionContract`). -/

/-- The KeyMint device interface type, `dyn IKeyMintDevice`: the one type `T` of a `DevicesMap<T>`
in keystore2 (`KEY_MINT_DEVICES`, globals.rs:154). -/
abbrev KeyMintDevice : Type 1 := Dyn (fun (_dyn : Type) => IKeyMintDevice.IKeyMintDevice _dyn)

/-- The types of the values that keystore2 passes to an external function that can drop them
unused, and whose drop runs no code that can panic. In the translation a closure has the tuple of
its captures as its type, and a shared reference has the type of the value it points to. -/
inductive DropSafe : Type → Prop where
  /-- A closure that captures nothing: the translation gives it the type `Unit`, and dropping it
  runs no code. The closures of this kind that keystore2 passes are those of `OperationDb::get`
  (operation.rs:596), `get_atoms` (metrics_store.rs:169), `read_legacy_keystore_entry`
  (legacy_blob.rs:823), `get_credential_encrypted_key_by_user_id_internal` (super_key.rs:429),
  `is_asymmetric_key` (remote_provisioning.rs:76), the `with_context` closures of
  `new_from_sql` (database/utils.rs:188, which format string literals only), and the row readers
  that `query_row` takes in `get_key_km_uuid` (database.rs:2528), `load_key_descriptor`
  (database.rs:3040-3047) and `pragma` (database.rs:3128). -/
  | captureless : DropSafe Unit
  /-- `SystemTime`: the two closures of `DateTime::try_into` (database.rs:463, 469) capture `now`,
  a `SystemTime`, which is `Copy` and has no destructor. -/
  | systemTime : DropSafe std.time.SystemTime
  /-- The predicate of `AuthTokenEntry::satisfies` (database.rs:888-891): it captures `&self` and
  `&auth_type`, two shared references, which are `Copy`. -/
  | satisfiesClosure : DropSafe database.AuthTokenEntry.satisfies.closure
  /-- The predicate of `augment_legacy_characteristics_file_with_key_characteristics`
  (legacy_importer.rs:906): it captures `&legacy_kp`, a shared reference, which is `Copy`. The
  type is `KeyParameter` for every `T` and `I` (they do not occur in it); an owned
  `KeyParameter` has no `Drop` impl, and dropping it frees memory only. -/
  | augmentClosure (T I : Type) :
      DropSafe
        (legacy_importer.augment_legacy_characteristics_file_with_key_characteristics.closure T I)
  /-- `String`: the context messages of `context` (enforcements.rs:820-830; legacy_blob.rs:355,
  360, 363; id_rotation.rs:76, 83, 86; legacy_blob.rs:842, 995, 1021, 1027, 1172). Its destructor
  frees its buffer and runs no other code. -/
  | string : DropSafe String
  /-- `Vec<KeystoreAtom>`: the vector in the default `Ok(Vec::new())` of the `map_or` of
  `get_atoms` (metrics_store.rs:167-168). `KeystoreAtom` is an AIDL parcelable with no `Drop`
  impl; dropping the vector frees memory only. -/
  | keystoreAtoms :
      DropSafe
        (alloc.vec.Vec
          android_security_metrics.aidl.android.security.metrics.KeystoreAtom.KeystoreAtom)
  /-- `PathBuf`: the closures that `with_retry_interrupted` takes in `remove_legacy_keystore_entry`
  (legacy_blob.rs:839), `is_empty_user` (994), `list_user` (1015), `remove_user_dir_if_empty`
  (1233) and `remove_super_key` (1349, 1352) capture one `&PathBuf`, a shared reference, which is
  `Copy`. The translation gives them the type `PathBuf`; an owned `PathBuf` has no `Drop` impl of
  its own, and dropping it frees memory only. -/
  | pathBuf : DropSafe std.path.PathBuf
  /-- `(PathBuf, PathBuf)`: the closure of `move_keystore_file_if_exists` (legacy_blob.rs:1170)
  captures `&src_path` and `&dest_path`, two shared references. Dropping an owned pair of path
  buffers frees memory only. -/
  | pathBufPair : DropSafe (std.path.PathBuf × std.path.PathBuf)

/-- Assumption about an external function, over the function `and_then` and the closure instance
`inst`: on `None` the call returns `None` and drops the closure, which is stated only for a closure
type in `DropSafe`; on `Some x` it returns the result of calling the closure on `x`.
Source: `core/src/option.rs`, `Option::and_then`.
Domain: the `None` case at closure types in `DropSafe`; call sites: database.rs:463, 469;
globals.rs:111; legacy_blob.rs:823; operation.rs:596; super_key.rs:429. -/
def OptionAndThenAssumption {T U F : Type} (inst : core.ops.function.FnOnce F T (Option U))
    (and_then : Option T → F → Result (Option U)) : Prop :=
  (DropSafe F → ∀ f, and_then none f = ok none) ∧
    (∀ x f, and_then (some x) f = inst.call_once f x)

/-! ## The seed of the hash maps -/

/-- The thread's random seed for hash maps is available: `RandomState::default` returns. In Rust
the first `RandomState::new` of a thread asks the OS for random data and panics if it gets none
(`std/src/sys/random`, `hashmap_random_keys`); `HashMap::new` and `HashMap::default` call it. A
statement that makes an empty map takes this as a premise; it is not an idealisation of
allocation. -/
def HasherSeeded : Prop := ∃ s, std.hash.random.RandomState.Insts.CoreDefaultDefault.default = ok s

/-- The shape of an assumption about a call `mk` that makes an empty hash map or set, with the
property `empty` of the result that the statement observes (for example `fun m => ents m = []`):
if the hasher seed is available, the call never panics and returns a value with that property.
Idealisation: allocation never fails (an empty table does not allocate).
Domain: the empty-state predicate holds of the constructed empty map or set; call sites: those of
`HashMapNewSpec` and `HashMapDefaultSpec` (through them). -/
def EmptyCollectionAssumption {M : Type} (empty : M → Prop) (mk : Result M) : Prop :=
  HasherSeeded → ∃ m, mk = ok m ∧ empty m

/-- Assumption about an external function: `HashMap::new` (record
`ks2-ext-std-collections-hash-map-hashmapkvrandomstateglobal-new`) at the hasher `RandomState`,
for the key and value types `K` and `V`, with the property `empty` that says that a map has no
entry. It is `EmptyCollectionAssumption` at the extracted symbol. `K` and `V` are free: `new` runs
no code of the key or value type, only `RandomState::new`. Source:
`std/src/collections/hash/map.rs`, `HashMap::new` (`Default::default()`), and
`std/src/hash/random.rs`, `RandomState::new`.
Domain: RandomState maps with an inhabited empty-state predicate;
call sites: globals.rs:142, enforcements.rs:164. -/
def HashMapNewSpec (K V : Type)
    (empty : std.collections.hash.map.HashMap K V std.hash.random.RandomState alloc.alloc.Global →
      Prop) : Prop :=
  (∃ m, empty m) ∧
    EmptyCollectionAssumption empty (std.collections.hash.map.HashMapKVRandomStateGlobal.new K V)

/-- Assumption about an external function: `Default` of `HashMap` (record
`ks2-ext-std-collections-hash-map-hashmapkvsglobal-insts-coredefaultdefault-default`) at the hasher
`RandomState`, for the key and value types `K` and `V`, with the property `empty` that says that a
map has no entry. It is `EmptyCollectionAssumption` at the extracted symbol. `K` and `V` are free:
`default` runs no code of the key or value type, only `RandomState::default`. Source:
`std/src/collections/hash/map.rs`, `Default for HashMap`
(`HashMap::with_hasher(Default::default())`).
The derived `Default` of `KeyEntry` calls the derived `Default` of its `KeyMetaData` field.
Domain: each key and value type with an inhabited empty-state predicate at RandomState;
call sites: apc.rs:167, database.rs:141, 212, 708, entropy.rs:31, globals.rs:143,
super_key.rs:284. -/
def HashMapDefaultSpec (K V : Type)
    (empty : std.collections.hash.map.HashMap K V std.hash.random.RandomState alloc.alloc.Global →
      Prop) : Prop :=
  (∃ m, empty m) ∧ EmptyCollectionAssumption empty
    (std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default K V
      std.hash.random.RandomState.Insts.CoreDefaultDefault)

/-! ## Constructors of locks and shared pointers

The translation keeps `Mutex<T>`, `RwLock<T>` and `Arc<T>` opaque. A statement about the state that
a constructor builds observes the value inside through a parameter `inner`: `inner c` is the value
that `c` holds when it is built (for a lock, the value that the first lock of `c` gives; for an
`Arc`, the value that `deref` gives). Nothing is said about later changes through a guard. -/

/-- Assumption about an external function, over a constructor `new` of a container and the
observation `inner` of the value it holds: `new v` never panics and returns a container that holds
`v`. Idealisation: allocation never fails.
Domain: each input value lies in the image of the contained-value observer; call sites:
globals.rs:157, enforcements.rs:164 and the lock and Arc constructors below. -/
def ContainerNewAssumption {T C : Type} (inner : C → T) (new : T → Result C) : Prop :=
  ∀ v, ∃ c, new v = ok c ∧ inner c = v

/-- The shape of an assumption about the `Default` `mk` of a container, with the observation
`inner` of the value it holds and a property `P` of that value: the call never panics and the
container it returns holds a value with the property `P`. The `Default` of a container makes the
default of the value type inside the same call; the assumption states what can be observed of that
nested value (for example that a set is empty, or that an option is `None`), and does not relate it
to another call of the value type's `default`. Idealisation: allocation never fails.
Domain: the observed default inner value satisfies the property fixed by each closed instance;
call sites: those of `MutexDefaultSpec`, `RwLockDefaultSpec` and `ArcDefaultSpec` (through them). -/
def ContainerDefaultAssumption {T C : Type} (inner : C → T) (P : T → Prop) (mk : Result C) :
    Prop :=
  ∃ c, mk = ok c ∧ P (inner c)

/-- Assumption about an external function, over a constructor `new` of a lock container, the
observation `inner` of the value it holds, and a lock-acquisition operation `acquire`: `new v`
never panics and returns a lock that holds `v` and is not poisoned (`acquire c` returns
`ok (.Ok g)` for some guard `g`). Idealisation: allocation never fails.
Domain: each input value lies in the image of the contained-value observer; call sites:
enforcements.rs:71, 79-80, 164 and globals.rs:157 (through `MutexNewSpec`). -/
def LockNewAssumption {T C G E : Type} (inner : C → T)
    (acquire : C → Result (core.result.Result G E)) (new : T → Result C) : Prop :=
  ∀ v, ∃ c, new v = ok c ∧ inner c = v ∧ ∃ g, acquire c = ok (.Ok g)

/-- The shape of an assumption about the `Default` `mk` of a mutex, with the observation `inner`
of the value it holds, a property `P` of that value, and `lock`: the call never panics and returns
an unpoisoned mutex (`lock c = ok (.Ok g)`) holding a value with property `P`.
Idealisation: allocation never fails.
Domain: the observed default inner value satisfies the property fixed by each closed instance;
call sites: those of `MutexDefaultSpec` (through it).
It is `ContainerDefaultAssumption` with the unpoisoned `lock` clause added to the property. -/
def MutexDefaultAssumption {T C G E : Type} (inner : C → T) (P : T → Prop)
    (lock : C → Result (core.result.Result G E)) (mk : Result C) : Prop :=
  ContainerDefaultAssumption id (fun c => P (inner c) ∧ ∃ g, lock c = ok (.Ok g)) mk

/-- The shape of an assumption about the `Default` `mk` of an `RwLock`, with the observation
`inner` of the value it holds, a property `P` of that value, and `read`/`write`: the call never
panics and returns an unpoisoned lock (`read c = ok (.Ok rg)` and `write c = ok (.Ok wg)`)
holding a value with property `P`. Idealisation: allocation never fails.
Domain: the observed default inner value satisfies the property fixed by each closed instance;
call sites: those of `RwLockDefaultSpec` (through it).
It is `ContainerDefaultAssumption` with the unpoisoned `read` and `write` clauses added to the
property. -/
def RwLockDefaultAssumption {T C RG RE WG WE : Type} (inner : C → T) (P : T → Prop)
    (read : C → Result (core.result.Result RG RE))
    (write : C → Result (core.result.Result WG WE)) (mk : Result C) : Prop :=
  ContainerDefaultAssumption id
    (fun c => P (inner c) ∧ (∃ g, read c = ok (.Ok g)) ∧ (∃ g, write c = ok (.Ok g))) mk

/-- The shape of an assumption about the `Default` `mk` of an `Arc<Mutex<T>>`, with observations
`target` of the mutex behind the `Arc` and `slot` of the value inside the mutex, a property `P` of
that value, and `lock`: the call never panics and returns an `Arc` whose inner mutex holds a value
with property `P` and is unpoisoned (`lock (target a) = ok (.Ok g)`).
Idealisation: allocation never fails.
Domain: the observed default inner value satisfies the property fixed by `ArcDefaultSpec`;
call sites: enforcements.rs:368 (through `ArcDefaultSpec`).
It is `MutexDefaultAssumption` applied to the composed observations. -/
def ArcMutexDefaultAssumption {T M A G E : Type} (target : A → M) (slot : M → T) (P : T → Prop)
    (lock : M → Result (core.result.Result G E)) (mk : Result A) : Prop :=
  MutexDefaultAssumption (fun a => slot (target a)) P (fun a => lock (target a)) mk

/-- Assumption about an external function: `Mutex::new` (record
`ks2-ext-std-sync-poison-mutex-mutex-new`), with the observation `inner` of the value in the
mutex. It is `LockNewAssumption` at the extracted `Mutex::new` and `Mutex::lock` symbols. Source:
`std/src/sync/poison/mutex.rs`, `Mutex::new` (a new unlocked, unpoisoned mutex that holds `t`).
Domain: every input value lies in the image of the fresh-mutex observer; call sites:
enforcements.rs:71, 79-80, 164 and globals.rs:157 (the initializer of `TIME_STAMP_DEVICE`). -/
def MutexNewSpec (T : Type) (inner : std.sync.poison.mutex.Mutex T → T) : Prop :=
  Function.Surjective inner ∧
    LockNewAssumption inner (std.sync.poison.mutex.Mutex.lock (T := T))
      (std.sync.poison.mutex.Mutex.new (T := T))

/-- The set of unlocked users of `Enforcements` (`HashSet<AndroidUserId>`). -/
abbrev UserIdSet : Type :=
  std.collections.hash.set.HashSet utils.AndroidUserId std.hash.random.RandomState
    alloc.alloc.Global

/-- The inner map of `MetricsStore`: atom payloads with their counts. -/
abbrev AtomCountMap : Type :=
  std.collections.hash.map.HashMap
    android_security_metrics.aidl.android.security.metrics.KeystoreAtomPayload.KeystoreAtomPayload
    Std.I32 std.hash.random.RandomState alloc.alloc.Global

/-- The map of `MetricsStore`: atom ids with their inner maps. -/
abbrev AtomStoreMap : Type :=
  std.collections.hash.map.HashMap
    android_security_metrics.aidl.android.security.metrics.AtomID.AtomID
    AtomCountMap std.hash.random.RandomState alloc.alloc.Global

/-- The set of auth tokens of `PerbootDB` (`HashSet<AuthTokenEntryWrap>`). -/
abbrev AuthTokenSet : Type :=
  std.collections.hash.set.HashSet database.perboot.AuthTokenEntryWrap std.hash.random.RandomState
    alloc.alloc.Global

/-- The receiving end of the channel of confirmation tokens (`Receiver<Vec<u8>>`). -/
abbrev TokenBytesReceiver : Type := std.sync.mpsc.Receiver (alloc.vec.Vec Std.U8)

/-- Assumption about an external function: `Default` of `Mutex` (record
`ks2-ext-std-sync-poison-mutex-mutex-insts-coredefaultdefault-default`) at the two value types that
keystore2 builds this way, with the observations `users` and `store` of the value in the mutex and
`userElems` and `storeEnts` of the elements of that value. Each conjunct is
`MutexDefaultAssumption` at the extracted symbol and the `Default` instance of the value type:
* `Mutex<HashSet<AndroidUserId>>`: if the hasher seed is available, the mutex is unpoisoned and
  holds an empty set;
* `Mutex<HashMap<AtomID, HashMap<KeystoreAtomPayload, i32>>>`: if the hasher seed is available,
  the mutex is unpoisoned and holds an empty map.
Source: `std/src/sync/poison/mutex.rs`, `Default for Mutex` (`Mutex::new(Default::default())`),
and `Default for HashSet` and `Default for HashMap` (an empty table with `RandomState::default()`).
The calls are the field `device_unlocked_set` of the derived `Default` of `Enforcements`
(enforcements.rs:368) and the derived `Default` of `MetricsStore` (metrics_store.rs:94).
Domain: those two value types; call sites: all translated uses (not restricted). -/
def MutexDefaultSpec (users : std.sync.poison.mutex.Mutex UserIdSet → UserIdSet)
    (userElems : UserIdSet → List utils.AndroidUserId)
    (store : std.sync.poison.mutex.Mutex AtomStoreMap → AtomStoreMap)
    (storeEnts : AtomStoreMap →
      List (android_security_metrics.aidl.android.security.metrics.AtomID.AtomID × AtomCountMap)) :
    Prop :=
  (HasherSeeded → MutexDefaultAssumption users (fun s => userElems s = [])
      (std.sync.poison.mutex.Mutex.lock (T := UserIdSet))
      (std.sync.poison.mutex.Mutex.Insts.CoreDefaultDefault.default
        (std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault utils.AndroidUserId
          std.hash.random.RandomState.Insts.CoreDefaultDefault))) ∧
    (HasherSeeded → MutexDefaultAssumption store (fun m => storeEnts m = [])
      (std.sync.poison.mutex.Mutex.lock (T := AtomStoreMap))
      (std.sync.poison.mutex.Mutex.Insts.CoreDefaultDefault.default
        (std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault
          android_security_metrics.aidl.android.security.metrics.AtomID.AtomID AtomCountMap
          std.hash.random.RandomState.Insts.CoreDefaultDefault)))

/-- Assumption about an external function: `Default` of `RwLock` (record
`ks2-ext-std-sync-poison-rwlock-rwlock-insts-coredefaultdefault-default`) at the two value types
that keystore2 builds this way, with the observations `task` and `tokens` of the value in the lock
and `tokenElems` of the elements of a token set. Each conjunct is `RwLockDefaultAssumption` at
the extracted symbol and the `Default` instance of the value type:
* `RwLock<Option<Arc<AsyncTask>>>`: the lock is unpoisoned (both `read` and `write` succeed with
  `Ok`) and holds `None`;
* `RwLock<HashSet<AuthTokenEntryWrap>>`: if the hasher seed is available, the lock is unpoisoned
  (both `read` and `write` succeed with `Ok`) and holds an empty set.
Source: `std/src/sync/poison/rwlock.rs`, `Default for RwLock` (`RwLock::new(Default::default())`),
`core/src/option.rs`, `Default for Option` (`None`), and `Default for HashSet`.
The calls are the field `lock_state_task` of the derived `Default` of `Enforcements`
(enforcements.rs:368) and the derived `Default` of `PerbootDB` (database/perboot.rs:66).
Domain: those two value types; call sites: all translated uses (not restricted). -/
def RwLockDefaultSpec
    (task : std.sync.poison.rwlock.RwLock (Option (alloc.sync.Arc async_task.AsyncTask)) →
      Option (alloc.sync.Arc async_task.AsyncTask))
    (tokens : std.sync.poison.rwlock.RwLock AuthTokenSet → AuthTokenSet)
    (tokenElems : AuthTokenSet → List database.perboot.AuthTokenEntryWrap) : Prop :=
  RwLockDefaultAssumption task (fun o => o = none)
      (std.sync.poison.rwlock.RwLock.read (T := Option (alloc.sync.Arc async_task.AsyncTask)))
      (std.sync.poison.rwlock.RwLock.write (T := Option (alloc.sync.Arc async_task.AsyncTask)))
      (std.sync.poison.rwlock.RwLock.Insts.CoreDefaultDefault.default
        (core.option.Option.Insts.CoreDefaultDefault (alloc.sync.Arc async_task.AsyncTask))) ∧
    (HasherSeeded → RwLockDefaultAssumption tokens (fun s => tokenElems s = [])
      (std.sync.poison.rwlock.RwLock.read (T := AuthTokenSet))
      (std.sync.poison.rwlock.RwLock.write (T := AuthTokenSet))
      (std.sync.poison.rwlock.RwLock.Insts.CoreDefaultDefault.default
        (std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault
          database.perboot.AuthTokenEntryWrap
          std.hash.random.RandomState.Insts.CoreDefaultDefault)))

/-- Assumption about an external function: `Arc::new` (record `ks2-ext-alloc-sync-arc-new`), with
the observation `inner` of the value behind the pointer. It is `ContainerNewAssumption` at the
extracted symbol. Source: `alloc/src/sync.rs`, `Arc::new`. Idealisation: allocation never fails.
Domain: each input lies in the image of the fresh-Arc observer;
call sites: enforcements.rs:71, 78. -/
def ArcNewSpec (T : Type) (inner : alloc.sync.Arc T → T) : Prop :=
  Function.Surjective inner ∧ ContainerNewAssumption inner (alloc.sync.Arc.new (T := T))

/-- Assumption about an external function: `Default` of `Arc` (record
`ks2-ext-alloc-sync-arc-insts-coredefaultdefault-default`) at the one value type that keystore2
builds this way, `Mutex<Option<Receiver<Vec<u8>>>>`, with the observations `target` of the mutex
behind the `Arc` and `slot` of the value in the mutex: the call never panics and the mutex behind
the `Arc` holds `None` and is unpoisoned (`Mutex::lock` succeeds with `Ok`). It is
`ArcMutexDefaultAssumption` at the extracted symbol. Source: `alloc/src/sync.rs`,
`Default for Arc` (`Arc::new(Default::default())`), with `Default for Mutex` and `Default for
Option` inside. Idealisation: allocation never fails.
The call is the field `confirmation_token_receiver` of the derived `Default` of `Enforcements`
(enforcements.rs:368).
Domain: that value type; call sites: all translated uses (not restricted). -/
def ArcDefaultSpec
    (target : alloc.sync.Arc (std.sync.poison.mutex.Mutex (Option TokenBytesReceiver)) →
      std.sync.poison.mutex.Mutex (Option TokenBytesReceiver))
    (slot : std.sync.poison.mutex.Mutex (Option TokenBytesReceiver) → Option TokenBytesReceiver) :
    Prop :=
  ArcMutexDefaultAssumption target slot (fun o => o = none)
    (std.sync.poison.mutex.Mutex.lock (T := Option TokenBytesReceiver))
    (alloc.sync.Arc.Insts.CoreDefaultDefault.default
      (std.sync.poison.mutex.Mutex.Insts.CoreDefaultDefault
        (core.option.Option.Insts.CoreDefaultDefault TokenBytesReceiver)))

/-! ## A finer view of the root cause of an error

`ErrRoot` (in `Externals.lean`, fixed) puts every error type other than the three it names in
`other`. The callers and tests of keystore2 also look at the root cause as an
`authorization::Error`, a `legacy_blob::Error`, a `FromUtf8Error` or the error type of the legacy
keystore service. A statement that needs one of these takes an observation
`detail : anyhow.Error → ErrDetail` beside `root`. -/

/-- The root cause of an error, for the four error types that `ErrRoot` puts in `other` and that
keystore2 code or its tests downcast to. -/
inductive ErrDetail where
  /-- `keystore2::authorization::Error` -/
  | authz (e : authorization.Error)
  /-- `keystore2::legacy_blob::Error` -/
  | legacy (e : legacy_blob.Error)
  /-- `std::string::FromUtf8Error` -/
  | utf8 (e : alloc.string.FromUtf8Error)
  /-- `legacykeystore::Error`, the error type of the legacy keystore service
  (legacykeystore/lib.rs:182-198), which its `into_logged_binder` downcasts the root cause to
  (legacykeystore/lib.rs:220-227): `some c` for `Error::Error(c)`, `none` for `Error::Binder(..)`.
  The crate is not translated, so the type has no Lean counterpart. -/
  | legacyKeystore (code : Option Std.I32)
  /-- any other error type -/
  | unknown

/-- Assumption about an external function, over a `context` call on a `Result` and an observation
`obs` of the root cause of the new error (`obsE` for the error of the input): an `Ok v` stays
`Ok v`, and an `Err x` becomes an `Err e` whose root cause, seen through `obs`, is `obsE x`. The
call never panics. This is `ResultContextAssumption` with another observation than `ErrRoot`. The
`Ok` case drops the context, so it is stated only for a context type in `DropSafe`.
Idealisation: allocation never fails.
Domain: every input error and observation, the `Ok` case at context types in `DropSafe`;
call sites: enforcements.rs:821-822, 825-830; legacy_blob.rs:355, 360, 363 (all with a `String`
context). -/
def ResultContextObsAssumption {T E Err C O : Type} (obsE : E → O) (obs : Err → O)
    (context : core.result.Result T E → C → Result (core.result.Result T Err)) : Prop :=
  (DropSafe C → ∀ v c, context (.Ok v) c = ok (.Ok v)) ∧
  (∀ x c, ∃ e, context (.Err x) c = ok (.Err e) ∧ obs e = obsE x)

/-- The shape of an assumption about a `context` call on a `Result` that holds an error, over the
observation `walksE`, the observation `rootE` of the root cause of that error and `root` of the new
error (the class `ErrRoot`, the finer `ErrDetail`, or the class paired with the first rusqlite error
in the chain): for a `String` or borrowed `str` message, an `Ok v` stays `Ok v`. An `Err x` whose
cause chain can be walked (`walksE x`) becomes an `Err e` whose root cause is observed as
`rootE x`.
`walksE x` says that walking the cause chain of `x` with `source`, from `x` to its last cause,
returns normally in finitely many steps and gives the same causes on every walk. A `source` can
return its own error (the walk never ends) or answer differently from one call to the next (a boxed
cause inside a `rusqlite::Error` can do both); such an error has no root cause that one value
names, and it is outside the domain. In the model an external call is a function of its arguments
(idealisation I3), so a `source` that answers differently for the same error is not represented.
The `Ok` case drops the context: the closed instances fix the context type to `&str` (`Str`, a
borrowed string) or `String`, whose drop runs no code that can panic.
A call that blocks forever (the capture of a backtrace for the new error, waiting on a lock that
another thread never releases) does not return: nothing is stated about it (idealisation I7).
Idealisation: allocation never fails.
Domain: the success clause at String and borrowed str, the error clause for stable returning cause
chains; call sites:
database.rs:2491, 2530, 3050, 3129; database/versioning.rs:68 (through
`DatabaseKeystoreDb.RusqliteStrCtxSpec`, `DatabaseKeystoreDb.RusqliteCtxSpec` and
`DatabaseVersioning.RusqliteCtxSpec`); database.rs:2779 (through
`DatabaseKeystoreDb.BlobErrorContextSpec`); legacy_blob.rs:707, 821 (through
`LegacyBlob.AnyDetailCtxSpec`). See also the sites under `AnyWalkedCtxSpec` and
`AnyWalkedStrCtxSpec`. -/
def WalkedContextAssumption {T E Err C O : Type} (walksE : E → Prop) (rootE : E → O)
    (root : Err → O)
    (context : core.result.Result T E → C → Result (core.result.Result T Err)) : Prop :=
  (C = String ∨ C = Str → ∀ v c, context (.Ok v) c = ok (.Ok v)) ∧
  (∀ x c, walksE x → ∃ e, context (.Err x) c = ok (.Err e) ∧ root e = rootE x)

/-! ## Constants of the AIDL stand-ins

The translation declares the constants of the AIDL enums as `Result` values. The generated Rust
code defines each one as a fixed number; the assumption below gives that number. -/

/-- Assumption about an external constant `c`: it is defined, and its value is `v`.
Domain: the constants of its closed instances; call sites: all translated uses (not restricted). -/
def AidlConstAssumption {α : Type} (c : Result α) (v : α) : Prop := c = ok v

/-- Assumption about an external constant: `rustutils::android::users::AID_USER_OFFSET` (record
`ks2-ext-rustutils-android-users-aid-user-offset`) is 100000, the number of uids of one Android
user. It is `AidlConstAssumption` at the extracted symbol. Source: the stand-in
fvs-harness/util/rustutils/src/lib.rs:85 (`pub const AID_USER_OFFSET: u32 = 100000`), the value of
`AID_USER_OFFSET` in Android's `cutils/multiuser.h`.
keystore2 reads it through `utils::AID_USER_OFFSET` (utils.rs:549), for example at
database.rs:2488.
Domain: the one constant; call sites: all translated uses (not restricted). -/
def AidUserOffsetSpec : Prop :=
  AidlConstAssumption rustutils.android.users.AID_USER_OFFSET 100000#u32

open android_security_apc.aidl.android.security.apc.ResponseCode.ResponseCode in
/-- Assumption about four external constants of the APC AIDL enum `ResponseCode`:
`OPERATION_PENDING` is 3, `IGNORED` is 4, `SYSTEM_ERROR` is 5 and `UNIMPLEMENTED` is 6.
Source: keystore2/aidl/android/security/apc/ResponseCode.aidl:43-55.
keystore2 reads them in the shorthands of `apc::Error` (apc.rs:57, 62, 67, 72) and in
`compat_2_response_code` (utils.rs:531-534).
Domain: the four constants; call sites: all translated uses (not restricted). -/
def ApcResponseCodesSpec : Prop :=
  AidlConstAssumption OPERATION_PENDING 3#i32 ∧ AidlConstAssumption IGNORED 4#i32 ∧
  AidlConstAssumption SYSTEM_ERROR 5#i32 ∧ AidlConstAssumption UNIMPLEMENTED 6#i32

open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode in
/-- Assumption about seven external constants of the keystore2 AIDL enum `ResponseCode`:
`PERMISSION_DENIED` is 6, `BACKEND_BUSY` 18, `TOO_MUCH_DATA` 21,
`OUT_OF_KEYS_REQUIRES_SYSTEM_UPGRADE` 23, `OUT_OF_KEYS_PENDING_INTERNET_CONNECTIVITY` 24,
`OUT_OF_KEYS_TRANSIENT_ERROR` 25 and `OUT_OF_KEYS_PERMANENT_ERROR` 26. (`SYSTEM_ERROR`, 4, is a
definition of the translation and needs no assumption.)
Source:
fvs-harness/aidl-src/android.system.keystore2-V6/android/system/keystore2/ResponseCode.aidl:41, 45,
48, 53-56, the AIDL stand-in generated from it
(fvs-harness/aidl/android_system_keystore2/src/lib.rs:300-323).
Domain: the seven constants; call sites: all translated uses (not restricted). -/
def KsResponseCodesSpec : Prop :=
  AidlConstAssumption PERMISSION_DENIED 6#i32 ∧ AidlConstAssumption BACKEND_BUSY 18#i32 ∧
  AidlConstAssumption TOO_MUCH_DATA 21#i32 ∧
  AidlConstAssumption OUT_OF_KEYS_REQUIRES_SYSTEM_UPGRADE 23#i32 ∧
  AidlConstAssumption OUT_OF_KEYS_PENDING_INTERNET_CONNECTIVITY 24#i32 ∧
  AidlConstAssumption OUT_OF_KEYS_TRANSIENT_ERROR 25#i32 ∧
  AidlConstAssumption OUT_OF_KEYS_PERMANENT_ERROR 26#i32

open android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode in
/-- Assumption about two external constants of the KeyMint AIDL enum `ErrorCode`:
`INVALID_ARGUMENT` is -38 and `UNSUPPORTED_KEY_FORMAT` is -17. Source: the AIDL stand-in
fvs-harness/aidl/android_hardware_security_keymint/src/lib.rs:131, 152 (KeyMint `ErrorCode.aidl`).
Domain: the two constants; call sites: all translated uses (not restricted). -/
def KmErrorCodesSpec : Prop :=
  AidlConstAssumption INVALID_ARGUMENT (-38)#i32 ∧
    AidlConstAssumption UNSUPPORTED_KEY_FORMAT (-17)#i32

/-- Assumption about two external constants (records
`ks2-ext-android-system-keystore2-aidl-android-system-keystore2-domain-domain-app`,
`ks2-ext-rustutils-android-users-aid-keystore`): `Domain::APP` is 0 and
`rustutils::android::users::AID_KEYSTORE` is 1017, the uid of keystore. Source: the AIDL stand-in
fvs-harness/aidl/android_system_keystore2/src/lib.rs:66 and the stand-in
fvs-harness/util/rustutils/src/lib.rs:87 (`AID_KEYSTORE` of Android's
`cutils/android_filesystem_config.h`).
Domain: the two constants; call sites: all translated uses (not restricted). -/
def DomainAppAidKeystoreSpec : Prop :=
  AidlConstAssumption
      android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.APP 0#i32 ∧
    AidlConstAssumption rustutils.android.users.AID_KEYSTORE 1017#u32

/-! ## The Binder status of a service-specific error

`binder::Status` is opaque in the translation. The observation `code` of a status is the number that
a reader of the status gets from `Status::service_specific_error()`, the wire code that the client
of a keystore2 service sees. -/

/-- Assumption about an external function, over the function `new` and the observation `code`: for
every code `c` (including `0`) and every optional message, `new c m` returns a status whose
service-specific code is `c`. Note that `code s = 0` alone does not distinguish a success status
from `EX_SERVICE_SPECIFIC(0)`.
The message of the status is not stated (idealisation I6). Idealisation: allocation never fails.
Domain: every `i32` code and every message; call sites: error.rs:247; km_compat.rs:60 (through
`StatusServiceSpecificSpec`). -/
def StatusServiceSpecificAssumption {S M : Type} (code : S → Std.I32)
    (new : Std.I32 → Option M → Result S) : Prop :=
  ∀ c m, ∃ s, new c m = ok s ∧ code s = c

/-- Assumption about an external function: `binder::Status::new_service_specific_error` (record
`ks2-ext-binder-status-new-service-specific-error`). It is `StatusServiceSpecificAssumption` at the
extracted symbol. Source: the Binder stand-in fvs-harness/binder/src/lib.rs:91-98 and Android's
`binder` crate (`Status::fromServiceSpecificError` in `Status.cpp:51` and `ndk/status.cpp:42`:
`AStatus_fromServiceSpecificError(WithMessage)` produces `EX_SERVICE_SPECIFIC(c)` for every `c`,
including `0`, and `service_specific_error()` returns `c`; it panics only when the status cannot
be allocated). Note that `code s = 0` alone does not distinguish success from
`EX_SERVICE_SPECIFIC(0)`.
Domain: every `i32` code and every message; call sites: error.rs:247; km_compat.rs:60. -/
def StatusServiceSpecificSpec (code : binder.Status → Std.I32) : Prop :=
  StatusServiceSpecificAssumption code binder.Status.new_service_specific_error

/-! ## Durations

As in `Database.lean`, a `Duration` is observed by its number of nanoseconds `dnanos`. A Rust
`Duration` holds a `u64` number of seconds and fewer than 10^9 nanoseconds, so at most
`durationNanosMax` nanoseconds. The shapes below take the type of durations as a parameter `Du`,
because `core.time.Duration` is opaque. -/

/-- The longest `Duration`: `u64::MAX` seconds and 999,999,999 nanoseconds, in nanoseconds. -/
def durationNanosMax : Nat := (2 ^ 64 - 1) * 1000000000 + 999999999

/-- The shape of an assumption about `Duration::from_secs`: the call never panics and returns the
duration of `s` seconds.
Domain: every `u64`; call sites: all translated uses (not restricted). -/
def DurationFromSecsAssumption {Du : Type} (dnanos : Du → Nat)
    (from_secs : Std.U64 → Result Du) : Prop :=
  ∀ s, ∃ d, from_secs s = ok d ∧ dnanos d = s.val * 1000000000

/-- Assumption about an external function: `Duration::from_secs` (record
`ks2-ext-core-time-duration-from-secs`). It is `DurationFromSecsAssumption` at the extracted
symbol. Source: `core/src/time.rs`, `Duration::from_secs` (`Duration { secs, nanos: 0 }`).
Domain: every `u64`; call sites: all translated uses (not restricted). -/
def DurationFromSecsSpec (dnanos : core.time.Duration → Nat) : Prop :=
  DurationFromSecsAssumption dnanos core.time.Duration.from_secs

/-- The shape of an assumption about `Duration::checked_mul` by a `u32`: the call never panics; it
returns `Some` of the product when the product is at most `durationNanosMax` nanoseconds, and
`None` otherwise.
Domain: every duration and `u32`; call sites: apc.rs:123 (through `DurationCheckedMulSpec`). -/
def DurationCheckedMulAssumption {Du : Type} (dnanos : Du → Nat)
    (checked_mul : Du → Std.U32 → Result (Option Du)) : Prop :=
  ∀ d m,
    (dnanos d * m.val ≤ durationNanosMax →
      ∃ d', checked_mul d m = ok (some d') ∧ dnanos d' = dnanos d * m.val) ∧
    (durationNanosMax < dnanos d * m.val → checked_mul d m = ok none)

/-- Assumption about an external function: `Duration::checked_mul` (record
`ks2-ext-core-time-duration-checked-mul`). It is `DurationCheckedMulAssumption` at the extracted
symbol. Source: `core/src/time.rs`, `Duration::checked_mul` (the nanoseconds multiplied as a
`u64`, the seconds by `checked_mul` and `checked_add`; `None` when the seconds overflow).
Domain: every duration and `u32`; call sites: apc.rs:123. -/
def DurationCheckedMulSpec (dnanos : core.time.Duration → Nat) : Prop :=
  DurationCheckedMulAssumption dnanos core.time.Duration.checked_mul

/-- The shape of an assumption about `Duration * u32`: when the product is at most
`durationNanosMax` nanoseconds, the call returns it; otherwise it panics.
Domain: every duration and `u32`; call sites: all translated uses (not restricted). -/
def DurationMulU32Assumption {Du : Type} (dnanos : Du → Nat) (mul : Du → Std.U32 → Result Du) :
    Prop :=
  ∀ d m,
    (dnanos d * m.val ≤ durationNanosMax → ∃ d', mul d m = ok d' ∧ dnanos d' = dnanos d * m.val) ∧
    (durationNanosMax < dnanos d * m.val → mul d m = fail .panic)

/-- Assumption about an external function: `Mul<u32> for Duration` (record
`ks2-ext-core-time-duration-insts-coreopsarithmulu32duration-mul`). It is
`DurationMulU32Assumption` at the extracted symbol. Source: `core/src/time.rs`, `impl Mul<u32> for
Duration` (`self.checked_mul(rhs).expect("overflow when multiplying duration by scalar")`).
Domain: every duration and `u32`; call sites: all translated uses (not restricted). -/
def DurationMulU32Spec (dnanos : core.time.Duration → Nat) : Prop :=
  DurationMulU32Assumption dnanos core.time.Duration.Insts.CoreOpsArithMulU32Duration.mul

/-! ## The traits of the AIDL enums

The generated code declares each AIDL enum as a newtype over `i32` with derived `PartialEq`,
`Clone` and `Ord` (`declare_binder_enum!`, fvs-harness/binder/src/lib.rs:471, as in the real
`binder` crate). The translation makes each enum type `Std.I32` and keeps the three trait functions
opaque. The assumptions below say that they are the traits of the backing `i32`. -/

/-- Assumption about an external function, over the `eq` of an AIDL enum: it never panics and
returns `true` exactly when the two backing values are equal.
Domain: every AIDL enum; call sites: key_parameter.rs:825, 1059; database/perboot.rs:28 (through
the `TraitsSpec` assumptions). -/
def AidlEqAssumption (eq : Std.I32 → Std.I32 → Result Bool) : Prop :=
  ∀ a b, ∃ r, eq a b = ok r ∧ (r = true ↔ a = b)

/-- Assumption about an external function, over the `clone` of an AIDL enum: it never panics and
returns its argument.
Domain: every AIDL enum; call sites: key_parameter.rs:825, 1059 (through the `TraitsSpec`
assumptions). -/
def AidlCloneAssumption (clone : Std.I32 → Result Std.I32) : Prop :=
  ∀ a, clone a = ok a

/-- Assumption about an external function, over the `cmp` of an AIDL enum: it never panics and
returns the signed order of the two backing values.
Domain: every AIDL enum; call sites: key_parameter.rs:825, 1059; database/perboot.rs:28 (through
the `TraitsSpec` assumptions). -/
def AidlCmpAssumption (cmp : Std.I32 → Std.I32 → Result Ordering) : Prop :=
  ∀ a b, cmp a b = ok (compare a.val b.val)

/-- Assumption about external functions: the derived `Clone` and `Ord` of the KeyMint AIDL enum
`HardwareAuthenticatorType`.
It is `AidlCloneAssumption` and `AidlCmpAssumption` at the extracted symbols; its equality is
`DatabasePerboot.HardwareAuthenticatorTypeEqSpec`. Source: `declare_binder_enum!`
(fvs-harness/binder/src/lib.rs:471), the traits of the backing `i32`.
The calls are the derived traits of `KeyParameterValue` (key_parameter.rs:825) and the derived
`Ord` of `AuthTokenId` (database/perboot.rs:28).
Domain: every `HardwareAuthenticatorType`; call sites: all translated uses (not restricted). -/
def HardwareAuthenticatorTypeTraitsSpec : Prop :=
  AidlCloneAssumption
      HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCloneClone.clone ∧
    AidlCmpAssumption HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpOrd.cmp

/-! ## Strings

In the translation a Rust `String` is a Lean `String`, and a `&str` is a `Str`: a slice of bytes.
`utf8Bytes s` is the UTF-8 encoding of `s`, so a `Str` holds the text `s` when its bytes are
`utf8Bytes s`. A Rust `&str` is always valid UTF-8; the assumptions below say nothing about a
`Str` whose bytes are not the encoding of a string. Idealisation: allocation never fails. -/

/-- The bytes of the UTF-8 encoding of a string. -/
def utf8Bytes (s : String) : List Std.U8 :=
  List.map (fun b => ⟨b.toBitVec⟩) s.toByteArray.data.toList

/-- The decimal text of an integer, as Rust's `Display` for integers writes it: the digits without
leading zeros (`0` for zero), after a `-` for a negative number. -/
def decimal (n : Int) : String := toString n

/-- Assumption about an external function, over the function `to_owned` of `&str`: for a `Str`
that holds the text `s`, the call never panics and returns `s`.
Domain: every `&str`; call sites: database.rs:1177, 2488, 3128; globals.rs:433, 441;
legacy_blob.rs:933, 942, 952, 954, 966, 990 (through `StrToOwnedSpec`). -/
def StrToOwnedAssumption (to_owned : Str → Result String) : Prop :=
  ∀ (t : Str) (s : String), utf8Bytes s = t.val → to_owned t = ok s

/-- Assumption about an external function: `str::to_owned` (record
`ks2-ext-str-insts-allocborrowtoownedstring-to-owned`). It is `StrToOwnedAssumption` at the
extracted symbol. Source: `alloc/src/str.rs`, `ToOwned for str`, which copies the bytes into a new
`String`. Idealisation: allocation never fails.
Domain: every `&str`; call sites: database.rs:1177, 2488, 3128; globals.rs:433, 441;
legacy_blob.rs:933, 942, 952, 954, 966, 990. -/
def StrToOwnedSpec : Prop := StrToOwnedAssumption Str.Insts.AllocBorrowToOwnedString.to_owned

/-- Assumption about an external function, over the function `push_str`: for a `Str` that holds
the text `s`, `push_str a t` never panics and returns `a ++ s`.
Domain: every `String` and `&str`; call sites: database.rs:1178, 2488, 3128; globals.rs:433, 441;
legacy_blob.rs:933, 934, 942, 944, 952, 954, 966, 990 (through `StringPushStrSpec`). -/
def StringPushStrAssumption (push_str : String → Str → Result String) : Prop :=
  ∀ (a s : String) (t : Str), utf8Bytes s = t.val → push_str a t = ok (a ++ s)

/-- Assumption about an external function: `String::push_str` (record
`ks2-ext-alloc-string-string-push-str`). It is `StringPushStrAssumption` at the extracted symbol.
Source: `alloc/src/string.rs`, `String::push_str`, which appends the bytes of the `&str`.
Idealisation: allocation never fails.
Domain: every `String` and `&str`; call sites: database.rs:1178, 2488, 3128; globals.rs:433, 441;
legacy_blob.rs:933, 934, 942, 944, 952, 954, 966, 990. -/
def StringPushStrSpec : Prop := StringPushStrAssumption alloc.string.String.push_str

/-- Assumption about an external function, over the function `deref` of `String`: for a string
whose encoding fits in a slice, the call never panics and returns the `Str` of its bytes.
Domain: strings of at most `usize::MAX` bytes; call sites: database.rs:2001, 2051, 2488, 3128;
globals.rs:434, 442; legacy_blob.rs:933, 934, 942, 944, 952, 954, 966, 990; metrics_store.rs:837;
remote_provisioning.rs:158 (through `StringDerefSpec`). -/
def StringDerefAssumption (deref : String → Result Str) : Prop :=
  ∀ s : String, (utf8Bytes s).length ≤ Std.Usize.max → ∃ t, deref s = ok t ∧ t.val = utf8Bytes s

/-- Assumption about an external function: `Deref<Target = str>` of `String` (record
`ks2-ext-alloc-string-string-insts-coreopsderefderefstr-deref`). It is `StringDerefAssumption` at
the extracted symbol. Source: `alloc/src/string.rs`, `Deref for String`, which views the bytes of
the string as a `&str` without copying.
The calls are the coercions of a `String` to `&str` in the translated code: an alias passed to
`rebind_alias`, the SQL text and its numbers, a service instance name, a file name part and a
property value.
Domain: strings of at most `usize::MAX` bytes (every Rust `String`); call sites: database.rs:2001,
2051, 2488, 3128; globals.rs:434, 442; legacy_blob.rs:933, 934, 942, 944, 952, 954, 966, 990;
metrics_store.rs:837; remote_provisioning.rs:158. -/
def StringDerefSpec : Prop :=
  StringDerefAssumption alloc.string.String.Insts.CoreOpsDerefDerefStr.deref

/-- Assumption about an external function, over `to_string` at the four `Display` instances that
the translation uses: for a `Str` that holds the text `s` it returns `s`, and for an `i32`, `i64`
or `u32` it returns the decimal text of the number. None of the calls panics.
Domain: the four `Display` instances; call sites: database.rs:2488; legacy_blob.rs:933, 934, 944,
954, 966, 990, 1029; metrics_store.rs:837, 1103 (through `ToStringSpec`). -/
def ToStringAssumption (ofStr : Str → Result String) (ofI32 : Std.I32 → Result String)
    (ofI64 : Std.I64 → Result String) (ofU32 : Std.U32 → Result String) : Prop :=
  (∀ (t : Str) (s : String), utf8Bytes s = t.val → ofStr t = ok s) ∧
  (∀ x, ofI32 x = ok (decimal x.val)) ∧ (∀ x, ofI64 x = ok (decimal x.val)) ∧
  (∀ x, ofU32 x = ok (decimal x.val))

/-- Assumption about an external function: `ToString::to_string` (record
`ks2-ext-alloc-string-tostring-blanket-to-string`) at the `Display` of `&str`, `i32`, `i64` and
`u32`. It is `ToStringAssumption` at the extracted symbol. Source: `alloc/src/string.rs`, the
blanket `ToString` and its specialisations for `str` and the integers, and `core/src/fmt/num.rs`,
the decimal `Display` of the integers. Idealisation: allocation never fails.
The calls at `&str` are legacy_blob.rs:1029 and metrics_store.rs:1103 (the body of the macro
`show_enum_bitmask!`, expanded in `show_purpose`, `show_padding`, `show_digest` and
`show_blockmode`); at `i32` legacy_blob.rs:933, 966, 990 and metrics_store.rs:837; at `i64`
legacy_blob.rs:934, 944, 954; at `u32` database.rs:2488.
Domain: the four `Display` instances above; call sites: database.rs:2488; legacy_blob.rs:933, 934,
944, 954, 966, 990, 1029; metrics_store.rs:837, 1103. -/
def ToStringSpec : Prop :=
  ToStringAssumption (alloc.string.ToString.Blanket.to_string Str.Insts.CoreFmtDisplay)
    (alloc.string.ToString.Blanket.to_string I32.Insts.CoreFmtDisplay)
    (alloc.string.ToString.Blanket.to_string I64.Insts.CoreFmtDisplay)
    (alloc.string.ToString.Blanket.to_string U32.Insts.CoreFmtDisplay)

/-! ## The root cause of an `io::Error`

`anyhow` finds the root cause of an error by following `source` to its end. An `io::Error` built
by the OS (`ErrorData::Os`) or from a constant message (`Simple`, `SimpleMessage`) has no source,
so it is its own root cause; a custom `io::Error` hands `source` on to the error it wraps, whose
answer can change from one call to the next. The statements classify the root cause of an
`io::Error` by a parameter `rootIo`. The assumptions below are stated only for the errors that the
`std::fs` calls of keystore2 return (`IoFromFs`): a statement obtains `IoFromFs e` from its own
hypothesis about the call that returned `e`. -/

/-- The `io::Error` `e` is returned by one of the `std::fs` calls that keystore2 makes on the
paths of the statements: `fs::metadata`, `File::create`, `Metadata::modified`, `fs::read_dir`,
`Path::read_dir`, the `next` of `ReadDir`, `fs::remove_file` or `fs::rename`. On Android these
return an OS error (`Error::from_raw_os_error`) or a constant message (`const_error!`, for example
for a path with a NUL byte), never a custom error. Call sites: id_rotation.rs:57, 75, 81;
legacy_blob.rs:838, 994, 1015, 1027, 1170. -/
def IoFromFs (e : core.io.error.Error) : Prop :=
  (∃ (P : Type) (i : core.convert.AsRef P std.path.Path) (p : P),
      std.fs.metadata i p = ok (.Err e)) ∨
  (∃ (P : Type) (i : core.convert.AsRef P std.path.Path) (p : P),
      std.fs.File.create i p = ok (.Err e)) ∨
  (∃ md, std.fs.Metadata.modified md = ok (.Err e)) ∨
  (∃ (P : Type) (i : core.convert.AsRef P std.path.Path) (p : P),
      std.fs.read_dir i p = ok (.Err e)) ∨
  (∃ p, std.path.Path.read_dir p = ok (.Err e)) ∨
  (∃ it it', std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next it =
      ok (some (.Err e), it')) ∨
  (∃ (P : Type) (i : core.convert.AsRef P std.path.Path) (p : P),
      std.fs.remove_file i p = ok (.Err e)) ∨
  (∃ (P Q : Type) (i : core.convert.AsRef P std.path.Path) (j : core.convert.AsRef Q std.path.Path)
      (p : P) (q : Q), std.fs.rename i j p q = ok (.Err e))

/-- Assumption about an external function, over `source` of `io::Error` and the classifier
`rootIo` of the root cause: an error that a `std::fs` call of keystore2 returned (`IoFromFs`) has
no source, so it is its own root cause, an `io::Error`, which is none of the classified types.
Domain: the errors in `IoFromFs`; call sites: legacy_blob.rs:842, 995, 1021, 1027, 1172;
id_rotation.rs:76, 83, 86 (through `IoRootSpec`). -/
def IoRootAssumption {D : Type _} (source : core.io.error.Error → Result (Option D))
    (rootIo : core.io.error.Error → ErrRoot) : Prop :=
  ∀ e, IoFromFs e → source e = ok none ∧ rootIo e = ErrRoot.other

/-- Assumption about an external function: `Error::source` of `io::Error` (record
`ks2-ext-core-io-error-error-insts-coreerrorerror-source`), with the classifier `rootIo`. It is
`IoRootAssumption` at the extracted symbol. Source: `std/src/io/error.rs`, `impl Error for
io::Error`, `source` (`None` for the OS and simple variants; the `std::fs` calls of `IoFromFs`
build no other variant), and `anyhow` 1.0.102 `root_cause` (`self.chain().last()`), with
keystore2's classifier at error.rs:277-288.
The translation never calls `source`: `anyhow` calls it when it walks the cause chain of an error
built by a `context` call on an `io::Error`. The sites are those `context` calls, every one in the
translation.
Domain: the errors in `IoFromFs`; call sites: id_rotation.rs:76, 83, 86; legacy_blob.rs:842, 995,
1021, 1027, 1172. -/
def IoRootSpec (rootIo : core.io.error.Error → ErrRoot) : Prop :=
  IoRootAssumption core.io.error.Error.Insts.CoreErrorError.source.{0} rootIo

/-- Assumption about an external function, over a `context` call on a `Result` that holds an
`io::Error`, the classifier `rootIo` of the root cause of an `io::Error` and `root` of the new
error: an `Ok v` stays `Ok v` (the context is dropped, so this is stated only for a context type in
`DropSafe`), and an `Err x`, for an error that a `std::fs` call of keystore2 returned, becomes an
`Err e` whose root cause has the class `rootIo x`. The call never panics. Idealisation: allocation
never fails.
Domain: errors in `IoFromFs`, the `Ok` case at context types in `DropSafe`; call sites:
id_rotation.rs:76, 83, 86 (through `IdRotation.IoCtxAssumption`); legacy_blob.rs:842, 995, 1021,
1027, 1172 (through `LegacyBlob.IoErrCtxSpec`). -/
def IoContextAssumption {T C Err : Type} (rootIo : core.io.error.Error → ErrRoot)
    (root : Err → ErrRoot)
    (context : core.result.Result T core.io.error.Error → C →
      Result (core.result.Result T Err)) : Prop :=
  (DropSafe C → ∀ v c, context (.Ok v) c = ok (.Ok v)) ∧
  (∀ x c, IoFromFs x → ∃ e, context (.Err x) c = ok (.Err e) ∧ root e = rootIo x)

/-! ## `anyhow!` on a string literal -/

/-- Assumption about an external function, over the function `format_err`, stated on its returning
path: an error that the call returns comes from a message, so its class under `root` is `other`.
Whether the call returns is not stated.
Domain: errors that a call returns; call sites: metrics_store.rs:152, database/versioning.rs:72
(through `AnyhowFormatErrSpec`). -/
def AnyhowFormatErrAssumption {Err : Type} (root : Err → ErrRoot)
    (format_err : core.fmt.Arguments → Result Err) : Prop :=
  ∀ e, format_err () = ok e → root e = ErrRoot.other

/-- Assumption about an external function: `anyhow::__private::format_err` (record
`ks2-ext-anyhow-private-format-err`). It is `AnyhowFormatErrAssumption` at the extracted symbol:
an error that the call returns has the class `other`. Source: `anyhow` 1.0.102, `src/lib.rs`,
`__private::format_err`: it calls `Error::msg` on the literal (`args.as_str()` is `Some`) or on
the formatted `String`; the new error has no source, so it is its own root cause, a message type
that `ErrRoot` puts in `other`.
The translation erases the arguments of the call (`core.fmt.Arguments` is `Unit`), so a call that
formats a value whose `Display` fails or panics is the same Lean input as a call on a literal.
That is why the assumption does not say that the call returns: a statement takes the outcome
`format_err () = ok e` of its own call as a hypothesis (one call per statement). At the two
translated sites the argument is a string literal, so the call does not format and returns:
`Err(anyhow!("Crash count property is not set"))` (metrics_store.rs:152) and
`Err(anyhow!("In update_version: No rows were updated."))` (database/versioning.rs:72).
Idealisation: allocation never fails.
Domain: errors that a call returns; call sites: metrics_store.rs:152, database/versioning.rs:72. -/
def AnyhowFormatErrSpec (root : anyhow.Error → ErrRoot) : Prop :=
  AnyhowFormatErrAssumption root anyhow.__private.format_err

/-! ## Columns of an SQLite row

The translation keeps `rusqlite`'s `Row`, `ValueRef` and `FromSqlError` opaque. A statement observes
the columns of a row through `cell : RowCells` (`None` when the index is not a column of the row),
the bytes of the name of a column through `colName : ColNames`, a column value through
`vref : ValueRef → SqlValue`, and a conversion error through `fsk : FromSqlError →
FromSqlErrorKind`. -/

/-- The value of an SQLite column (`rusqlite::types::ValueRef`), by storage class. The payload of a
real is not observed: no `FromSql` that the statements use accepts a real. -/
inductive SqlValue where
  /-- `ValueRef::Null` -/
  | null
  /-- `ValueRef::Integer(i)` -/
  | integer (i : Std.I64)
  /-- `ValueRef::Real(_)` -/
  | real
  /-- `ValueRef::Text(bytes)` -/
  | text (bytes : List Std.U8)
  /-- `ValueRef::Blob(bytes)` -/
  | blob (bytes : List Std.U8)

/-- The kind of a `rusqlite::types::FromSqlError`. -/
inductive FromSqlErrorKind where
  /-- `FromSqlError::InvalidType`: the target type does not accept the storage class. -/
  | invalidType
  /-- `FromSqlError::OutOfRange(i)`. -/
  | outOfRange (i : Int)
  /-- Any other error: `FromSqlError::Other`, which wraps an error that can be the root cause, and
  `FromSqlError::InvalidBlobSize`. -/
  | other

/-- The observation of the columns of a `rusqlite` row: the value at a column index, or `None` when
the index is not below the number of columns. -/
abbrev RowCells : Type :=
  rusqlite.row.Row → Std.Usize → Option rusqlite.types.value_ref.ValueRef

/-- The observation of the column names of a `rusqlite` row: the bytes that SQLite gives as the
name of the column at an index (`sqlite3_column_name`). -/
abbrev ColNames : Type := rusqlite.row.Row → Std.Usize → List Std.U8

/-- The bytes `bs` are valid UTF-8: they are the encoding of a string. -/
def Utf8Ok (bs : List Std.U8) : Prop := ∃ s, utf8Bytes s = bs

/-- Assumption about an external function, over `get` of a row with a `usize` index at one target
type `T` whose `column_result` is `cr`, the observation `cell` of the columns, the observation
`colName` of the column names, the observation `fsk` of conversion errors, the observation
`walksSql` of the errors whose cause chain can be walked (the one that the assumptions about
`with_context` and `context` take) and the classifier `rootSql` of the root cause of a
`rusqlite::Error`. `get row i` reads the column `i` and calls `cr` once on its value:
* if `i` is not a column of the row, it returns the error `InvalidColumnIndex`;
* otherwise it returns the value that `cr` returns, fails when `cr` fails, diverges when `cr`
  diverges (rusqlite 0.32.1 `src/row.rs:285-302`), and turns an error of `cr` into a
  `rusqlite::Error`: for the kind `outOfRange` that error is `IntegralValueOutOfRange`;
  for the kind `invalidType` it is `InvalidColumnType`, which copies the column name, for a column
  whose name is valid UTF-8 (`Utf8Ok`); for another name `column_name_unwrap` panics (`expect`)
  and `get` fails with a panic; for the kind `other` (`FromSqlError::Other` and
  `InvalidBlobSize`) it is `FromSqlConversionFailure`, which wraps the conversion error.
`InvalidColumnIndex`, `InvalidColumnType` and `IntegralValueOutOfRange` have no source, so the walk
of their cause chain ends after one step (`walksSql`) and each is its own root cause, of class
`other`; the root cause of `FromSqlConversionFailure` is that of the error it wraps, which is not
stated. Idealisation: allocation never fails (`InvalidColumnType` copies the column name, and
reading a text or blob value asks SQLite for memory).
Domain: every row type, column observation and conversion function; call sites:
database/utils.rs:66; database.rs:2528, 3042, 3043, 3044, 3128 (through `RowGetSpec` and
`DatabaseKeystoreDb.RowGetStringSpec`). -/
def RowGetAssumption {Rw V FE Er T : Type} (cell : Rw → Std.Usize → Option V)
    (colName : Rw → Std.Usize → List Std.U8)
    (fsk : FE → FromSqlErrorKind) (walksSql : Er → Prop) (rootSql : Er → ErrRoot)
    (cr : V → Result (core.result.Result T FE))
    (get : Rw → Std.Usize → Result (core.result.Result T Er)) : Prop :=
  ∀ (row : Rw) (i : Std.Usize),
    (cell row i = none →
      ∃ e, get row i = ok (.Err e) ∧ walksSql e ∧ rootSql e = ErrRoot.other) ∧
    ∀ v, cell row i = some v →
      (∀ x, cr v = ok (.Ok x) → get row i = ok (.Ok x)) ∧
      (∀ fe, cr v = ok (.Err fe) → fsk fe = .invalidType → Utf8Ok (colName row i) →
        ∃ e, get row i = ok (.Err e) ∧ walksSql e ∧ rootSql e = ErrRoot.other) ∧
      (∀ fe, cr v = ok (.Err fe) → fsk fe = .invalidType → ¬ Utf8Ok (colName row i) →
        get row i = fail .panic) ∧
      (∀ fe n, cr v = ok (.Err fe) → fsk fe = .outOfRange n →
        ∃ e, get row i = ok (.Err e) ∧ walksSql e ∧ rootSql e = ErrRoot.other) ∧
      (∀ fe, cr v = ok (.Err fe) → fsk fe = .other → ∃ e, get row i = ok (.Err e)) ∧
      (∀ f, cr v = fail f → get row i = fail f) ∧
      (cr v = div → get row i = div)

/-- Assumption about an external function: `rusqlite::Row::get` with a `usize` index (record
`ks2-ext-rusqlite-row-row-get`), at the seven `FromSql` types that the statements read: `i32`,
`Vec<u8>`, keystore2's `DateTime`, `EncryptedBy` and `Uuid`, `i64` and `Option<String>`, with the
observation `walksSql` that the assumptions about `with_context` and `context` take. Each conjunct
is `RowGetAssumption` at the extracted symbol and that type's `column_result`. Source: rusqlite
0.32.1, `src/row.rs:285-302`, `Row::get`, and `src/row.rs:412-421`, `RowIndex for usize`
(`InvalidColumnIndex` when the index is not below the column count; `InvalidColumnType` with
`column_name_unwrap`; `IntegralValueOutOfRange`, which does not read the name;
`FromSqlConversionFailure` for the other conversion errors), `src/column.rs:79-111`
(`column_name_unwrap`, whose `to_str().expect(…)` panics on a name that is not valid UTF-8), and
`src/error.rs`, `Error::source` (`None` for `InvalidColumnIndex`,
`InvalidColumnType` and `IntegralValueOutOfRange`, so the walk of the cause chain ends at once);
the root cause is the last error of the chain (`anyhow` 1.0.102, `root_cause`), and keystore2
classifies a `rusqlite::Error` root cause as `other`. The columns that keystore2 reads this way
have ASCII names from its own queries (`data` at database.rs:166-170, 242-245, read through
`SqlField::new(1, row)`; `km_uuid` at database.rs:2525-2528; `domain`, `namespace` and `alias` at
database.rs:3038-3045; the name of the PRAGMA at database.rs:3126-3128), so the panic branch is not
reached at its call sites.
The calls are the `get` in `SqlField::get` (database/utils.rs:66), at the types that the two
`new_from_sql` pass (database/utils.rs:187), the reads of `get_key_km_uuid` (database.rs:2528,
`Uuid`) and `load_key_descriptor` (database.rs:3042-3044, `i32`, `i64` and `Option<String>`), and
the read of `pragma` (database.rs:3128) at `i32`; `DatabaseKeystoreDb.RowGetStringSpec` states it
at `String`.
Domain: `rusqlite` rows and `usize` indexes, at those seven types; call sites:
database/utils.rs:66; database.rs:2528, 3042, 3043, 3044, 3128. -/
def RowGetSpec (cell : RowCells) (colName : ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → FromSqlErrorKind)
    (walksSql : rusqlite.error.Error → Prop)
    (rootSql : rusqlite.error.Error → ErrRoot) : Prop :=
  RowGetAssumption cell colName fsk walksSql rootSql
      I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
        I32.Insts.RusqliteTypesFrom_sqlFromSql) ∧
    RowGetAssumption cell colName fsk walksSql rootSql
      alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql.column_result
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
        alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql) ∧
    RowGetAssumption cell colName fsk walksSql rootSql
      database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql.column_result
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
        database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql) ∧
    RowGetAssumption cell colName fsk walksSql rootSql
      database.EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql.column_result
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
        database.EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql) ∧
    RowGetAssumption cell colName fsk walksSql rootSql
      database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql.column_result
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
        database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql) ∧
    RowGetAssumption cell colName fsk walksSql rootSql
      I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
        I64.Insts.RusqliteTypesFrom_sqlFromSql) ∧
    RowGetAssumption cell colName fsk walksSql rootSql
      (core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result
        alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql)
      (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
        (core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql
          alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql))

/-- Assumption about an external function, over `column_result` of `i32`: an integer column `i`
in the range of `i32` gives `Ok i`; an integer column out of that range gives `OutOfRange(i)`; any
other column gives `InvalidType`. It never panics.
Domain: every observation; call sites: database.rs:210-238 (the `MaxBootLevel` entry of
`BlobMetaEntry::new_from_sql`, database/utils.rs:187), database.rs:3042 (through
`I32FromSqlSpec`). -/
def I32FromSqlAssumption {V FE : Type} (vref : V → SqlValue) (fsk : FE → FromSqlErrorKind)
    (cr : V → Result (core.result.Result Std.I32 FE)) : Prop :=
  ∀ v,
    (∀ i : Std.I64, vref v = .integer i → Std.I32.min ≤ i.val → i.val ≤ Std.I32.max →
      ∃ x, cr v = ok (.Ok x) ∧ x.val = i.val) ∧
    (∀ i : Std.I64, vref v = .integer i → (i.val < Std.I32.min ∨ Std.I32.max < i.val) →
      ∃ fe, cr v = ok (.Err fe) ∧ fsk fe = .outOfRange i.val) ∧
    ((¬ ∃ i, vref v = .integer i) → ∃ fe, cr v = ok (.Err fe) ∧ fsk fe = .invalidType)

/-- Assumption about an external function: `FromSql::column_result` of `i32` (record
`ks2-ext-i32-insts-rusqlitetypesfrom-sqlfromsql-column-result`). It is `I32FromSqlAssumption` at
the extracted symbol. Source: rusqlite 0.32.1, `src/types/from_sql.rs`, `from_sql_integral!(i32)`
(`i64::column_result`, then `try_into` with `OutOfRange(i)`), and `src/types/value_ref.rs`,
`as_i64` (`InvalidType` for a column that is not an integer).
It is reached from `Row::get` in rusqlite, outside the translation, at the reads of
database/utils.rs:66 (`MaxBootLevel`) and database.rs:3042.
Domain: SQLite column values; call sites: all translated uses (not restricted). -/
def I32FromSqlSpec (vref : rusqlite.types.value_ref.ValueRef → SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → FromSqlErrorKind) : Prop :=
  I32FromSqlAssumption vref fsk I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result

/-- Assumption about an external function, over `column_result` of `Vec<u8>`: a blob column gives
`Ok` of a vector with its bytes; any other column gives `InvalidType`. It never panics.
Idealisation: allocation never fails.
Domain: every observation; call sites: database.rs:139-162, 210-238 (the byte entries of the two
`new_from_sql`, database/utils.rs:187) (through `VecU8FromSqlSpec`). -/
def VecU8FromSqlAssumption {V FE : Type} (vref : V → SqlValue) (fsk : FE → FromSqlErrorKind)
    (cr : V → Result (core.result.Result (alloc.vec.Vec Std.U8) FE)) : Prop :=
  ∀ v,
    (∀ bs, vref v = .blob bs → ∃ x, cr v = ok (.Ok x) ∧ x.val = bs) ∧
    ((¬ ∃ bs, vref v = .blob bs) → ∃ fe, cr v = ok (.Err fe) ∧ fsk fe = .invalidType)

/-- Assumption about an external function: `FromSql::column_result` of `Vec<u8>` (record
`ks2-ext-alloc-vec-vecu8-insts-rusqlitetypesfrom-sqlfromsql-column-result`). It is
`VecU8FromSqlAssumption` at the extracted symbol. Source: rusqlite 0.32.1,
`src/types/from_sql.rs`, `FromSql for Vec<u8>` (`value.as_blob().map(<[u8]>::to_vec)`), and
`src/types/value_ref.rs`, `as_blob`. An SQLite blob has at most 2^31 - 1 bytes, so its bytes fit in
a `Vec`.
It is reached from `Row::get` in rusqlite, outside the translation, at the reads of
database/utils.rs:66 (the byte entries of the two `new_from_sql`).
Domain: SQLite column values; call sites: all translated uses (not restricted). -/
def VecU8FromSqlSpec (vref : rusqlite.types.value_ref.ValueRef → SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → FromSqlErrorKind) : Prop :=
  VecU8FromSqlAssumption vref fsk alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql.column_result

/-- Assumption about an external function, over `column_result` of `i64`: an integer column `i`
gives `Ok i`; any other column gives `InvalidType`. It never panics.
Domain: every observation; call sites: database.rs:3043 (through `I64FromSqlSpec`). -/
def I64FromSqlAssumption {V FE : Type} (vref : V → SqlValue) (fsk : FE → FromSqlErrorKind)
    (cr : V → Result (core.result.Result Std.I64 FE)) : Prop :=
  ∀ v, (∀ i, vref v = .integer i → cr v = ok (.Ok i)) ∧
    ((¬ ∃ i, vref v = .integer i) → ∃ fe, cr v = ok (.Err fe) ∧ fsk fe = .invalidType)

/-- Assumption about an external function: `FromSql::column_result` of `i64` (record
`ks2-ext-i64-insts-rusqlitetypesfrom-sqlfromsql-column-result`). It is `I64FromSqlAssumption` at
the extracted symbol. Source: rusqlite 0.32.1, `src/types/from_sql.rs:136-141` (`value.as_i64()`),
and `src/types/value_ref.rs:41-46`, `as_i64` (`InvalidType` for a column that is not an integer).
It is reached from `Row::get` in rusqlite, outside the translation, at the namespace column of
`load_key_descriptor` (database.rs:3043).
Domain: SQLite column values; call sites: all translated uses (not restricted). -/
def I64FromSqlSpec (vref : rusqlite.types.value_ref.ValueRef → SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → FromSqlErrorKind) : Prop :=
  I64FromSqlAssumption vref fsk I64.Insts.RusqliteTypesFrom_sqlFromSql.column_result

/-- Assumption about an external function, over `column_result` of `Option<String>`: a `NULL`
column gives `Ok None`; a text column whose bytes are the UTF-8 encoding of `s` gives `Ok (Some
s)`; a text column that is not valid UTF-8 gives an error of the kind `other` (the `Utf8Error` in
`FromSqlError::Other`); any other column gives `InvalidType`. It never panics.
Idealisation: allocation never fails (the text is copied into a `String`).
Domain: every observation; call sites: database.rs:3044 (through `OptionStringFromSqlSpec`). -/
def OptionStringFromSqlAssumption {V FE : Type} (vref : V → SqlValue) (fsk : FE → FromSqlErrorKind)
    (cr : V → Result (core.result.Result (Option String) FE)) : Prop :=
  ∀ v,
    (vref v = .null → cr v = ok (.Ok none)) ∧
    (∀ s, vref v = .text (utf8Bytes s) → cr v = ok (.Ok (some s))) ∧
    (∀ bs, vref v = .text bs → ¬ Utf8Ok bs → ∃ fe, cr v = ok (.Err fe) ∧ fsk fe = .other) ∧
    ((vref v ≠ .null ∧ ¬ ∃ bs, vref v = .text bs) →
      ∃ fe, cr v = ok (.Err fe) ∧ fsk fe = .invalidType)

/-- Assumption about an external function: `FromSql::column_result` of `Option<T>` (record
`ks2-ext-core-option-option-insts-rusqlitetypesfrom-sqlfromsql-column-result`) at `T = String`, the
one instance keystore2 reads. It is `OptionStringFromSqlAssumption` at the extracted symbol.
Source: rusqlite 0.32.1, `src/types/from_sql.rs:238-246` (`Null` gives `Ok(None)`, otherwise
`T::column_result(value).map(Some)`), `src/types/from_sql.rs:172-177` (`String` is
`value.as_str().map(ToString::to_string)`), and `src/types/value_ref.rs:85-92`, `as_str`
(`std::str::from_utf8`, whose error is boxed in `FromSqlError::Other`; `InvalidType` for a column
that is not text).
It is reached from `Row::get` in rusqlite, outside the translation, at the alias column of
`load_key_descriptor` (database.rs:3044).
Domain: SQLite column values; call sites: all translated uses (not restricted). -/
def OptionStringFromSqlSpec (vref : rusqlite.types.value_ref.ValueRef → SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → FromSqlErrorKind) : Prop :=
  OptionStringFromSqlAssumption vref fsk
    (core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql.column_result
      alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql)

/-! ## Guards, transactions and sets

The translation keeps the guards of `Mutex` and `RwLock`, a `rusqlite` transaction and `HashSet`
opaque. The closed instances are in the spec files, at the concrete types that keystore2 uses; the
parameterised assumptions here are only the shapes of those instances. A statement observes the
value behind a guard through `held`: the value that the lock protects now, seen through that guard
value. For a guard that `lock`, `read` or `write` just returned this is the value at acquisition.
A write through `deref_mut` returns a function `back` that gives the guard after the write, which
holds the written value; the translation of keystore2 discards that guard (a dropped write), so no
statement says what a later lock call sees. A statement observes the connection of a transaction
through `conn`, and the elements of a set through `elems`, each stored element once. -/

/-- The shape of an assumption about a `deref`, with the observation `view` of its target: the call
never panics and returns `view g`.
Domain: the closed instances; call sites: database/perboot.rs:101 (through
`DatabasePerboot.TokenSetReadDerefSpec`); database/versioning.rs:67, database.rs:2487, 2525, 3037
(through `TxDerefSpec`). -/
def DerefAssumption {G T : Type} (view : G → T) (deref : G → Result T) : Prop :=
  ∀ g, deref g = ok (view g)

/-- The shape of an assumption about a `deref_mut` of a guard, with the observation `view` of the
value behind the guard: the call never panics and returns `view g`, the value that the guard
protects now, with a function `back` that gives the guard after a write; that guard protects the
written value.
Domain: the closed instances; call sites: database.rs:613-614 (through
`Database.KeySetDerefMutSpec`); database/perboot.rs:86 (through
`DatabasePerboot.TokenSetWriteDerefMutSpec`). -/
def DerefMutAssumption {G T : Type} (view : G → T) (deref_mut : G → Result (T × (T → G))) :
    Prop :=
  ∀ g, ∃ back, deref_mut g = ok (view g, back) ∧ ∀ t, view (back t) = t

/-- Assumption about an external function: `Deref<Target = Connection>` of a `rusqlite`
`Transaction` (record
`ks2-ext-rusqlite-transaction-transaction-insts-coreopsderefderefconnection-deref`), with the
observation `conn` of the connection of a transaction. It is `DerefAssumption` at the extracted
symbol. Source: rusqlite 0.32.1, `src/transaction.rs`, `Deref for Transaction` (`self.conn`).
The calls are in `update_version` (database/versioning.rs:67), `delete_received_grants`
(database.rs:2487), `get_key_km_uuid` (database.rs:2525) and the transaction closure of
`load_key_descriptor` (database.rs:3037).
Domain: every transaction; call sites: all translated uses (not restricted). -/
def TxDerefSpec (conn : rusqlite.transaction.Transaction → rusqlite.Connection) : Prop :=
  DerefAssumption conn rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref

/-- The shape of an assumption about `len` of a set, with the observation `elems`: the call never
panics and returns the number of elements.
Domain: the closed instances; call sites: database/perboot.rs:101 (through
`DatabasePerboot.TokenSetLenSpec`). -/
def HashSetLenAssumption {S T : Type} (elems : S → List T) (len : S → Result Std.Usize) : Prop :=
  ∀ s, ∃ n, len s = ok n ∧ n.val = (elems s).length

/-- The shape of an assumption about `insert` of a set of `i64` (whose `Eq` is equality of the
numbers), with the observation `elems`: when `x` is already an element, or the set has fewer than
`usize::MAX` elements, the call never panics, returns `true` exactly when `x` is not an element,
and the new set has the elements of the old one and `x`. A set never holds more elements than a
`usize` counts, so a set of `usize::MAX` elements is outside the assumption when `x` is new.
Idealisation: allocation never fails (a set that grows can still overflow its capacity before
`usize::MAX` elements; that is treated like an allocation failure). The token set of
`database/perboot.rs` is not covered: it is changed with `replace` (database/perboot.rs:86), and its
element type compares only the token id fields (database/perboot.rs:45-63).
Domain: sets of `i64` below `usize::MAX` elements or that hold `x`; call sites: database.rs:614
(through `Database.KeySetInsertSpec`). -/
def HashSetInsertAssumption {S : Type} (elems : S → List Std.I64)
    (insert : S → Std.I64 → Result (Bool × S)) : Prop :=
  ∀ s x, (x ∈ elems s ∨ (elems s).length < Std.Usize.max) →
    ∃ b s', insert s x = ok (b, s') ∧ (b = true ↔ x ∉ elems s) ∧
      ∀ y, y ∈ elems s' ↔ y = x ∨ y ∈ elems s

/-! ## Equality of pairs -/

/-- The shape of an assumption about the `eq` of pairs, with the comparisons `pa` and `pb` of the
components: `eq a b` compares the first components and, only when they are equal, the second ones
(`&&`); a failure of a component comparison is a failure of `eq`. The two comparisons are pure
functions here; the closed instance `PairEqSpec` fixes them at component types whose comparison
has no effect.
Domain: the closed instance; call sites: database.rs:708;
shared_secret_negotiation.rs:57 (through `PairEqSpec`). -/
def PairEqAssumption {A B : Type} (pa : core.cmp.PartialEq A A) (pb : core.cmp.PartialEq B B)
    (eq : A × B → A × B → Result Bool) : Prop :=
  ∀ a b, eq a b = (do let r ← pa.eq a.1 b.1; if r then pb.eq a.2 b.2 else ok false)

/-- The extracted pair comparison for the key-blob field of `KeyEntry`.
Rust compares the bytes first, then the metadata
when the bytes agree (`core/src/tuple.rs`, `tuple_impls!`).
Domain: every pair of a byte vector and blob metadata;
call sites: all translated uses (not restricted), database.rs:708. -/
def BlobInfoPairEqSpec : Prop :=
  PairEqAssumption (core.cmp.PartialEqVec core.cmp.PartialEqU8)
    database.BlobMetaData.Insts.CoreCmpPartialEqBlobMetaData
    (Pair.Insts.CoreCmpPartialEqPair.eq (core.cmp.PartialEqVec core.cmp.PartialEqU8)
      database.BlobMetaData.Insts.CoreCmpPartialEqBlobMetaData)

/-- The extracted pair comparison for the version of a shared-secret participant.
The major and minor components are compared in order.
Domain: every pair of `usize` values;
call sites: all translated uses (not restricted), shared_secret_negotiation.rs:57. -/
def UsizePairEqSpec : Prop :=
  PairEqAssumption core.cmp.PartialEqUsize core.cmp.PartialEqUsize
    (Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize core.cmp.PartialEqUsize)

/-- The two instances of `PairEqAssumption` for the pair types compared by keystore2
(record `ks2-ext-pair-insts-corecmppartialeqpair-eq`).
Domain: the key-blob and version pairs;
call sites: database.rs:708, shared_secret_negotiation.rs:57. -/
def PairEqSpec : Prop := BlobInfoPairEqSpec ∧ UsizePairEqSpec

/-! ## Clones of optional values -/

/-- The shape of an assumption about `Option::clone` at an element type whose clone copies the
value: the call never panics and returns an equal option. Idealisation: allocation never fails.
Domain: the closed instance; call sites: enforcements.rs:352; service.rs:326 (through
`OptionCloneSpec`). -/
def OptionCloneAssumption {T : Type} (clone : Option T → Result (Option T)) : Prop :=
  ∀ x, clone x = ok x

open android_hardware_security_secureclock.aidl.android.hardware.security.secureclock in
open TimeStampToken.TimeStampToken.Insts renaming CoreCloneClone → timeStampCloneInst in
/-- The extracted `Option::clone` for the cached timestamp. Rust's `Clone for Option` clones
the token inside `Some`. The stand-in derives `Clone` for the timestamp token.
Domain: every optional timestamp token;
call sites: all translated uses (not restricted), enforcements.rs:352. -/
def OptionTimeStampCloneSpec : Prop :=
  OptionCloneAssumption (core.option.Option.Insts.CoreCloneClone.clone timeStampCloneInst)

/-- The extracted `Option::clone` for module information. Cloning `Some` copies the byte vector.
Idealisation: allocation never fails.
Domain: every optional byte vector;
call sites: all translated uses (not restricted), service.rs:326. -/
def OptionBytesCloneSpec : Prop :=
  OptionCloneAssumption (core.option.Option.Insts.CoreCloneClone.clone
    (core.clone.CloneallocvecVec core.clone.CloneU8))

/-- The two instances of `OptionCloneAssumption` for the optional types cloned by keystore2
(record `ks2-ext-core-option-option-insts-corecloneclone-clone`).
Domain: optional timestamp tokens and byte vectors;
call sites: enforcements.rs:352, service.rs:326. -/
def OptionCloneSpec : Prop := OptionTimeStampCloneSpec ∧ OptionBytesCloneSpec

/-! ## Thread-local values

`LocalKey::with` gives the closure a reference to the value of a thread-local key on the calling
thread; the first access on a thread runs the initialiser of the key. The translation erases the
reference, so the closure gets the value itself. The observation `cell` says what one access sees:
`some c`, the value `c` of the key on the calling thread (made by the initialiser on the first
access), or `none` when the access panics (the initialiser panics, or the value was already
destroyed while the thread exits). One access is observed per statement (idealisation I3). -/

/-- The shape of an assumption about `LocalKey::with`, over the closure instance `inst`, the
observation `cell` and the function `with_`: when the access panics, the call panics and does not
call the closure; otherwise it calls the closure once on the value of the key and returns what the
closure returns, a panic of the closure included.
Domain: the closed instance; call sites: enforcements.rs:324, 661; maintenance.rs:399;
service.rs:313, 319, 343 (through `DbWithSpec`). -/
def LocalKeyWithAssumption {T F R : Type} (inst : core.ops.function.FnOnce F T R)
    (cell : std.thread.local.LocalKey T → Option T)
    (with_ : std.thread.local.LocalKey T → F → Result R) : Prop :=
  ∀ lk f, (cell lk = none → with_ lk f = fail .panic) ∧
    ∀ c, cell lk = some c → with_ lk f = inst.call_once f c

open enforcements.AuthInfo.after_finish.closure.Insts in
open enforcements.Enforcements.find_auth_token.closure.Insts in
open enforcements.Enforcements.get_auth_tokens.closure.Insts in
open enforcements.Enforcements.get_auth_tokens.closure_1.Insts in
open enforcements.Enforcements.get_last_auth_time.closure.Insts in
open maintenance.Maintenance.get_app_uids_affected_by_sid.closure.Insts in
open service.KeystoreService.list_entries.closure.Insts in
open service.KeystoreService.list_entries_batched.closure.Insts in
open service.KeystoreService.count_num_entries.closure.Insts in
/-- Assumption about an external function: `LocalKey::with` (record
`ks2-ext-std-thread-local-localkey-with`) on the thread-local database key `DB` (globals.rs:93-99),
for each closure that keystore2 passes to it in the translated code: the closure of
`AuthInfo::after_finish` (enforcements.rs:324-328), that of `Enforcements::find_auth_token`
(enforcements.rs:661) with each of the three predicates that keystore2 passes to it
(enforcements.rs:799-801, 809-816, 846), and those of `get_app_uids_affected_by_sid`
(maintenance.rs:399), `list_entries` (service.rs:313), `count_num_entries` (service.rs:319) and
`list_entries_batched` (service.rs:343). Each conjunct is `LocalKeyWithAssumption` at the extracted
symbol, with the same observation `cell` of the key. These closures capture integers, copies of
AIDL values and shared references; dropping one (on the panic of the access) runs no code that can
panic.
Source: `std/src/thread/local.rs`, `LocalKey::with` (`try_with(f).expect(..)`: a panic when the
value cannot be accessed) and the lazy initialisation of `thread_local!`. The initialiser of `DB`,
`RefCell::new(create_thread_local_db())`, panics when the database cannot be opened and when the
first clean-up of the database fails (globals.rs:68-91).
Domain: the key `DB` and these closures; call sites: enforcements.rs:324, 661; maintenance.rs:399;
service.rs:313, 319, 343. -/
def DbWithSpec (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
    Option (core.cell.RefCell database.KeystoreDB)) : Prop :=
  LocalKeyWithAssumption CoreOpsFunctionFnOnceTupleShared1RefCellKeystoreDBResultTupleError cell
      (std.thread.local.LocalKey.with
        CoreOpsFunctionFnOnceTupleShared1RefCellKeystoreDBResultTupleError) ∧
    LocalKeyWithAssumption
      (CoreOpsFunctionFnOnceTupleShared0RefCellKeystoreDBOptionAuthTokenEntry
        CoreOpsFunctionFnTupleShared3AuthTokenEntryBool) cell
      (std.thread.local.LocalKey.with
        (CoreOpsFunctionFnOnceTupleShared0RefCellKeystoreDBOptionAuthTokenEntry
          CoreOpsFunctionFnTupleShared3AuthTokenEntryBool)) ∧
    LocalKeyWithAssumption
      (CoreOpsFunctionFnOnceTupleShared0RefCellKeystoreDBOptionAuthTokenEntry
        CoreOpsFunctionFnTupleShared4AuthTokenEntryBool) cell
      (std.thread.local.LocalKey.with
        (CoreOpsFunctionFnOnceTupleShared0RefCellKeystoreDBOptionAuthTokenEntry
          CoreOpsFunctionFnTupleShared4AuthTokenEntryBool)) ∧
    LocalKeyWithAssumption
      (CoreOpsFunctionFnOnceTupleShared0RefCellKeystoreDBOptionAuthTokenEntry
        CoreOpsFunctionFnTupleShared2AuthTokenEntryBool) cell
      (std.thread.local.LocalKey.with
        (CoreOpsFunctionFnOnceTupleShared0RefCellKeystoreDBOptionAuthTokenEntry
          CoreOpsFunctionFnTupleShared2AuthTokenEntryBool)) ∧
    LocalKeyWithAssumption
      CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecAppUidError cell
      (std.thread.local.LocalKey.with
        CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecAppUidError) ∧
    LocalKeyWithAssumption
      CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecKeyDescriptorError cell
      (std.thread.local.LocalKey.with
        CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecKeyDescriptorError) ∧
    LocalKeyWithAssumption
      CoreOpsFunctionFnOnceTupleShared4RefCellKeystoreDBResultVecKeyDescriptorError cell
      (std.thread.local.LocalKey.with
        CoreOpsFunctionFnOnceTupleShared4RefCellKeystoreDBResultVecKeyDescriptorError) ∧
    LocalKeyWithAssumption
      CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultI32Error cell
      (std.thread.local.LocalKey.with
        CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultI32Error)

/-! ## `context` on an `anyhow::Error` whose cause chain can be walked -/

open core.result.Result.Insts.AnyhowContext in
/-- A call `r.context(s)` with a `String` message on a result that holds an `anyhow::Error` and a
`T`: `WalkedContextAssumption` at the extracted `context`, with the class `root` for both errors.
The new error has the root cause of the old one when the cause chain of the old one can be walked
(`walks`).
At a successful load, the error predicate may be `fun _ => False`; the String context still
preserves every successful value. Error branches use the returning stable walk of the error
received by the context, including the error returned by `with_transaction` at an outer wrap.
Domain: `String` context at every success type `T`, and errors with a stable returning cause walk;
call sites: all translated uses (not restricted). -/
abbrev AnyWalkedCtxSpec (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (T : Type) : Prop :=
  WalkedContextAssumption walks root root
    (context (T := T) anyhow.Error.Insts.AnyhowContextExtStdError
      alloc.string.String.Insts.CoreFmtDisplay)

/-- `Result::context` never turns an `Err` into an `Ok`: on every `Err x`, it wraps `x` in an
`Err` without walking `x.source()` (anyhow 1.0.102, `src/context.rs`).
Domain: every error `x`, every context `c`, every `T`;
call sites: all translated uses (not restricted). -/
def ContextPreservesErrAssumption {T E Err C : Type}
    (context : core.result.Result T E → C → Result (core.result.Result T Err)) : Prop :=
  ∀ x c v, context (.Err x) c ≠ ok (.Ok v)

/-- Closed instance of `ContextPreservesErrAssumption` for `Result<T, anyhow::Error>::context`
with a `String` message (record `ks2-ext-core-result-result-insts-anyhowcontext-context`).
Domain: every `anyhow::Error`, every `String` context, every `T`;
call sites: all translated uses (not restricted). -/
abbrev AnyCtxPreservesErrSpec (T : Type) : Prop :=
  ContextPreservesErrAssumption
    (core.result.Result.Insts.AnyhowContext.context (T := T)
      anyhow.Error.Insts.AnyhowContextExtStdError
      alloc.string.String.Insts.CoreFmtDisplay)

/-- `Result::context` preserves every `Ok` value without inspecting any error or cause chain when
dropping the context cannot panic (`&str` or `String`) (anyhow 1.0.102, `src/context.rs`).
Domain: every success value `v`, every `&str`/`String` context `c`, every `T`;
call sites: all translated uses (not restricted). -/
def ContextPreservesOkAssumption {T E Err C : Type}
    (context : core.result.Result T E → C → Result (core.result.Result T Err)) : Prop :=
  ∀ v c, context (.Ok v) c = ok (.Ok v)

/-- Closed instance of `ContextPreservesOkAssumption` for `Result<T, anyhow::Error>::context`
with a `&str` message (record `ks2-ext-core-result-result-insts-anyhowcontext-context`).
Domain: every `v : T`, every `&str` context `c`, every `T`;
call sites: all translated uses (not restricted). -/
abbrev AnyStrCtxPreservesOkSpec (T : Type) : Prop :=
  ContextPreservesOkAssumption
    (core.result.Result.Insts.AnyhowContext.context (T := T)
      anyhow.Error.Insts.AnyhowContextExtStdError
      (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay))

/-- Closed instance of `ContextPreservesErrAssumption` for `Result<T, anyhow::Error>::context`
with a `&str` message (record `ks2-ext-core-result-result-insts-anyhowcontext-context`).
Domain: every `anyhow::Error`, every `&str` context `c`, every `T`;
call sites: all translated uses (not restricted). -/
abbrev AnyStrCtxPreservesErrSpec (T : Type) : Prop :=
  ContextPreservesErrAssumption
    (core.result.Result.Insts.AnyhowContext.context (T := T)
      anyhow.Error.Insts.AnyhowContextExtStdError
      (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay))

/-- Closed instance of `ContextPreservesOkAssumption` for `Result<T, anyhow::Error>::context`
with an owned `String` message (record `ks2-ext-core-result-result-insts-anyhowcontext-context`).
Domain: every `v : T`, every `String` context `c`, every `T`;
call sites: all translated uses (not restricted). -/
abbrev AnyStringCtxPreservesOkSpec (T : Type) : Prop :=
  ContextPreservesOkAssumption
    (core.result.Result.Insts.AnyhowContext.context (T := T)
      anyhow.Error.Insts.AnyhowContextExtStdError
      alloc.string.String.Insts.CoreFmtDisplay)

open core.result.Result.Insts.AnyhowContext in
/-- A call `r.context("..")` with a `&str` message on a result that holds an `anyhow::Error` and a
`T`: as `AnyWalkedCtxSpec`, with a `&str` message.
The sites include the closure of `AuthInfo::after_finish` and the unbind transaction closure; the
call at enforcements.rs:341 is stated with `AnyStrCtxPreservesOkSpec` on its success path and with
this assumption on its error path.
Domain: `anyhow::Error` inputs whose cause chain can be walked, a `&str` context, every `T`;
call sites: all translated uses (not restricted). -/
abbrev AnyWalkedStrCtxSpec (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (T : Type) : Prop :=
  WalkedContextAssumption walks root root
    (context (T := T) anyhow.Error.Insts.AnyhowContextExtStdError
      (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay))

/-- Whether `log` level `lvl` passes both the static (`STATIC_MAX_LEVEL`) and runtime
(`log::max_level`) guards emitted by the `log::info!`/`log::warn!` macros (log 0.4.29). -/
def LogLevelEnabled (lvl : log.Level) : Prop :=
  core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
    lvl log.STATIC_MAX_LEVEL = ok true ∧
  ∃ lf, log.max_level = ok lf ∧
    core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
      lvl lf = ok true

/-- Observation assumption for `log::__private_api::log` (log 0.4.29, `src/__private_api.rs`):
when invoked at target `t.1` and level `lv` with the global logger and empty key-values and
returning `ok ()`, the installed logger's `log` method is invoked at `(t.1, lv)`
(`logged t.1 lv = true`). Callers obtain the invocation of `logFn` by inverting a returning wrapper
call rather than assuming a total `logFn = ok ()` premise.
Domain: every returning call to `log::__private_api::log` with `GlobalLogger` and empty
key-values; call sites: all translated uses (not restricted). -/
def LogDispatchAssumption (logged : Str → log.Level → Bool)
    (logFn : log.__private_api.GlobalLogger → core.fmt.Arguments → log.Level →
      (Str × Str × core.panic.location.Location) → Unit → Result Unit) : Prop :=
  ∀ l a lv t, logFn l a lv t () = ok () → logged t.1 lv = true

/-- Closed instance of `LogDispatchAssumption` at `log::__private_api::log` (record
`ks2-ext-log-private-api-log`), shared by all callers (`enforcements.rs`, `utils.rs`).
Domain: every returning call to `log::__private_api::log` with `GlobalLogger` and empty
key-values; call sites: all translated uses (not restricted). -/
def LogDispatchSpec (logged : Str → log.Level → Bool) : Prop :=
  LogDispatchAssumption logged
    (log.__private_api.log Tuple.Insts.Log__private_apiSealedKVs
      log.__private_api.GlobalLogger.Insts.LogLog)

/-- Whether `log` level `lvl` is filtered out by either the static (`STATIC_MAX_LEVEL`) or
runtime (`log::max_level`) guard emitted by `log::info!`/`log::warn!` (log 0.4.29). -/
def LogLevelDisabled (lvl : log.Level) : Prop :=
  core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
    lvl log.STATIC_MAX_LEVEL = ok false ∨
  (core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
    lvl log.STATIC_MAX_LEVEL = ok true ∧
   ∃ lf, log.max_level = ok lf ∧
     core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
       lvl lf = ok false)

/-- Open returning-log assumption for one macro call site at `(target, lvl)`: either logging at
`lvl` is disabled by the static or runtime level guard (so `loc` and `log` do not run), or
logging at `lvl` is enabled and `loc` together with `logFn` at `(target, target, l)` return
normally. The statements take it at the `warn!` sites utils.rs:847, 864 and the `info!` site
enforcements.rs:244.
Domain: macro sites using `GlobalLogger` and empty key-values; call sites: all translated uses
(not restricted). -/
def LogCallReturnsAssumption (target : Str) (lvl : log.Level)
    (staticCmp : Result Bool) (maxLvl : Result log.LevelFilter)
    (dynCmp : log.LevelFilter → Result Bool)
    (locFn : Result core.panic.location.Location)
    (logFn : log.__private_api.GlobalLogger → core.fmt.Arguments → log.Level →
      (Str × Str × core.panic.location.Location) → Unit → Result Unit) : Prop :=
  (staticCmp = ok false ∨
    (staticCmp = ok true ∧ ∃ lf, maxLvl = ok lf ∧ dynCmp lf = ok false)) ∨
  (staticCmp = ok true ∧
    (∃ lf, maxLvl = ok lf ∧ dynCmp lf = ok true) ∧
    ∃ l, locFn = ok l ∧
      ∀ (g : log.__private_api.GlobalLogger) (a : core.fmt.Arguments),
        logFn g a lvl (target, target, l) () = ok ())

/-- Closed instance of `LogCallReturnsAssumption` at the extracted `log` symbols for one macro
call site at `(target, lvl)` (records
`ks2-ext-log-level-insts-corecmppartialordlevelfilter-partial-cmp`,
`ks2-ext-log-max-level`, `ks2-ext-log-private-api-loc`, `ks2-ext-log-private-api-log`). Covers
both disabled logging (`LogLevelDisabled lvl`, placing no requirement on `loc` or `log`) and
enabled returning logging at `(target, lvl)` without a total `LogPrivateApiLogSpec` premise.
The statements take it at the `warn!` sites utils.rs:847, 864 and the `info!` site
enforcements.rs:244.
Domain: macro sites using `GlobalLogger` and empty key-values; call sites: all translated uses
(not restricted). -/
def LogCallReturnsSpec (target : Str) (lvl : log.Level) : Prop :=
  LogCallReturnsAssumption target lvl
    (core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
      lvl log.STATIC_MAX_LEVEL)
    log.max_level
    (fun lf => core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
      lvl lf)
    log.__private_api.loc
    (log.__private_api.log Tuple.Insts.Log__private_apiSealedKVs
      log.__private_api.GlobalLogger.Insts.LogLog)

end Keystore2Verify.ExternalsMore
