/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Specs.Defs.Globals

/-!
# Definitions for the statements about `utils`

New assumptions about external functions, and the shapes they share. Each assumption is a `Prop`:
nothing here is an axiom and nothing is proved. A theorem takes the assumptions it needs as
explicit hypotheses.

The adapter `FlatMap` is an opaque type in the translation. `Map` is a structure of the Aeneas
library with the fields `iter` and `f`, but `Iterator::map` and `Map::next` are declared only by
their types. Each assumption below constrains one external function and looks at an adapter only
through observations that the theorem takes as parameters: the iterator it reads from (`src`),
the state of its closure (`fn`) and, for `FlatMap`, the inner iterator it is working through
(`front`). For `Map`, the fields `iter` and `f` are such observations.
-/

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals
open core.iter.traits.iterator
open core.iter.traits.collect
open core.iter.adapters
open core.ops.function
open alloc.vec
open core.option.Option.Insts.CoreDefaultDefault renaming default → optionDefault
open core.option.Option.Insts.CoreCmpPartialEqOption renaming eq → optionEq
open core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator renaming next → mapNext
open core.iter.adapters.flatten.FlatMap.Insts.CoreIterTraitsIteratorIterator renaming
  next → flatMapNext

/-! ## Option -/

/-- Assumption about an external function: `default` returns `None` and does not panic. The shape
is `Globals.OptionDefaultAssumption`; this name is an abbreviation of it.
Domain: every payload type; call sites: all translated uses (not restricted). -/
abbrev OptionDefaultAssumption {T : Type} (default : Result (Option T)) : Prop :=
  Globals.OptionDefaultAssumption default

/-- Closed instance of `OptionDefaultAssumption` for `Option::<i32>::default()`. Record id
`ks2-ext-core-option-option-insts-coredefaultdefault-default`. Source: `core/src/option.rs`,
`Default for Option` (`None`).
Domain: the one constant `Option::<i32>::default()`; call sites: all translated uses (not
restricted). -/
def OptionDefaultI32Spec : Prop :=
  OptionDefaultAssumption (optionDefault Std.I32)

/-- Assumption about an external function: `eq` on two options does not panic and returns `true`
exactly when the two options are equal.
Domain: payload types with a decidable equality, every pair of options; call sites: all translated
uses (not restricted). -/
def OptionEqAssumption {T : Type} [DecidableEq T]
    (eq : Option T → Option T → Result Bool) : Prop :=
  ∀ a b, eq a b = ok (decide (a = b))

/-- Closed instance of `OptionEqAssumption` for `Option::<i32>::eq` with the equality of `i32`.
Record id `ks2-ext-core-option-option-insts-corecmppartialeqoption-eq`. Source:
`core/src/option.rs`, the derived `PartialEq for Option`, with the equality of `i32`.
Domain: every pair of `Option<i32>`; call sites: all translated uses (not restricted). -/
def OptionEqI32Spec : Prop :=
  OptionEqAssumption
    (optionEq (T := Std.I32) core.cmp.PartialEqI32)

/-! ## The Android user of a uid -/

/-- The shape of an assumption about an external function, over `multiuser_get_user_id`: the call
never panics and returns the Android user of the uid, `uid / 100000` (`AID_USER_OFFSET` uids per
user).
Domain: the closed instance; call sites: utils.rs:84 (through `MultiuserGetUserIdSpec`). -/
def MultiuserGetUserIdAssumption (f : Std.U32 → Result Std.U32) : Prop :=
  ∀ uid, ∃ u, f uid = ok u ∧ u.val = uid.val / 100000

/-- Assumption about an external function: `rustutils::android::users::multiuser_get_user_id`
(record `ks2-ext-rustutils-android-users-multiuser-get-user-id`). It is
`MultiuserGetUserIdAssumption` at the extracted symbol. Source: the stand-in
fvs-harness/util/rustutils/src/lib.rs:84-91 (`uid / AID_USER_OFFSET`, with `AID_USER_OFFSET =
100000`), as `multiuser_get_user_id` of Android's `cutils/multiuser.h`.
Domain: every `u32`; call sites: utils.rs:84. -/
def MultiuserGetUserIdSpec : Prop :=
  MultiuserGetUserIdAssumption rustutils.android.users.multiuser_get_user_id

/-! ## Android permission checks -/

/-- Observations of the immutable Binder status accessors and the signed discriminant of the
exception code. These accessors and enum constructors are opaque in the extraction
(fvs-harness/binder/src/lib.rs:55-72, error.rs:204-216). -/
structure BinderStatusReads where
  /-- Exception code reported by `Status::exception_code`. -/
  exceptionCode : binder.Status → binder.ExceptionCode
  /-- Signed integer discriminant of a `binder::ExceptionCode`. -/
  discriminant : binder.ExceptionCode → Int
  /-- Service-specific error code reported by `Status::service_specific_error`. -/
  serviceSpecificError : binder.Status → Std.I32
  /-- Transaction status code reported by `Status::transaction_error`. -/
  transactionError : binder.Status → binder.StatusCode

/-- Keystore2's projection of one failed Binder status. SERVICE_SPECIFIC is -8 and
TRANSACTION_FAILED is -129. Each branch reads its payload from this same status. -/
def BinderStatusReads.failure (reads : BinderStatusReads) (s : binder.Status) : error.Error :=
  let code := reads.exceptionCode s
  if reads.discriminant code = -8 then .Binder code (reads.serviceSpecificError s)
  else if reads.discriminant code = -129 then .BinderTransaction (reads.transactionError s)
  else .Binder code 0#i32

/-- The shape of the keystore2 contract for the failed Boolean Binder result at utils.rs:236.
Domain: every failed status of this result type; call sites: utils.rs:236. -/
def MapBinderStatusAssumption (reads : BinderStatusReads)
    (mapStatus : core.result.Result Bool binder.Status →
      Result (core.result.Result Bool error.Error)) :
    Prop := ∀ s, mapStatus (.Err s) = ok (.Err (reads.failure s))

/-- Unproved assumption about keystore2 code: `error::map_binder_status` (error.rs:204-216,
record `ks2-ext-error-map-binder-status`). It observes the exception code of the failed status
before choosing which status accessor supplies its detail.
Intent: the doc comment at error.rs:201-203 requires preservation of the exception and service
detail.
Domain: every failed Boolean permission check; call sites: utils.rs:236. -/
def MapBinderStatusContract (reads : BinderStatusReads) : Prop :=
  MapBinderStatusAssumption reads (error.map_binder_status (T := Bool))

/-- The outcome of the permission check that `check_android_permission` makes for the calling app
(one observation per call, idealisation I3): the lookup of the service `permission` failed
(`noController`); or `checkPermission` for the permission, the calling pid and the calling uid
returned `true` (`granted`), `false` (`denied`), or the failed Binder status `s` (`failed s`). -/
inductive PermAnswer where
  | noController
  | granted
  | denied
  | failed (s : binder.Status)

/-- The root class of the error that `check_android_permission perm err` returns for an answer, or
`none` when it returns `Ok(())`: a granted permission passes; a denied one gives the caller's
error `err`; a failed lookup gives the Binder status code (`other`); a failed `checkPermission`
gives the keystore2 error that `map_binder_status` makes of its status, a `Binder` or
`BinderTransaction` error. -/
def permOutcome (reads : BinderStatusReads) (err : error.Error) : PermAnswer → Option ErrRoot
  | .granted => none
  | .denied => some (.ks err)
  | .noController => some .other
  | .failed s => some (.ks (reads.failure s))

/-- Unproved assumption about keystore2 code: `check_android_permission` (utils.rs:223-241) (the
shape of the contract, over a function parameter), over the classifier `root`, the observation
`answer` of the permission check for a permission and the function `check`: when the call returns
`r`, `r` is `Ok(())` for a granted permission, and otherwise an error whose root class is
`permOutcome reads err (answer perm)`: the caller's error on denial, the mapped Binder error when
`checkPermission` fails (error.rs:204-216). The contract says nothing about a run that fails: after
the lookup the call arms a watch point around `checkPermission`, which panics when the lock of the
watchdog state is poisoned (keystore2/watchdog/src/lib.rs:303-320); the lookup and the Binder call
can panic too. The callers pass such a failure on (the `…_fail` statements).
Intent: the doc comments of the four callers (utils.rs:185-187, 195-197, 205-209, 217-218: an error
when the permission cannot be verified or the caller lacks it, otherwise silent success); the
test `check_device_attestation_permissions_test` (utils/tests.rs:20-29), which expects the root
cause `Km(CANNOT_ATTEST_IDS)` on denial; `map_binder_status` (error.rs:201-216), which keeps the
exception code of a failed call.
Domain: runs that return; call sites: utils.rs:189, 199, 211, 220. -/
def CheckAndroidPermissionAssumption {Err : Type} (root : Err → ErrRoot)
    (reads : BinderStatusReads) (answer : Str → PermAnswer)
    (check : Str → error.Error → Result (core.result.Result Unit Err)) : Prop :=
  ∀ perm err r, check perm err = ok r →
    match permOutcome reads err (answer perm) with
    | none => r = .Ok ()
    | some c => ∃ e, r = .Err e ∧ root e = c

/-- Unproved assumption about keystore2 code: `check_android_permission` (record
`ks2-ext-utils-check-android-permission`), the contract `CheckAndroidPermissionAssumption` at the
opaque function.
Intent: utils.rs:185-187, 195-197, 205-209, 217-218; utils/tests.rs:20-29.
Domain: runs that return; call sites: utils.rs:189, 199, 211, 220. -/
def CheckAndroidPermissionContract (root : anyhow.Error → ErrRoot) (reads : BinderStatusReads)
    (answer : Str → PermAnswer) : Prop :=
  MapBinderStatusContract reads ∧
    CheckAndroidPermissionAssumption root reads answer utils.check_android_permission

/-! ## Iterator adapters

The sources of both adapters are the iterator of a `Vec`. `IteratorVecIntoIter` and its `next`
are defined, so the assumptions use them directly. -/

/-- Assumption about an external function, over `Iterator::map` (`mapDefault`) on the iterator
of a `Vec`: the call does not panic, and the adapter it returns reads from the given iterator
and holds the given closure state.
Domain: the `Vec` iterator as source, every closure; call sites: all translated uses (not
restricted). -/
def MapDefaultAssumption {A F : Type}
    (src : map.Map (into_iter.IntoIter A) F → into_iter.IntoIter A)
    (fn : map.Map (into_iter.IntoIter A) F → F)
    (mapDefault : into_iter.IntoIter A → F →
      Result (map.Map (into_iter.IntoIter A) F)) : Prop :=
  ∀ it f, ∃ m, mapDefault it f = ok m ∧ src m = it ∧ fn m = f

/-- Assumption about an external function, over `Map::next` (`next`) with the closure `call`:
one step of the adapter takes the next element `x` of the source and returns the closure result
on it, with the new source and the new closure state; if the closure fails, the step fails with
the same error; at the end of the source it returns `None` and keeps the exhausted source and the
closure, so a later step returns `None` again (the adapter over a `Vec` iterator is fused).
Source: `core/src/iter/adapters/map.rs`, `Map::next` (`self.iter.next().map(&mut self.f)`).
Domain: the `Vec` iterator as source, every closure; call sites: all translated uses (not
restricted). -/
def MapNextAssumption {A B F : Type}
    (src : map.Map (into_iter.IntoIter A) F → into_iter.IntoIter A)
    (fn : map.Map (into_iter.IntoIter A) F → F)
    (call : F → A → Result (B × F))
    (next : map.Map (into_iter.IntoIter A) F →
      Result (Option B × map.Map (into_iter.IntoIter A) F)) : Prop :=
  ∀ m i', (∀ x, into_iter.IteratorIntoIter.next (src m) = ok (some x, i') →
      ∀ y f', call (fn m) x = ok (y, f') →
        ∃ m', next m = ok (some y, m') ∧ src m' = i' ∧ fn m' = f') ∧
    (∀ x err, into_iter.IteratorIntoIter.next (src m) = ok (some x, i') →
      call (fn m) x = fail err → next m = fail err) ∧
    (into_iter.IteratorIntoIter.next (src m) = ok (none, i') →
      ∃ m', next m = ok (none, m') ∧ src m' = i' ∧ fn m' = fn m)

/-- Closed instance of `MapDefaultAssumption` at the extracted `Iterator::map`. Record id
`ks2-ext-core-iter-traits-iterator-iterator-map-default`. Source:
`core/src/iter/traits/iterator.rs`, `Iterator::map` (`Map::new(self, f)`, which stores the iterator
and the closure).
Domain: the `Vec` iterator as source, every closure; call sites: all translated uses (not
restricted). -/
def MapDefaultSpec {A B F : Type} (fnInst : FnMut F A B)
    (src : map.Map (into_iter.IntoIter A) F → into_iter.IntoIter A)
    (fn : map.Map (into_iter.IntoIter A) F → F) : Prop :=
  MapDefaultAssumption src fn (Iterator.map.default (IteratorVecIntoIter A) fnInst)

/-- Closed instance of `MapNextAssumption` at the extracted `Map::next`. Record id
`ks2-ext-core-iter-adapters-map-map-insts-coreitertraitsiteratoriterator-next`. Source:
`core/src/iter/adapters/map.rs`, `Map::next`.
Domain: the `Vec` iterator as source, every closure; call sites: all translated uses (not
restricted). -/
def MapNextSpec {A B F : Type} (fnInst : FnMut F A B)
    (src : map.Map (into_iter.IntoIter A) F → into_iter.IntoIter A)
    (fn : map.Map (into_iter.IntoIter A) F → F) : Prop :=
  MapNextAssumption src fn fnInst.call_mut (mapNext (IteratorVecIntoIter A) fnInst)

/-- The shape of the assumption about an external function, over `Iterator::flat_map`
(`flatMapDefault`) on the iterator of a `Vec`, with an adapter type `M`: the call does not panic,
and the adapter it returns reads from the given iterator, holds the given closure state, has no
inner iterator yet (`front m = none`), and is `valid`. The predicate `valid` is a parameter: it
holds of the states of forward iteration, where no iterator is pending at the back of the adapter
(the library adapter also has a back iterator, which only `next_back` fills).
Domain: the closed instance `FlatMapDefaultSpec`; call sites: utils.rs:250. -/
def FlatMapDefaultAssumption {A U F M : Type}
    (src : M → into_iter.IntoIter A) (fn : M → F) (front : M → Option U) (valid : M → Prop)
    (flatMapDefault : into_iter.IntoIter A → F → Result M) : Prop :=
  ∀ it f, ∃ m, flatMapDefault it f = ok m ∧ src m = it ∧ fn m = f ∧ front m = none ∧ valid m

/-- The shape of the assumption about an external function, over `FlatMap::next` (`next`) with the
outer closure `call` and the `next` of the inner iterator (`innerNext`). While the adapter has an
inner iterator `j` (`front m = some j`), a step returns the next item of `j`; when `j` is
exhausted and the drop of its resulting state returns, the adapter goes on as if it had no inner
iterator. While it has none, it takes the next element of the source and calls the closure, which
gives the new inner iterator; at the end of the source it returns `None`, with no inner iterator
and the exhausted source, in a `valid` state, so a later step returns `None` again (the adapter
over a `Vec` iterator is fused). A failure of the inner `next` or of the closure is the failure of
the step. Everything is said only for `valid` states: a step from a `valid` state that does not end
the iteration leads to `valid` states. Source: `core/src/iter/adapters/flatten.rs`,
`FlattenCompat::next` (the general implementation; the specialisation for inner iterators of at
most one item does not apply to the closed instance).
Domain: the closed instance `FlatMapNextSpec`; call sites: utils.rs:257. -/
def FlatMapNextAssumption {A U F B M : Type}
    (src : M → into_iter.IntoIter A)
    (fn : M → F)
    (front : M → Option U)
    (valid : M → Prop)
    (dropsInner : U → Prop)
    (call : F → A → Result (U × F)) (innerNext : U → Result (Option B × U))
    (next : M →
      Result (Option B × M)) : Prop :=
  ∀ m, valid m →
    (∀ j, front m = some j → ∀ y j', innerNext j = ok (some y, j') →
      ∃ m', next m = ok (some y, m') ∧ src m' = src m ∧ fn m' = fn m ∧ front m' = some j' ∧
        valid m') ∧
    (∀ j, front m = some j → ∀ j', innerNext j = ok (none, j') → dropsInner j' →
      ∃ m', src m' = src m ∧ fn m' = fn m ∧ front m' = none ∧ valid m' ∧ next m = next m') ∧
    (∀ j err, front m = some j → innerNext j = fail err → next m = fail err) ∧
    (front m = none → ∀ i', into_iter.IteratorIntoIter.next (src m) = ok (none, i') →
      ∃ m', next m = ok (none, m') ∧ src m' = i' ∧ fn m' = fn m ∧ front m' = none ∧ valid m') ∧
    (front m = none → ∀ x i' err, into_iter.IteratorIntoIter.next (src m) = ok (some x, i') →
      call (fn m) x = fail err → next m = fail err) ∧
    (front m = none → ∀ x i', into_iter.IteratorIntoIter.next (src m) = ok (some x, i') →
      ∀ u f', call (fn m) x = ok (u, f') →
        ∃ m', src m' = i' ∧ fn m' = f' ∧ front m' = some u ∧ valid m' ∧ next m = next m')

section KeyCharacteristics
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open utils.key_characteristics_to_internal
open closure.closure.Insts renaming CoreOpsFunctionFnMutTupleKeyParameterKeyParameter → kcInnerFnMut
open closure.Insts renaming
  CoreOpsFunctionFnMutTupleKeyCharacteristicsMapIntoIterKeyParameterGlobalclosure → kcOuterFnMut
open core.iter.adapters.map.Map.Insts renaming CoreIterTraitsIteratorIterator → mapIterInst

/-- The inner iterator of `key_characteristics_to_internal`: the `map` of the closure that makes a
`KeyParameter` with the captured security level, over the `Vec` iterator of the authorizations of
one entry (utils.rs:252-255). -/
abbrev KcInner : Type :=
  map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure

/-- The adapter of `key_characteristics_to_internal`: `flat_map` over the `Vec` iterator of the
entries with the closure of utils.rs:250-256. -/
abbrev KcFlatMap : Type :=
  flatten.FlatMap (into_iter.IntoIter KeyCharacteristics.KeyCharacteristics) KcInner closure
    key_parameter.KeyParameter KcInner

/-- The `Iterator` instance of the inner iterator `KcInner`. -/
noncomputable abbrev kcInnerIter : Iterator KcInner key_parameter.KeyParameter :=
  mapIterInst (IteratorVecIntoIter KeyParameter.KeyParameter) kcInnerFnMut

/-- Assumption about an external function: `Iterator::flat_map` (record
`ks2-ext-core-iter-traits-iterator-iterator-flat-map-default`) at the call of
`key_characteristics_to_internal`: `FlatMapDefaultAssumption` at the extracted symbol, with the
`Vec` iterator of the entries as source, the closure of utils.rs:250-256 and the inner iterator
`KcInner`. Source: `core/src/iter/traits/iterator.rs`, `Iterator::flat_map`
(`FlatMap::new(self, f)`), and `core/src/iter/adapters/flatten.rs`.
Domain: that call; call sites: utils.rs:250. -/
def FlatMapDefaultSpec (src : KcFlatMap → into_iter.IntoIter KeyCharacteristics.KeyCharacteristics)
    (fn : KcFlatMap → closure) (front : KcFlatMap → Option KcInner) (valid : KcFlatMap → Prop) :
    Prop :=
  FlatMapDefaultAssumption src fn front valid
    (Iterator.flat_map.default (IteratorVecIntoIter KeyCharacteristics.KeyCharacteristics)
      (IntoIterator.Blanket kcInnerIter) kcOuterFnMut)

/-- Assumption about an external function: `FlatMap::next` (record
`ks2-ext-core-iter-adapters-flatten-flatmap-insts-coreitertraitsiteratoriterator-next`) at the
adapter of `key_characteristics_to_internal`: `FlatMapNextAssumption` at the extracted symbol, with
the outer closure of utils.rs:250-256 and the `next` of `KcInner`. The inner iterator is a `map`
over a `Vec` iterator, which is not an iterator of at most one item, so `FlatMap::next` runs the
general `FlattenCompat::next`. Dropping an exhausted inner iterator frees the buffer of the vector
and drops the closure, which captures a `SecurityLevel` (`Copy`): no code that can panic. The
`next` calls are made by the `collect` that ends the chain.
Domain: that adapter, in states that are `valid`; call sites: utils.rs:257. -/
def FlatMapNextSpec (src : KcFlatMap → into_iter.IntoIter KeyCharacteristics.KeyCharacteristics)
    (fn : KcFlatMap → closure) (front : KcFlatMap → Option KcInner) (valid : KcFlatMap → Prop) :
    Prop :=
  FlatMapNextAssumption src fn front valid (fun _ => True) kcOuterFnMut.call_mut kcInnerIter.next
    (flatMapNext (IteratorVecIntoIter KeyCharacteristics.KeyCharacteristics)
      (IntoIterator.Blanket kcInnerIter) kcOuterFnMut)

end KeyCharacteristics

/-! ## AES-GCM encryption -/

/-- The shape of an assumption about an external function, over `enc` with the signature of
`keystore2_crypto::aes_gcm_encrypt` and the observation `ivGen` of the random number generation:
`ivGen m k` is `true` when `randomBytes` filled the IV in the call `enc m k` (one read per call,
idealisation I3). When the call returns `r`: if the IV could not be generated, `r` is the error
`RandomNumberGenerationFailed`, whatever the key; if it was generated and the key has neither 16
nor 32 bytes, `r` is the error `InvalidKeyLength`. So an `Ok` result comes from a generated IV and
a key of 16 or 32 bytes. Nothing more is said about a call with such a key: the encryption itself
can still fail (`EncryptionFailed`). A run that does not return is not stated.
Domain: runs that return; every plaintext and key; call sites: utils.rs:709 (through
`AesGcmEncryptKeySpec`). -/
def AesGcmEncryptKeyAssumption (ivGen : Slice Std.U8 → Slice Std.U8 → Bool)
    (enc : Slice Std.U8 → Slice Std.U8 → Result (core.result.Result
      (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8)
      keystore2_crypto.error.Error)) : Prop :=
  ∀ m k r, enc m k = ok r →
    (ivGen m k = false → r = .Err .RandomNumberGenerationFailed) ∧
    (ivGen m k = true → k.length ≠ 16 → k.length ≠ 32 → r = .Err .InvalidKeyLength)

/-- Assumption about an external function: `keystore2_crypto::aes_gcm_encrypt` (its externals record
is the one that `EcCrypto.AesGcmEncryptSpec` cites), the key-size cases. It is
`AesGcmEncryptKeyAssumption` at the extracted symbol. Source: keystore2/src/crypto/lib.rs:147-160
(the IV is filled by `randomBytes` first, then a key of other than `AES_128_KEY_LENGTH` (16) or
`AES_256_KEY_LENGTH` (32) bytes is rejected, crypto/lib.rs:37-39). The lengths of a returned
result are `EcCrypto.AesGcmEncryptSpec`.
Intent: the doc comment crypto/lib.rs:143-146 (128- and 256-bit keys) and of `AesGcm::encrypt`
(utils.rs:691-693: AES128 or AES256).
Domain: runs that return; every plaintext and key; call sites: utils.rs:709. -/
def AesGcmEncryptKeySpec (ivGen : Slice Std.U8 → Slice Std.U8 → Bool) : Prop :=
  AesGcmEncryptKeyAssumption ivGen keystore2_crypto.aes_gcm_encrypt

/-! ## Constants of the APC interface

`compat_2_response_code` and `ui_opts_2_compat` (utils.rs:526-546) return or test constants of the
AIDL interface `android.security.apc`, which the translation declares as `Result` values. The
generated stand-in defines each one as a fixed number; the assumptions below give it. The codes
`OPERATION_PENDING`, `IGNORED` and `SYSTEM_ERROR` are `ExternalsMore.ApcResponseCodesSpec`. -/

section ApcConstants
open android_security_apc.aidl.android.security.apc

/-- Assumption about three external constants of the APC `ResponseCode` (records
`ks2-ext-android-security-apc-aidl-android-security-apc-responsecode-responsecode-ok`,
`ks2-ext-android-security-apc-aidl-android-security-apc-responsecode-responsecode-cancelled`,
`ks2-ext-android-security-apc-aidl-android-security-apc-responsecode-responsecode-aborted`): `OK` is
0, `CANCELLED` is 1 and `ABORTED` is 2. Each is `ExternalsMore.AidlConstAssumption` at the extracted
constant. Source: keystore2/aidl/android/security/apc/ResponseCode.aidl:29, 33, 39 and the stand-in
fvs-harness/aidl/android_security_apc/src/lib.rs:70-72.
Domain: the three constants; call sites: all translated uses (not restricted). -/
def ApcCompatCodesSpec : Prop :=
  ExternalsMore.AidlConstAssumption ResponseCode.ResponseCode.OK 0#i32 ∧
    ExternalsMore.AidlConstAssumption ResponseCode.ResponseCode.CANCELLED 1#i32 ∧
    ExternalsMore.AidlConstAssumption ResponseCode.ResponseCode.ABORTED 2#i32

/-- Assumption about two external constants of the APC AIDL interface `IProtectedConfirmation`:
`FLAG_UI_OPTION_INVERTED` is 1 and `FLAG_UI_OPTION_MAGNIFIED` is 2. Each is
`ExternalsMore.AidlConstAssumption` at the extracted constant. Source:
keystore2/aidl/android/security/apc/IProtectedConfirmation.aidl:28, 33 and the stand-in
fvs-harness/aidl/android_security_apc/src/lib.rs:37-38.
Domain: the two constants; call sites: all translated uses (not restricted). -/
def UiOptionFlagsSpec : Prop :=
  ExternalsMore.AidlConstAssumption IProtectedConfirmation.FLAG_UI_OPTION_INVERTED 1#i32 ∧
    ExternalsMore.AidlConstAssumption IProtectedConfirmation.FLAG_UI_OPTION_MAGNIFIED 2#i32

/-- Current-thread state shared by `utils::getpriority` and `utils::setpriority`
(utils.rs:824-866): the calling thread's nice value (in Linux's `[-20, 19]` range) and
thread-local `errno`. -/
structure ThreadPrioState where
  /-- Calling thread's scheduling nice value (in Linux's `[-20, 19]` range). -/
  nice : Int
  /-- Calling thread's thread-local `errno` value. -/
  errno : Std.I32
deriving DecidableEq

/-- Linux nice-value range `[-20, 19]` for `getpriority(2)` and `setpriority(2)`. -/
def ValidNice (n : Int) : Prop :=
  -20 ≤ n ∧ n ≤ 19

/-- Clamp a requested niceness to Linux's `setpriority(2)` range `[-20, 19]`. -/
def clampNice (p : Int) : Int :=
  max (-20) (min 19 p)

/-- No other thread or process changed this thread's nice value between states `a` and `b`. -/
def EnvNiceUnchanged (a b : ThreadPrioState) : Prop :=
  b.nice = a.nice

/-- Ordered current-thread libc effects for `utils::getpriority` (utils.rs:837-850):
1. the thread nice value at wrapper entry is in Linux's `[-20, 19]` range (`ValidNice s0.nice`);
2. `errno_clear` zeroes `errno` and writes no nice value (`s0 → s1`). Another thread or process
   may change this thread's nice value between entry and the libc call (utils.rs:871-872), so
   `s1.nice` is the value at the libc call, also in `[-20, 19]`, and can differ from `s0.nice`;
   `EnvNiceUnchanged s0 s1` states that no such change happened;
3. `libc::getpriority(PRIO_PROCESS, 0)` runs on `s1`, leaving `nice` unchanged
   (`s2.nice = s1.nice`), and either succeeds (`s2.errno = 0`, `r.val = s1.nice`, admitting
   `r = -1`) or fails (`s2.errno ≠ 0`, `r = -1`);
4. `errno_read` reads `e = s2.errno` after step 3 (`errno` is thread-local, so no other actor
   changes it). -/
structure GetpriorityTrace (s0 s1 s2 : ThreadPrioState) (r e : Std.I32) : Prop where
  valid_nice : ValidNice s0.nice
  valid_libc_nice : ValidNice s1.nice
  clear_errno : s1.errno = 0#i32
  libc_nice : s2.nice = s1.nice
  libc_outcome :
    (s2.errno = 0#i32 ∧ r.val = s1.nice) ∨
    (s2.errno ≠ 0#i32 ∧ r = (-1)#i32)
  read_after_libc : e = s2.errno

/-- Ordered current-thread libc effects for `utils::setpriority prio` (utils.rs:856-866):
1. the thread nice value at wrapper entry is in Linux's `[-20, 19]` range (`ValidNice s0.nice`);
2. `errno_clear` zeroes `errno` and writes no nice value (`s0 → s1`). Another thread or process
   may change this thread's nice value between entry and the libc call (utils.rs:871-872), so
   `s1.nice` is the value at the libc call, also in `[-20, 19]`, and can differ from `s0.nice`;
   `EnvNiceUnchanged s0 s1` states that no such change happened;
3. `libc::setpriority(PRIO_PROCESS, 0, prio)` runs on `s1`:
   * on success (`r = 0`), raising priority (`clampNice prio.val < s1.nice`) requires `canRaise`,
     `s2.nice = clampNice prio.val`, and `s2.errno = 0`;
   * on failure (`r = -1`), the call writes no nice value (`s2.nice = s1.nice`) and
     `s2.errno ≠ 0`. -/
structure SetpriorityTrace (s0 s1 s2 : ThreadPrioState) (prio r : Std.I32)
    (canRaise : Int → Int → Prop) : Prop where
  valid_nice : ValidNice s0.nice
  valid_libc_nice : ValidNice s1.nice
  clear_errno : s1.errno = 0#i32
  libc_outcome :
    (r = 0#i32 ∧ (clampNice prio.val < s1.nice → canRaise s1.nice (clampNice prio.val)) ∧
      s2.nice = clampNice prio.val ∧ s2.errno = 0#i32) ∨
    (r = (-1)#i32 ∧ s2.nice = s1.nice ∧ s2.errno ≠ 0#i32)

/-- No-interference corollary of `GetpriorityTrace` on success: when no other actor changes the
nice value between entry `s0` and the libc call `s1`, the returned value and the post-call nice
value equal `s0.nice`. -/
theorem GetpriorityTrace.nice_eq_entry_of_no_env {s0 s1 s2 : ThreadPrioState} {r : Std.I32}
    (ht : GetpriorityTrace s0 s1 s2 r 0#i32) (hnoenv : EnvNiceUnchanged s0 s1) :
    r.val = s0.nice ∧ s2.nice = s0.nice := by
  have hq : s1.nice = s0.nice := hnoenv
  rcases ht.libc_outcome with ⟨_, hr⟩ | ⟨hne, _⟩
  · exact ⟨hr.trans hq, ht.libc_nice.trans hq⟩
  · exact absurd ht.read_after_libc.symm hne

/-- No-interference corollary of `SetpriorityTrace` on failure: when no other actor changes the
nice value between entry `s0` and the libc call `s1`, the post-call nice value equals
`s0.nice`. -/
theorem SetpriorityTrace.fail_nice_eq_entry_of_no_env {s0 s1 s2 : ThreadPrioState}
    {prio : Std.I32} {canRaise : Int → Int → Prop}
    (ht : SetpriorityTrace s0 s1 s2 prio (-1)#i32 canRaise) (hnoenv : EnvNiceUnchanged s0 s1) :
    s2.nice = s0.nice := by
  have hq : s1.nice = s0.nice := hnoenv
  rcases ht.libc_outcome with ⟨h0, _⟩ | ⟨_, hnice, _⟩
  · exact absurd h0 (by decide)
  · exact hnice.trans hq

/-- Sequential composition of a successful `setpriority` trace followed by a successful
`getpriority` trace starting from the `setpriority` post-state `s2` on the same `ThreadPrioState`
carrier, when no other actor changes the nice value between `s2` and the `getpriority` libc call
`g1` (`EnvNiceUnchanged s2 g1`): the subsequent `getpriority` returns `clampNice prio.val` within
`[-20, 19]`.
This composes traces, not two closed `utils.getpriority` calls in one interpretation:
`utils.getpriority` is a nullary constant of the translation, so two returning closed calls with
different results (one before and one after a `setpriority`) cannot both occur in one Lean
interpretation (idealisation I3; see `GetprioritySpec`). -/
theorem SetpriorityTrace.then_getpriority {s0 s1 s2 g1 g2 : ThreadPrioState}
    {prio r : Std.I32} {canRaise : Int → Int → Prop}
    (hset : SetpriorityTrace s0 s1 s2 prio 0#i32 canRaise)
    (hget : GetpriorityTrace s2 g1 g2 r 0#i32)
    (hnoenv : EnvNiceUnchanged s2 g1) :
    ValidNice r.val ∧ r.val = clampNice prio.val := by
  have hs2 : s2.nice = clampNice prio.val := by
    rcases hset.libc_outcome with ⟨_, _, hnice, _⟩ | ⟨hneg, _, _⟩
    · exact hnice
    · exact absurd hneg (by decide)
  have hr : r.val = g1.nice := by
    rcases hget.libc_outcome with ⟨_, hrv⟩ | ⟨hne, _⟩
    · exact hrv
    · exact absurd hget.read_after_libc.symm hne
  have hq : g1.nice = s2.nice := hnoenv
  have hval : r.val = clampNice prio.val := by
    rw [hr, hq, hs2]
  exact ⟨by rw [hval]; unfold ValidNice clampNice; omega, hval⟩

/-- Open single-call assumption for `utils::getpriority` (utils.rs:837-850, Linux
`getpriority(2)`): for one call, it ties the operations `clearFn` (`utils::errno_clear`),
`prioConst` (`libc::PRIO_PROCESS`), `getFn` (`libc::getpriority`) and `readFn`
(`utils::errno_read`) to `GetpriorityTrace s0 s1 s2 r e`, which separates a change of the nice
value by another actor before the libc call (`s1.nice ≠ s0.nice`) from the value that the libc
call reads. The operations are parameters, so separate calls can be described with separate
functions. The closed `GetprioritySpec` fixes these parameters to the extracted symbols.
Domain: Linux/Android calling-thread calls in `utils::getpriority` (utils.rs:837-850) with nice
values in `[-20, 19]`, where another thread or process may change this thread's nice value
between wrapper entry and the libc call (`s0` to `s1`, utils.rs:871-872) and thread-local `errno`
changes only by this thread; call sites: all translated uses (not restricted). -/
def GetpriorityAssumption (s0 s1 s2 : ThreadPrioState)
    (clearFn : Result Unit) (prioConst : Result Std.U32)
    (getFn : Std.U32 → Std.U32 → Result Std.I32)
    (readFn : Result Std.I32) : Prop :=
  ∀ p r e, clearFn = ok () → prioConst = ok p → getFn p 0#u32 = ok r → readFn = ok e →
    p = 0#u32 ∧ GetpriorityTrace s0 s1 s2 r e

/-- Closed instance of `GetpriorityAssumption` at the extracted `utils` and `libc` symbols
(records `ks2-ext-utils-errno-clear`, `ks2-ext-utils-errno-read`,
`ks2-ext-libc-unix-linux-like-linux-gnu-prio-process`,
`ks2-ext-libc-unix-linux-like-linux-gnu-getpriority`).
Single-call closed assumption: it describes one returning call of `utils::getpriority` at the
extracted symbols, with the thread's nice value and `errno` outside that call as ambient state
(idealisation I9). `utils.getpriority` and `utils.errno_read : Result Std.I32` are nullary
constants of the translation (Extraction/Keystore2.lean:51835,51839; idealisation I3): in one Lean
interpretation every call of `utils.getpriority` has the same value, so two closed
`GetprioritySpec` instances in one interpretation describe one observation. A second `getpriority`
in a history (for example after a `setpriority`) is stated over traces
(`SetpriorityTrace.then_getpriority`) or over `GetpriorityAssumption` with separate functions.
`SetprioritySpec` does not mention `utils.errno_read`, so a successful closed `getpriority`
(`utils.errno_read = ok 0#i32`) and a failing closed `setpriority` (`s2.errno ≠ 0`), as on the
failing path of `self_renice` (utils.rs:873-879, opaque in the translation), hold together in one
interpretation (witness `WitnessB7.thread_priority_shared_read_satisfiable`).
Domain: Linux/Android calling-thread calls in `utils::getpriority` (utils.rs:837-850) with nice
values in `[-20, 19]`, where another thread or process may change this thread's nice value
between wrapper entry and the libc call (`s0` to `s1`, utils.rs:871-872) and thread-local `errno`
changes only by this thread; call sites: all translated uses (not restricted). -/
def GetprioritySpec (s0 s1 s2 : ThreadPrioState) : Prop :=
  GetpriorityAssumption s0 s1 s2 utils.errno_clear
    libc.unix.linux_like.linux.gnu.PRIO_PROCESS
    libc.unix.linux_like.linux.gnu.getpriority
    utils.errno_read

/-- Open single-call assumption for `utils::setpriority` (utils.rs:856-866, Linux
`setpriority(2)`): for one call, it ties the operations `clearFn` (`utils::errno_clear`),
`prioConst` (`libc::PRIO_PROCESS`) and `setFn` (`libc::setpriority`) to
`SetpriorityTrace s0 s1 s2 prio r canRaise`; the trace separates a change of the nice value by
another actor before the libc call (`s1.nice ≠ s0.nice`) from the write of the libc call itself
(`s1 → s2`). On the failure path (`r ≠ 0`) the wrapper then reads
`errno` (`utils::errno_read`, utils.rs:863). The read value reaches only the `warn!` text, which the
model does not specify (idealisations I6, I10), and the Rust wrapper returns `()` whatever the
value, so the contract does not bind `errno_read`. The post-state `s2` can start a subsequent
`GetpriorityTrace s2 g1 g2` (`SetpriorityTrace.then_getpriority` on success, when no other actor
changes the nice value in between, `EnvNiceUnchanged s2 g1`). The closed
`SetprioritySpec` fixes these parameters to the extracted symbols.
Domain: Linux/Android calling-thread calls in `utils::setpriority` (utils.rs:856-866) with nice
values in `[-20, 19]`, where another thread or process may change this thread's nice value
between wrapper entry and the libc call (`s0` to `s1`, utils.rs:871-872) and thread-local `errno`
changes only by this thread; call sites: all translated uses (not restricted). -/
def SetpriorityAssumption (s0 s1 s2 : ThreadPrioState) (prio : Std.I32)
    (canRaise : Int → Int → Prop)
    (clearFn : Result Unit) (prioConst : Result Std.U32)
    (setFn : Std.U32 → Std.U32 → Std.I32 → Result Std.I32) : Prop :=
  ∀ p r, clearFn = ok () → prioConst = ok p → setFn p 0#u32 prio = ok r →
    p = 0#u32 ∧ SetpriorityTrace s0 s1 s2 prio r canRaise

/-- Closed instance of `SetpriorityAssumption` at the extracted `utils` and `libc` symbols
(records `ks2-ext-utils-errno-clear`, `ks2-ext-libc-unix-linux-like-linux-gnu-prio-process`,
`ks2-ext-libc-unix-linux-like-linux-gnu-setpriority`).
Single-call closed contract: it describes one returning call of `utils::setpriority` at the
extracted symbols (idealisation I3), with the thread's nice value and `errno` outside that call as
ambient state (idealisation I9). It does not mention `utils.errno_read`, so it places no constraint
on the value that `getpriority` reads: a successful closed `getpriority`
(`utils.errno_read = ok 0#i32`) and a failing closed `setpriority` (`s2.errno ≠ 0`), as on the
failing path of `self_renice` (utils.rs:873-879, opaque in the translation), hold together in one
interpretation (witness `WitnessB7.thread_priority_shared_read_satisfiable`). A `getpriority` after
a `setpriority` is composed at the trace level (`SetpriorityTrace.then_getpriority`).
Domain: Linux/Android calling-thread calls in `utils::setpriority` (utils.rs:856-866) with nice
values in `[-20, 19]`, where another thread or process may change this thread's nice value
between wrapper entry and the libc call (`s0` to `s1`, utils.rs:871-872) and thread-local `errno`
changes only by this thread; call sites: all translated uses (not restricted). -/
def SetprioritySpec (s0 s1 s2 : ThreadPrioState) (prio : Std.I32)
    (canRaise : Int → Int → Prop) : Prop :=
  SetpriorityAssumption s0 s1 s2 prio canRaise utils.errno_clear
    libc.unix.linux_like.linux.gnu.PRIO_PROCESS
    libc.unix.linux_like.linux.gnu.setpriority

end ApcConstants

end Keystore2Verify.Utils
