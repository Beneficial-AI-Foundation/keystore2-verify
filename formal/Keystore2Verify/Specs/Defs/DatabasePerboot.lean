import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore

/-!
# Definitions for the statements about `database/perboot.rs`

The per-boot database keeps its auth tokens in a `HashSet` behind a `RwLock`. The translation
leaves both opaque, so the statements only follow the values that the opaque calls return. This
file holds the assumption about the equality of two authenticator types, and an abbreviation of
the shared assumption about the clone of an auth token. Nothing here is an axiom.
-/

namespace Keystore2Verify.DatabasePerboot
open Aeneas Aeneas.Std Result keystore2
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open HardwareAuthenticatorType.HardwareAuthenticatorType.Insts
open CoreCmpPartialEqHardwareAuthenticatorType renaming eq → hatyEq
open HardwareAuthToken.HardwareAuthToken.Insts.CoreCloneClone renaming clone → hatClone
open database.perboot

/-- Assumption about an external function, over the function `eq`: `eq a b` never panics, and it
returns `true` exactly when `a = b`.
Domain: every pair of authenticator types; call sites: all translated uses (not restricted). -/
def HardwareAuthenticatorTypeEqAssumption
    (eq : HardwareAuthenticatorType.HardwareAuthenticatorType →
      HardwareAuthenticatorType.HardwareAuthenticatorType → Result Bool) : Prop :=
  ∀ a b, ∃ r, eq a b = ok r ∧ (r = true ↔ a = b)

/-- Assumption about an external function: the equality of two `HardwareAuthenticatorType`
values (register record
`ks2-ext-android-hardware-security-keymint-aidl-android-hardware-security-keymint-hardwareauthenticatortype-hardwareauthenticatortype-insts-corecmppartialeqhardwareauthenticatortype-eq`).
It is `HardwareAuthenticatorTypeEqAssumption` at the extracted symbol. Source: the AIDL stand-in
derives `PartialEq` for this enum (`declare_binder_enum!`, fvs-harness/binder/src/lib.rs:471: the
equality of the backing `i32`).
Domain: every pair of authenticator types; call sites: all translated uses (not restricted). -/
def HardwareAuthenticatorTypeEqSpec : Prop :=
  HardwareAuthenticatorTypeEqAssumption hatyEq

/-- Assumption about an external function, over the function `clone`: `clone t` never panics and
returns a value equal to `t`. Idealisation: allocation never fails (the clone copies the `mac`
vector of the token).
Domain: every token; call sites: all translated uses (not restricted). -/
def HardwareAuthTokenCloneAssumption
    (clone : HardwareAuthToken.HardwareAuthToken →
      Result HardwareAuthToken.HardwareAuthToken) : Prop :=
  ∀ t, clone t = ok t

/-- The clone of a `HardwareAuthToken` never panics and returns an equal token: the shared
assumption about this external function, `ExternalsMore.HardwareAuthTokenCloneSpec`. Idealisation:
allocation never fails (the clone copies the `mac` vector of the token).
Domain: every token; call sites: all translated uses (not restricted). -/
abbrev HardwareAuthTokenCloneSpec : Prop := ExternalsMore.HardwareAuthTokenCloneSpec

/-- The number of a secure user id as a signed 64 bit integer. -/
abbrev idNum (x : utils.SecureUserId) : Int := (x : Std.I64).val

/-- The `AuthTokenId` that `from_auth_token` builds from a token: the user id, the authenticator
id and the authenticator type. -/
def idOf (t : HardwareAuthToken.HardwareAuthToken) : AuthTokenId :=
  { user_id := t.userId, auth_id := t.authenticatorId, authenticator_type := t.authenticatorType }

/-! ## The lock around the token set

The statements observe the set behind a guard of the lock through `held` (the set that the guard
protects now: for a guard that `read` or `write` just returned, the set at acquisition) and the
entries of a set through `elems` (each stored entry once; the element type compares only the token
id fields, database/perboot.rs:45-63). The translation discards the guard after `replace`
(a dropped write), so no statement says what a later guard holds. -/

/-- The set type of the field `auth_tokens`. -/
abbrev TokenSet : Type :=
  std.collections.hash.set.HashSet AuthTokenEntryWrap std.hash.random.RandomState
    alloc.alloc.Global

/-- Assumption about an external function: `DerefMut` of `RwLockWriteGuard` (record
`ks2-ext-std-sync-poison-rwlock-rwlockwriteguard-insts-coreopsderefderefmut-deref-mut`) at the
token set, with the observation `held` of the set behind a guard now (after a write, the guard
that `back` gives holds the written set). It is `ExternalsMore.DerefMutAssumption` at the
extracted symbol. Source: `std/src/sync/poison/rwlock.rs`, `DerefMut for RwLockWriteGuard` (a reference to
the protected value, with no check).
Domain: every write guard of the token set; call sites: all translated uses (not restricted). -/
def TokenSetWriteDerefMutSpec
    (held : std.sync.poison.rwlock.RwLockWriteGuard TokenSet → TokenSet) : Prop :=
  ExternalsMore.DerefMutAssumption held
    (std.sync.poison.rwlock.RwLockWriteGuard.Insts.CoreOpsDerefDerefMut.deref_mut (T := TokenSet))

/-- Assumption about an external function: `Deref` of `RwLockReadGuard` (record
`ks2-ext-std-sync-poison-rwlock-rwlockreadguard-insts-coreopsderefderef-deref`) at the token set,
with the observation `held`. It is `ExternalsMore.DerefAssumption` at the extracted symbol.
Source: `std/src/sync/poison/rwlock.rs`, `Deref for RwLockReadGuard`.
Domain: every read guard of the token set; call sites: all translated uses (not restricted). -/
def TokenSetReadDerefSpec
    (held : std.sync.poison.rwlock.RwLockReadGuard TokenSet → TokenSet) : Prop :=
  ExternalsMore.DerefAssumption held
    (std.sync.poison.rwlock.RwLockReadGuard.Insts.CoreOpsDerefDeref.deref (T := TokenSet))

/-- Assumption about an external function: `HashSet::len` (record
`ks2-ext-std-collections-hash-set-hashset-len`) at the token set, with the observation `elems`. It
is `ExternalsMore.HashSetLenAssumption` at the extracted symbol. Source:
`std/src/collections/hash/set.rs`, `HashSet::len` (the number of elements of the table).
Domain: token sets; call sites: database/perboot.rs:101 (`auth_tokens_len`). -/
def TokenSetLenSpec (elems : TokenSet → List AuthTokenEntryWrap) : Prop :=
  ExternalsMore.HashSetLenAssumption elems
    (std.collections.hash.set.HashSet.len (T := AuthTokenEntryWrap)
      (S := std.hash.random.RandomState) (A := alloc.alloc.Global))

/-- The old value at this token ID is returned. The replacement set holds this entry at its ID
and keeps the value of every other ID.
Domain: an ID-indexed view of the token set; call sites: database/perboot.rs:85-87. -/
def TokenReplaceAssumption {S : Type} (view : S → AuthTokenId → Option AuthTokenEntryWrap)
    (replace : S → AuthTokenEntryWrap → Result (Option AuthTokenEntryWrap × S)) : Prop :=
  ∀ s e old next, replace s e = ok (old, next) →
    old = view s (idOf e.auth_token) ∧ view next (idOf e.auth_token) = some e ∧
    ∀ id, id ≠ idOf e.auth_token → view next id = view s id

/-- Source: std/src/collections/hash/set.rs, HashSet::replace. The wrapped token compares and
hashes by user ID, authenticator ID and authenticator type (database/perboot.rs:45-63).
Domain: the per-boot token set and its identity-indexed membership; call sites: database/perboot.rs:86. -/
def TokenReplaceSpec (view : TokenSet → AuthTokenId → Option AuthTokenEntryWrap) : Prop :=
  TokenReplaceAssumption view
    (std.collections.hash.set.HashSet.replace AuthTokenEntryWrap.Insts.CoreCmpEq
      AuthTokenEntryWrap.Insts.CoreHashHash
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher)

end Keystore2Verify.DatabasePerboot
