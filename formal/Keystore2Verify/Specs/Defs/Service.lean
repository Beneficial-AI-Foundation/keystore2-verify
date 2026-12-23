/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Specs.Defs.Permission

/-!
# Definitions for the statements about `service.rs`

The contracts for three keystore2 functions that the translation keeps opaque:
`KeystoreService::get_key_descriptor_for_lookup`, which decides which namespace a listing reads,
and `utils::list_key_entries` and `utils::count_key_entries`, which list and count the entries of
that namespace. Nothing here is an axiom.
-/

namespace Keystore2Verify.Service
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals
open android_system_keystore2.aidl.android.system.keystore2
open Keystore2Verify.Permission (domainApp domainSelinux invalidArgumentError deniedRoot)

/-- Assumption about an external constant: `ResponseCode::INFO_NOT_AVAILABLE` of the
`android_system_keystore2` AIDL enum is 28. It is `ExternalsMore.AidlConstAssumption` at the
extracted symbol. Source: ResponseCode.aidl
(fvs-harness/aidl/android_system_keystore2/src/lib.rs:319).
Domain: the constant; call sites: service.rs:328. -/
def InfoNotAvailableSpec : Prop :=
  ExternalsMore.AidlConstAssumption ResponseCode.ResponseCode.INFO_NOT_AVAILABLE 28#i32

/-! ## The namespace of a listing -/

/-- The descriptor that `get_key_descriptor_for_lookup` starts from (service.rs:275-287), for the
calling uid `uid`: for `Domain::APP` the namespace of the caller (its uid, `as u64 as i64`), for
`Domain::SELINUX` the requested namespace, and none for any other domain (the call is rejected).
The alias and the blob are `None`. -/
def lookupBase (uid : Std.U32) (domain : Domain.Domain) (ns : Std.I64) :
    Option KeyDescriptor.KeyDescriptor :=
  if domain = domainApp then
    some { domain := domain, nspace := UScalar.hcast .I64 uid, «alias» := none, blob := none }
  else if domain = domainSelinux then
    some { domain := domain, nspace := ns, «alias» := none, blob := none }
  else none

/-- The descriptor after the fallback to the `List` permission: the requested namespace replaces
the one of `k` unless it is -1 (service.rs:300-302). -/
def withNamespace (k : KeyDescriptor.KeyDescriptor) (ns : Std.I64) : KeyDescriptor.KeyDescriptor :=
  if ns = (-1)#i64 then k else { k with nspace := ns }

/-- The lookup for `(domain, ns)` accepts and gives `k`, for the calling uid `uid`, the outcome
`getInfo k0` of the `GetInfo` key permission check on the start descriptor `k0`, the outcome
`listPerm` of the `List` keystore permission check, the observation `walks` of the errors whose
cause chain can be walked and the classifier `root`: `k0` exists, and either the `GetInfo` check
passes and `k = k0`, or it fails with a SELinux denial as root cause, the `List` check passes and
`k` is `k0` with the requested namespace (unless it is -1). -/
def LookupResolves {Err : Type} (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit Err)
    (listPerm : core.result.Result Unit Err) (walks : Err → Prop) (root : Err → ErrRoot)
    (domain : Domain.Domain) (ns : Std.I64) (k : KeyDescriptor.KeyDescriptor) : Prop :=
  ∃ k0, lookupBase uid domain ns = some k0 ∧
    (getInfo k0 = .Ok () ∧ k = k0 ∨
      ∃ e, getInfo k0 = .Err e ∧ walks e ∧ root e = deniedRoot ∧ listPerm = .Ok () ∧
        k = withNamespace k0 ns)

/-- The lookup for `(domain, ns)` rejects the call with an error whose root cause is `c`, with
the observations of `LookupResolves`: the domain is neither `APP` nor `SELINUX` and `c` is
`INVALID_ARGUMENT`; or the `GetInfo` check fails with an error that is not a SELinux denial and
`c` is its root cause; or it fails with a SELinux denial, the `List` check fails, and `c` is the
root cause of that failure. -/
def LookupRejects {Err : Type} (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit Err)
    (listPerm : core.result.Result Unit Err) (walks : Err → Prop) (root : Err → ErrRoot)
    (domain : Domain.Domain) (ns : Std.I64) (c : ErrRoot) : Prop :=
  (lookupBase uid domain ns = none ∧ c = ErrRoot.ks invalidArgumentError) ∨
  ∃ k0 e, lookupBase uid domain ns = some k0 ∧ getInfo k0 = .Err e ∧ walks e ∧
    ((root e ≠ deniedRoot ∧ c = root e) ∨
      (root e = deniedRoot ∧ ∃ e2, listPerm = .Err e2 ∧ walks e2 ∧ c = root e2))

/-- Unproved assumption about keystore2 code: `KeystoreService::get_key_descriptor_for_lookup`
(service.rs:270-308), over the calling uid `uid` (`ThreadState::get_calling_uid`), the outcomes
`getInfo k0` of `check_key_permission(KeyPerm::GetInfo, &k0, &None)` and `listPerm` of
`check_keystore_permission(KeystorePerm::List)` in this call (one read each, idealisation I3), the
observation `walks`, the classifier `root` and the function `lookup`. When the permission checks
return:
* when the lookup accepts (`LookupResolves`), it returns `Ok k`: the domain of `k` is the requested
  one; for `APP` the namespace is the caller's uid unless the caller may list other namespaces
  (`List`) and asked for one other than -1; for `SELINUX` it is the requested namespace;
* when it rejects (`LookupRejects`), it returns an error with the root cause `c`: `INVALID_ARGUMENT`
  for a domain other than `APP` and `SELINUX`, the root cause of a failed `GetInfo` check that is
  not a SELinux denial, or that of a failed `List` check after a denial.
A permission error whose cause chain cannot be walked is outside the contract. A run in which a
permission check panics is not stated: `getInfo` and `listPerm` observe checks that return, and
no value of them describes such a run. The `GetInfo` check of a `SELINUX` namespace can panic: it
looks up the namespace in the SELinux key backend (service.rs:294, utils.rs:150-165,
permission.rs:50-52, 369-370), whose lazy initialiser unwraps the error of a failed open of the key
context handle (permission.rs:45-48, keystore2/selinux/src/lib.rs:174-182), a fail-fast on a
misconfigured device (the comment permission.rs:45-46).
Security-relevant: it decides which namespace the listing calls read.
Intent: the comment service.rs:289-293; the tests `keystore2_list_entries_fails_perm_denied`,
`keystore2_list_entries_fails_invalid_arg`, `keystore2_list_entries_batched_fails_perm_denied`,
`keystore2_get_number_of_entries_fails_invalid_arg` and `keystore2_list_entries_success`
(keystore2/tests/list_entries.rs:151, 172, 632, 692, 53, the last at 129-139 for the caller's
uid as namespace).
Domain: permission checks that return, permission errors whose cause chain can be walked;
call sites: service.rs:311, 317, 342. -/
def GetKeyDescriptorForLookupAssumption {Err : Type} (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit Err)
    (listPerm : core.result.Result Unit Err) (walks : Err → Prop) (root : Err → ErrRoot)
    (lookup : service.KeystoreService → Domain.Domain → Std.I64 →
      Result (core.result.Result KeyDescriptor.KeyDescriptor Err)) : Prop :=
  ∀ self domain ns,
    (∀ k, LookupResolves uid getInfo listPerm walks root domain ns k →
      lookup self domain ns = ok (.Ok k)) ∧
    (∀ c, LookupRejects uid getInfo listPerm walks root domain ns c →
      ∃ e, lookup self domain ns = ok (.Err e) ∧ root e = c)

/-- Unproved assumption about keystore2 code: `KeystoreService::get_key_descriptor_for_lookup`
(record `ks2-ext-service-keystoreservice-get-key-descriptor-for-lookup`), the contract
`GetKeyDescriptorForLookupAssumption` at the opaque function, for `anyhow::Error`.
Security-relevant.
Intent: service.rs:289-293; keystore2/tests/list_entries.rs:53, 151, 172, 632, 692.
Domain: permission checks that return, permission errors whose cause chain can be walked;
call sites: service.rs:311, 317, 342. -/
def GetKeyDescriptorForLookupContract (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot) : Prop :=
  GetKeyDescriptorForLookupAssumption uid getInfo listPerm walks root
    service.KeystoreService.get_key_descriptor_for_lookup

/-! ## The entries of a namespace

The observation `entries db d ns` is the list of the aliases that the listing enumerates for the
namespace `(d, ns)` when the call reads it (one observed result, idealisation I3): the aliases of
the legacy keystore entries of the namespace (`LegacyImporter::list_uid`,
legacy_importer.rs:205-225) and the aliases of the live client keys of the namespace in the database
(`KeystoreDB::list_past_alias` without a cursor and without its row limit, database.rs:2807-2860).
An alias can occur in both.

The listing and the count read the namespace in two phases, and the first phase that returns an
error ends the call (the `?` at utils.rs:639-641, 644-646, 666-668 and 670). Two partial
observations describe the outcome of each phase in the call (one observed result each, idealisation
I3): `legacy db d ns`, the outcome of `LEGACY_IMPORTER.list_uid(d, ns)` (utils.rs:639-641,
666-668), and for the second phase the outcome of `KeystoreDB::list_past_alias` (utils.rs:644-646,
database.rs:2807-2860) or of `KeystoreDB::count_keys` (utils.rs:670, database.rs:2864-2887) on the
database of the call. Each is `some (.Ok ())` when the phase returns a value (what it returns is
described by `entries`), `some (.Err e)` when it returns the error `e`, and `none` when it gives no
outcome (it panics, or it is not reached). -/

/-- The listing or the count of a namespace stops at the error `e` of one of its two phases, over
the partial observations `legacy` and `db` of their outcomes: the legacy read returns `e`, or it
succeeds and the database read returns `e` (utils.rs:639-646, 666-670). The success of the legacy
read is the condition for reaching the database read. -/
def PhaseErr {Err : Type} (legacy db : Option (core.result.Result Unit Err)) (e : Err) : Prop :=
  legacy = some (.Err e) ∨ (legacy = some (.Ok ()) ∧ db = some (.Err e))

/-- The bytes of an alias as numbers: aliases are compared byte by byte, as Rust compares `str`
values and SQLite compares text (database.rs:2824-2826). -/
def aliasKey (a : String) : List Nat := (ExternalsMore.utf8Bytes a).map (·.val)

/-- The alias `a` comes after the cursor: there is no cursor, or the bytes of `a` are greater than
those of the cursor (utils.rs:569-576; database.rs:2826). -/
def afterCursor (cursor : Option Str) (a : String) : Bool :=
  match cursor with
  | none => true
  | some t => decide (t.val.map (·.val) < aliasKey a)

/-- The aliases of `entries` that come after the cursor, without duplicates, in the order of their
bytes: what a listing from the cursor on enumerates (doc comment utils.rs:555-561). -/
def pageAliases (entries : List String) (cursor : Option Str) : List String :=
  ((entries.filter (afterCursor cursor)).dedup).mergeSort
    (fun a b => decide (aliasKey a ≤ aliasKey b))

/-- The descriptor of the alias `a` in the namespace `(d, ns)`, as the legacy and the database
listings build it (legacy_importer.rs:216-222; database.rs:2849-2854). -/
def descOf (d : Domain.Domain) (ns : Std.I64) (a : String) : KeyDescriptor.KeyDescriptor :=
  { domain := d, nspace := ns, «alias» := some a, blob := none }

/-- The size of a page in a Binder reply as keystore2 estimates it (utils.rs:601-610): 12 bytes
per descriptor for the domain and the namespace, and 4 bytes plus the length of each alias and
blob. -/
def pageBytes (v : List KeyDescriptor.KeyDescriptor) : Nat :=
  (v.map fun k =>
    12 + (match k.alias with | some a => 4 + (ExternalsMore.utf8Bytes a).length | none => 0) +
      (match k.blob with | some b => 4 + b.val.length | none => 0)).sum

/-- `RESPONSE_SIZE_LIMIT` (utils.rs:629), the estimated size above which a reply is cut. -/
def responseSizeLimit : Nat := 358400

/-- The row limit of `KeystoreDB::list_past_alias` (`LIMIT 10000`, database.rs:2825; doc comment
database.rs:2805-2806: about what fits in a Binder message): the database part of a listing has at
most this many aliases. -/
def pastAliasRowLimit : Nat := 10000

/-- The page `v` is an intended reply of a listing of the namespace `(d, ns)` from the cursor on:
it is a prefix of `pageAliases entries cursor` (so it is sorted, has no duplicate, holds only
entries after the cursor, and skips none of them up to its last alias); it is not empty while an
entry after the cursor remains, so that a client that pages until it gets an empty page sees every
entry; it fits the size limit unless it has a single descriptor; and it holds every entry after the
cursor, in order, when they fit: when at most `pastAliasRowLimit` entries remain after the cursor
(so the database part of them, which `list_past_alias` reads with its row limit, is not cut) and
the estimated size of their descriptors is within the limit, the page is all of them. With more
remaining entries the page may stop earlier, as a prefix. How a single alias too long for the
limit is reported (an error, a page of that one descriptor, or a limit on alias length when keys
are created) is left open: a page of one descriptor is allowed here, and an error is not a page;
the completeness does not apply there, since those entries do not fit. -/
def IntendedPage (entries : List String) (d : Domain.Domain) (ns : Std.I64)
    (cursor : Option Str) (v : List KeyDescriptor.KeyDescriptor) : Prop :=
  ∃ n, v = ((pageAliases entries cursor).take n).map (descOf d ns) ∧
    (pageAliases entries cursor ≠ [] → v ≠ []) ∧
    (v.length ≤ 1 ∨ pageBytes v ≤ responseSizeLimit) ∧
    ((pageAliases entries cursor).length ≤ pastAliasRowLimit →
      pageBytes ((pageAliases entries cursor).map (descOf d ns)) ≤ responseSizeLimit →
      v = (pageAliases entries cursor).map (descOf d ns))

/-- Unproved assumption about keystore2 code: `utils::list_key_entries` (utils.rs:631-662), over
the observation `walks` of the errors whose cause chain can be walked, the classifier `root`, the
partial observations `legacy` and `dbList` of the outcomes of its two phases, the observation
`entries` and the function `f`. When the call returns `r` for the namespace `(d, ns)` and the
cursor `cursor`:
* if `r` is `Ok v`, `v` is an intended page (`IntendedPage`) of the entries of that namespace;
* if the legacy read returns an error `e`, or it succeeds and `list_past_alias` returns an error
  `e` (`PhaseErr`), and the cause chain of `e` can be walked, `r` is an error whose cause chain can
  be walked and whose root cause is that of `e`: the function adds a context to the error of each
  phase (utils.rs:641, 646), and an `anyhow` context keeps the cause chain of the error it wraps
  (anyhow 1.0.102 `src/context.rs` 32-39, 152-158). That is the error that the caller reports;
* if both the legacy read and `list_past_alias` succeed (`some (.Ok ())`), `r` is `Ok v` for an
  intended page `v` (`IntendedPage`), because `utils::list_key_entries` merges, deduplicates, sorts
  and trims the collected aliases in memory without introducing any further error return
  (utils.rs:648-661).
Panics are not stated.
open: verification of this intended behaviour is incomplete
Intent: the doc comments utils.rs:555-561 and 631-632; the test
`keystore2_list_entries_batched_with_long_aliases_success` (keystore2/tests/list_entries.rs:249),
which pages from the last alias of each page until every key is listed; the client model of the
test `test_list_keys_with_many_keys` (database/tests.rs:3093), which stops at an empty page; the
tests that list every entry in one call when the entries fit (keystore2/tests/list_entries.rs:29-43,
83-99, 338-339, 371-386, 494-618); for an error, the `?` after each phase (utils.rs:639-646).
Domain: every namespace and cursor, runs that return; for an error, phase errors whose cause chain
can be walked; call sites: service.rs:313, 343. -/
def ListKeyEntriesAssumption (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbList : database.KeystoreDB → Domain.Domain → Std.I64 → Option Str →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (f : database.KeystoreDB → Domain.Domain → Std.I64 → Option Str →
      Result ((core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error) ×
        database.KeystoreDB)) : Prop :=
  (∀ db d ns cursor v db', f db d ns cursor = ok (.Ok v, db') →
    IntendedPage (entries db d ns) d ns cursor v.val) ∧
  (∀ db d ns cursor r db' e, f db d ns cursor = ok (r, db') →
    PhaseErr (legacy db d ns) (dbList db d ns cursor) e → walks e →
    ∃ e', r = .Err e' ∧ walks e' ∧ root e' = root e) ∧
  (∀ db d ns cursor r db', f db d ns cursor = ok (r, db') →
    legacy db d ns = some (.Ok ()) → dbList db d ns cursor = some (.Ok ()) →
    ∃ v, r = .Ok v ∧ IntendedPage (entries db d ns) d ns cursor v.val)

/-- Unproved assumption about keystore2 code: `utils::list_key_entries` (record
`ks2-ext-utils-list-key-entries`), the contract `ListKeyEntriesAssumption` at the opaque function.
open: verification of this intended behaviour is incomplete
Intent: utils.rs:555-561, 631-632, 639-646; keystore2/tests/list_entries.rs:249, 29-43, 83-99,
338-339, 371-386, 494-618; database/tests.rs:3093.
Domain: every namespace and cursor, runs that return; for an error, phase errors whose cause chain
can be walked; call sites: service.rs:313, 343. -/
def ListKeyEntriesContract (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbList : database.KeystoreDB → Domain.Domain → Std.I64 → Option Str →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String) : Prop :=
  ListKeyEntriesAssumption walks root legacy dbList entries utils.list_key_entries

/-- Unproved assumption about keystore2 code: `utils::count_key_entries` (utils.rs:664-673), over
the observation `walks` of the errors whose cause chain can be walked, the classifier `root`, the
partial observations `legacy` and `dbCount` of the outcomes of its two phases, the observation
`entries` and the function `f`. When the call returns `r` for the namespace `(d, ns)`:
* if `r` is `Ok n` and that namespace has at most `i32::MAX` distinct aliases, `n` is the number
  of distinct aliases of `entries`, the number of entries that the listing enumerates;
* if the legacy read returns an error `e`, or it succeeds and `count_keys` returns an error `e`
  (`PhaseErr`), and the cause chain of `e` can be walked, `r` is an error whose cause chain can be
  walked and whose root cause is that of `e`: the function adds a context to the error of the
  legacy read (utils.rs:668), which keeps its cause chain (anyhow 1.0.102 `src/context.rs` 32-39,
  152-158), and returns the error of `count_keys` as it is (utils.rs:670);
* if both the legacy read and `count_keys` succeed (`some (.Ok ())`), `r` is `Ok n` (because
  `utils::count_key_entries` returns `Ok` immediately after both phases succeed,
  utils.rs:670-672), and when that namespace has at most `i32::MAX` distinct aliases, `n` obeys
  the first clause above (`(entries db d ns).dedup.length`).
Panics are not stated.
open: verification of this intended behaviour is incomplete
Intent: the doc comment utils.rs:664; the test
`keystore2_list_entries_batched_with_long_aliases_success` (keystore2/tests/list_entries.rs:264-268,
291-295), which compares the count with the number of keys that the listing enumerates; for an
error, the `?` after each phase (utils.rs:666-670).
Domain: runs that return; for `Ok`, namespaces with at most `i32::MAX` distinct aliases; for an
error, phase errors whose cause chain can be walked; call sites: service.rs:319. -/
def CountKeyEntriesAssumption (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbCount : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (f : database.KeystoreDB → Domain.Domain → Std.I64 →
      Result ((core.result.Result Std.I32 anyhow.Error) × database.KeystoreDB)) : Prop :=
  (∀ db d ns n db', f db d ns = ok (.Ok n, db') →
    ((entries db d ns).dedup.length : Int) ≤ Std.I32.max →
    n.val = (entries db d ns).dedup.length) ∧
  (∀ db d ns r db' e, f db d ns = ok (r, db') →
    PhaseErr (legacy db d ns) (dbCount db d ns) e → walks e →
    ∃ e', r = .Err e' ∧ walks e' ∧ root e' = root e) ∧
  (∀ db d ns r db', f db d ns = ok (r, db') →
    legacy db d ns = some (.Ok ()) → dbCount db d ns = some (.Ok ()) →
    ∃ n, r = .Ok n ∧
      (((entries db d ns).dedup.length : Int) ≤ Std.I32.max →
        n.val = (entries db d ns).dedup.length))

/-- Unproved assumption about keystore2 code: `utils::count_key_entries` (record
`ks2-ext-utils-count-key-entries`), the contract `CountKeyEntriesAssumption` at the opaque
function.
open: verification of this intended behaviour is incomplete
Intent: utils.rs:664, 666-670; keystore2/tests/list_entries.rs:264-268, 291-295.
Domain: runs that return; for `Ok`, namespaces with at most `i32::MAX` distinct aliases; for an
error, phase errors whose cause chain can be walked; call sites: service.rs:319. -/
def CountKeyEntriesContract (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbCount : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String) : Prop :=
  CountKeyEntriesAssumption walks root legacy dbCount entries utils.count_key_entries

/-- The lookup, `DB`, and `DB.with` of the closure `inst` on `capture k`, return. -/
def ServiceLookupDispatchContract {F R : Type}
    (inst : core.ops.function.FnOnce F (core.cell.RefCell database.KeystoreDB) R)
    (capture : KeyDescriptor.KeyDescriptor → F) (self : service.KeystoreService)
    (domain : Domain.Domain) (ns : Std.I64)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB)) : Prop :=
  service.KeystoreService.get_key_descriptor_for_lookup self domain ns ⦃ fun _ => True ⦄ ∧
  (∀ k, service.KeystoreService.get_key_descriptor_for_lookup self domain ns = ok (.Ok k) →
    globals.DB ⦃ fun _ => True ⦄) ∧
  (∀ k lk, service.KeystoreService.get_key_descriptor_for_lookup self domain ns = ok (.Ok k) →
    globals.DB = ok lk →
    ExternalsMore.DbWithSpec cell ∧
    std.thread.local.LocalKey.with inst lk (capture k) ⦃ fun _ => True ⦄)

/-- `result` is the lookup error, or the outcome of `DB.with` of `inst` on `capture k`. -/
def ServiceLookupDispatchOutcome {F T : Type}
    (inst : core.ops.function.FnOnce F (core.cell.RefCell database.KeystoreDB)
      (core.result.Result T anyhow.Error))
    (capture : KeyDescriptor.KeyDescriptor → F) (self : service.KeystoreService)
    (domain : Domain.Domain) (ns : Std.I64) (result : core.result.Result T anyhow.Error) :
    Prop :=
  match result with
  | .Ok v => ∃ k lk,
      service.KeystoreService.get_key_descriptor_for_lookup self domain ns = ok (.Ok k) ∧
      globals.DB = ok lk ∧ std.thread.local.LocalKey.with inst lk (capture k) = ok (.Ok v)
  | .Err e => service.KeystoreService.get_key_descriptor_for_lookup self domain ns = ok (.Err e) ∨
      ∃ k lk, service.KeystoreService.get_key_descriptor_for_lookup self domain ns = ok (.Ok k) ∧
        globals.DB = ok lk ∧ std.thread.local.LocalKey.with inst lk (capture k) = ok (.Err e)

end Keystore2Verify.Service
