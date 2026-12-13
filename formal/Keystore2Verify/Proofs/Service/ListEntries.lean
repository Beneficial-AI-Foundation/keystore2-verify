import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.Service

namespace Keystore2Verify.Service
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open android_system_keystore2.aidl.android.system.keystore2
open service.KeystoreService
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut
open service.KeystoreService.list_entries.closure.Insts
  renaming
    CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecKeyDescriptorError → listClosure
open service.KeystoreService.list_entries_batched.closure.Insts
  renaming
    CoreOpsFunctionFnOnceTupleShared4RefCellKeystoreDBResultVecKeyDescriptorError → batchClosure

/-! `list_entries` and `list_entries_batched` resolve the namespace with
`get_key_descriptor_for_lookup` and then run a closure on the thread-local database through
`LocalKey::with`. The wrapper statements take the contract for the lookup
(`GetKeyDescriptorForLookupContract`), the assumption about `with` (`DbWithSpec`, with the
observation `cell` of the thread's database cell) and the outcome of the closure on that cell. The
closure statements (`list_entries_closure_*`, `list_entries_batched_closure_*`) give that outcome
from the contract for `list_key_entries`, which states the intended page and the error of the first
phase that fails. The closures discard the database that the listing returns and the write-back of
their `RefCell` borrow (a dropped write, idealisation I2). -/

/-- conditional: if the lookup for `(domain, ns)` accepts and gives the descriptor `k`
(`LookupResolves`), the thread's database is the cell `c`, and the closure returns `Ok v` on `c` for
the domain and namespace of `k` (not the requested ones), `list_entries` returns `Ok v`. Hypotheses:
the contract for `get_key_descriptor_for_lookup` (`GetKeyDescriptorForLookupContract`) with the
calling uid, the outcomes of the two permission checks, the observation `walks` and the class
`root`; the outcome of `DB` (it returns `lk`); the assumption about `LocalKey::with` (`DbWithSpec`)
with `cell lk = some c`; the outcome of the closure.
Intent: the doc comment utils.rs:631-632; the test `keystore2_list_entries_success`
(keystore2/tests/list_entries.rs:53). -/
theorem list_entries_ok (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (k : KeyDescriptor.KeyDescriptor)
    (hres : LookupResolves uid getInfo listPerm walks root domain ns k)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (hdb : globals.DB = ok lk) (hcell : cell lk = some c)
    (v : (alloc.vec.Vec KeyDescriptor.KeyDescriptor))
    (hcl : listClosure.call_once (k.domain, k.nspace) c = ok (.Ok v)) :
    list_entries self domain ns = ok (.Ok v) := by
  sorry

/-- conditional: if the lookup accepts and gives `k`, the thread's database is the cell `c`, and the
closure returns an error `e` on `c`, `list_entries` returns an error with the same root cause
(nothing is added). Hypotheses: those of `list_entries_ok`, with the outcome of the closure being
`Err e`.
Intent: service.rs:313, 319, 343 (the result of `DB.with` is returned as it is). -/
theorem list_entries_downstream_err (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (k : KeyDescriptor.KeyDescriptor)
    (hres : LookupResolves uid getInfo listPerm walks root domain ns k)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (hdb : globals.DB = ok lk) (hcell : cell lk = some c) (e : anyhow.Error)
    (hcl : listClosure.call_once (k.domain, k.nspace) c = ok (.Err e)) :
    ∃ e', list_entries self domain ns = ok (.Err e') ∧ root e' = root e := by
  sorry

/-- conditional: if the lookup for `(domain, ns)` rejects the call with the root cause `rc`
(`LookupRejects`: a domain other than `APP` and `SELINUX` gives `INVALID_ARGUMENT`; a failed
`GetInfo` check that is not a SELinux denial, or a failed `List` check after a denial, gives its
root cause), `list_entries` returns an error with the root cause `rc`. In the Rust source the
database is not touched on this path; the statement needs no hypothesis about it. Hypothesis: the
contract for `get_key_descriptor_for_lookup` with its observations.
Intent: the tests `keystore2_list_entries_fails_perm_denied` and
`keystore2_list_entries_fails_invalid_arg` (keystore2/tests/list_entries.rs:151, 172);
service.rs:275-307. -/
theorem list_entries_lookup_err (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (rc : ErrRoot) (hrej : LookupRejects uid getInfo listPerm walks root domain ns rc) :
    ∃ e', list_entries self domain ns = ok (.Err e') ∧ root e' = rc := by
  sorry

/-- conditional: if `get_key_descriptor_for_lookup` fails with `er` for `(domain, ns)` (a panic: the
`GetInfo` check of a `SELINUX` namespace panics when the lazy initialiser of the SELinux key backend
cannot open the key context handle, permission.rs:45-48, keystore2/selinux/src/lib.rs:174-182),
`list_entries` fails with `er`. In the Rust source the database is not touched on this path.
Hypothesis: the outcome of the lookup.
Intent: the lookup runs first (service.rs:311:
`self.get_key_descriptor_for_lookup(domain, namespace)?`), and the method does not catch a panic. -/
theorem list_entries_lookup_fails (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64) (er : Error)
    (hlook : service.KeystoreService.get_key_descriptor_for_lookup self domain ns = fail er) :
    list_entries self domain ns = fail er := by
  sorry

/-- conditional: if the lookup accepts and gives `k` and the access to the thread's database
panics (`cell lk = none`: its initialiser panics because the database cannot be opened or cleaned
up, globals.rs:68-91), `list_entries` panics. Hypotheses: the contract for
`get_key_descriptor_for_lookup` with `LookupResolves`, the outcome of `DB`, and the assumption
about `LocalKey::with` (`DbWithSpec`).
Intent: the initialiser of `DB` panics on these failures (globals.rs:69, 77, 85), and
`LocalKey::with` passes the panic on. -/
theorem list_entries_tls_panics (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (k : KeyDescriptor.KeyDescriptor)
    (hres : LookupResolves uid getInfo listPerm walks root domain ns k)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (hdb : globals.DB = ok lk) (hcell : cell lk = none) :
    list_entries self domain ns = fail Error.panic := by
  sorry

/-- conditional: if the lookup accepts and gives `k`, the thread's database is the cell `c`, and the
closure fails with `er` on `c` (a panic, for example on a cell that is already borrowed,
`list_entries_closure_borrow_panics`), `list_entries` fails with `er`. Hypotheses: the contract for
`get_key_descriptor_for_lookup` with `LookupResolves`, the outcome of `DB`, the assumption about
`LocalKey::with` (`DbWithSpec`) with `cell lk = some c`, and the failure of the closure.
Intent: the closure is called through `LocalKey::with` (service.rs:313), which passes a panic of its
closure on. -/
theorem list_entries_closure_fails (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (k : KeyDescriptor.KeyDescriptor)
    (hres : LookupResolves uid getInfo listPerm walks root domain ns k)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (hdb : globals.DB = ok lk) (hcell : cell lk = some c) (er : Error)
    (hcl : listClosure.call_once (k.domain, k.nspace) c = fail er) :
    list_entries self domain ns = fail er := by
  sorry

/-- conditional: if the lookup for `(domain, ns)` accepts and gives the descriptor `k`
(`LookupResolves`), the thread's database is the cell `c`, and the closure returns `Ok v` on `c` for
the domain and namespace of `k` (not the requested ones), `list_entries_batched` returns `Ok v`.
Hypotheses: the contract for `get_key_descriptor_for_lookup` (`GetKeyDescriptorForLookupContract`)
with the calling uid, the outcomes of the two permission checks, the observation `walks` and the
class `root`; the outcome of `DB` (it returns `lk`); the assumption about `LocalKey::with`
(`DbWithSpec`) with `cell lk = some c`; the outcome of the closure.
Intent: the test `keystore2_list_entries_batched_with_long_aliases_success`
(keystore2/tests/list_entries.rs:249). -/
theorem list_entries_batched_ok (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64) (start_past_alias : Option Str)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (k : KeyDescriptor.KeyDescriptor)
    (hres : LookupResolves uid getInfo listPerm walks root domain ns k)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (hdb : globals.DB = ok lk) (hcell : cell lk = some c)
    (v : (alloc.vec.Vec KeyDescriptor.KeyDescriptor))
    (hcl : batchClosure.call_once (k.domain, k.nspace, start_past_alias) c = ok (.Ok v)) :
    list_entries_batched self domain ns start_past_alias = ok (.Ok v) := by
  sorry

/-- conditional: if the lookup accepts and gives `k`, the thread's database is the cell `c`, and the
closure returns an error `e` on `c`, `list_entries_batched` returns an error with the same root
cause (nothing is added). Hypotheses: those of `list_entries_batched_ok`, with the outcome of the
closure being `Err e`.
Intent: service.rs:313, 319, 343 (the result of `DB.with` is returned as it is). -/
theorem list_entries_batched_downstream_err (self : service.KeystoreService)
    (domain : Domain.Domain)
    (ns : Std.I64) (start_past_alias : Option Str)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (k : KeyDescriptor.KeyDescriptor)
    (hres : LookupResolves uid getInfo listPerm walks root domain ns k)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (hdb : globals.DB = ok lk) (hcell : cell lk = some c) (e : anyhow.Error)
    (hcl : batchClosure.call_once (k.domain, k.nspace, start_past_alias) c = ok (.Err e)) :
    ∃ e', list_entries_batched self domain ns start_past_alias = ok (.Err e') ∧
      root e' = root e := by
  sorry

/-- conditional: if the lookup for `(domain, ns)` rejects the call with the root cause `rc`
(`LookupRejects`: a domain other than `APP` and `SELINUX` gives `INVALID_ARGUMENT`; a failed
`GetInfo` check that is not a SELinux denial, or a failed `List` check after a denial, gives its
root cause), `list_entries_batched` returns an error with the root cause `rc`. In the Rust source
the database is not touched on this path; the statement needs no hypothesis about it. Hypothesis:
the contract for `get_key_descriptor_for_lookup` with its observations.
Intent: the tests `keystore2_list_entries_batched_fails_perm_denied` and
`keystore2_list_entries_batched_fails_invalid_arg` (keystore2/tests/list_entries.rs:632, 655);
service.rs:275-307. -/
theorem list_entries_batched_lookup_err (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64) (start_past_alias : Option Str)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (rc : ErrRoot) (hrej : LookupRejects uid getInfo listPerm walks root domain ns rc) :
    ∃ e', list_entries_batched self domain ns start_past_alias = ok (.Err e') ∧
      root e' = rc := by
  sorry

/-- conditional: if `get_key_descriptor_for_lookup` fails with `er` for `(domain, ns)` (a panic: the
`GetInfo` check of a `SELINUX` namespace panics when the lazy initialiser of the SELinux key backend
cannot open the key context handle, permission.rs:45-48, keystore2/selinux/src/lib.rs:174-182),
`list_entries_batched` fails with `er`. In the Rust source the database is not touched on this path.
Hypothesis: the outcome of the lookup.
Intent: the lookup runs first (service.rs:342:
`self.get_key_descriptor_for_lookup(domain, namespace)?`), and the method does not catch a panic. -/
theorem list_entries_batched_lookup_fails (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64) (start_past_alias : Option Str) (er : Error)
    (hlook : service.KeystoreService.get_key_descriptor_for_lookup self domain ns = fail er) :
    list_entries_batched self domain ns start_past_alias = fail er := by
  sorry

/-- conditional: if the lookup accepts and gives `k` and the access to the thread's database
panics (`cell lk = none`: its initialiser panics because the database cannot be opened or cleaned
up, globals.rs:68-91), `list_entries_batched` panics. Hypotheses: the contract for
`get_key_descriptor_for_lookup` with `LookupResolves`, the outcome of `DB`, and the assumption
about `LocalKey::with` (`DbWithSpec`).
Intent: the initialiser of `DB` panics on these failures (globals.rs:69, 77, 85), and
`LocalKey::with` passes the panic on. -/
theorem list_entries_batched_tls_panics (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64) (start_past_alias : Option Str)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (k : KeyDescriptor.KeyDescriptor)
    (hres : LookupResolves uid getInfo listPerm walks root domain ns k)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (hdb : globals.DB = ok lk) (hcell : cell lk = none) :
    list_entries_batched self domain ns start_past_alias = fail Error.panic := by
  sorry

/-- conditional: if the lookup accepts and gives `k`, the thread's database is the cell `c`, and the
closure fails with `er` on `c` (a panic, for example on a cell that is already borrowed,
`list_entries_batched_closure_borrow_panics`), `list_entries_batched` fails with `er`. Hypotheses:
the contract for `get_key_descriptor_for_lookup` with `LookupResolves`, the outcome of `DB`, the
assumption about `LocalKey::with` (`DbWithSpec`) with `cell lk = some c`, and the failure of the
closure.
Intent: the closure is called through `LocalKey::with` (service.rs:343), which passes a panic of its
closure on. -/
theorem list_entries_batched_closure_fails (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64) (start_past_alias : Option Str)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (k : KeyDescriptor.KeyDescriptor)
    (hres : LookupResolves uid getInfo listPerm walks root domain ns k)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (hdb : globals.DB = ok lk) (hcell : cell lk = some c) (er : Error)
    (hcl : batchClosure.call_once (k.domain, k.nspace, start_past_alias) c = fail er) :
    list_entries_batched self domain ns start_past_alias = fail er := by
  sorry

/-- boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: if the closure of `list_entries` returns `Ok v` on the database cell `c` for the
namespace `(d, ns)`, `v` is an intended page of the entries of that namespace
(`IntendedPage`): a prefix of the distinct aliases after the cursor in byte order, not empty while
one remains, within the size limit unless it has one descriptor, and all of them, in order, when at
most 10,000 remain and their descriptors fit the size limit. The database `kd` behind the
borrow of `c` is the one listed; the database that the listing returns and the write-back of the
borrow are discarded (idealisation I2). Hypotheses: the outcomes of `borrow_mut` on `c` and of
`deref_mut` of the borrow (`kd`); the contract for `list_key_entries` (`ListKeyEntriesContract`,
with the observation `entries`, and `walks`, `root`, `legacy` and `dbList` for its errors); the
outcome of the closure.
open: verification of this intended behaviour is incomplete
Intent: the doc comments utils.rs:555-561, 631-632; the test
`keystore2_list_entries_batched_with_long_aliases_success` (keystore2/tests/list_entries.rs:249);
the test `keystore2_list_entries_success` (keystore2/tests/list_entries.rs:29-43, 83-99: one call of
`listEntries`, which has no cursor, lists every key that the test created). -/
theorem list_entries_closure_page
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbList : database.KeystoreDB → Domain.Domain → Std.I64 → Option Str →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (hlist : ListKeyEntriesContract walks root legacy dbList entries)
    (d : Domain.Domain) (ns : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (v : alloc.vec.Vec KeyDescriptor.KeyDescriptor)
    (hcl : listClosure.call_once (d, ns) c = ok (.Ok v)) :
    IntendedPage (entries kd d ns) d ns none v.val := by
  sorry

/-- boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: if `list_key_entries` returns on the database `kd` behind the borrow of `c` for the
namespace `(d, ns)`, and its legacy read returns an error `e`, or that read succeeds and
`list_past_alias` returns an error `e` (`PhaseErr`), whose cause chain can be walked, the closure of
`list_entries` returns an error whose cause chain can be walked and whose root cause is that of
`e`: the first phase that fails decides the error, and the closure passes it on. With
`list_entries_downstream_err` the method returns an error with that root cause. The database
that the listing returns and the write-back of the borrow are discarded (idealisation I2).
Hypotheses: the outcomes of `borrow_mut` on `c` and of `deref_mut` of the borrow (`kd`); that
`list_key_entries` returns; the contract for `list_key_entries` (`ListKeyEntriesContract`, with the
observations `walks`, `root`, `legacy`, `dbList` and `entries`); the phase error `e` and `walks e`.
Intent: utils.rs:639-646 (the error of each phase is passed on with `?`); service.rs:313 (the
closure returns the result of `list_key_entries`). -/
theorem list_entries_closure_err
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbList : database.KeystoreDB → Domain.Domain → Std.I64 → Option Str →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (hlist : ListKeyEntriesContract walks root legacy dbList entries)
    (d : Domain.Domain) (ns : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error)
    (kd' : database.KeystoreDB)
    (hcall : utils.list_key_entries kd d ns none = ok (r, kd'))
    (e : anyhow.Error) (herr : PhaseErr (legacy kd d ns) (dbList kd d ns none) e)
    (hwe : walks e) :
    ∃ e', listClosure.call_once (d, ns) c = ok (.Err e') ∧ walks e' ∧ root e' = root e := by
  sorry

/-- dropped write: the closure of `list_entries` panics when the database cell `c` is already
borrowed (`RefCell::borrow_mut` panics with `BorrowMutError`, service.rs:313); this happens only if
the closure runs inside another borrow of the same cell on this thread. The write-back of the borrow
is discarded by the translation (idealisation I2). Hypothesis: the outcome of `borrow_mut` on `c`.
Intent: `RefCell::borrow_mut` panics on a cell that is already borrowed (core/src/cell.rs). -/
theorem list_entries_closure_borrow_panics (d : Domain.Domain) (ns : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = fail Error.panic) :
    listClosure.call_once (d, ns) c = fail Error.panic := by
  sorry

/-- dropped write: if `list_key_entries` fails with `er` on the database `kd` behind the borrow of
`c` (a panic, for example when the lock of the initializer of the legacy importer is poisoned,
legacy_importer.rs:155), the closure of `list_entries` fails with `er`. The write-back of the borrow
is discarded (idealisation I2). Hypotheses: the outcomes of `borrow_mut` on `c`, of `deref_mut` of
the borrow (`kd`) and of `list_key_entries`.
Intent: service.rs:313 (the closure does not catch a panic of `list_key_entries`). -/
theorem list_entries_closure_listing_fails (d : Domain.Domain) (ns : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2)) (er : Error)
    (hcall : utils.list_key_entries kd d ns none = fail er) :
    listClosure.call_once (d, ns) c = fail er := by
  sorry

/-- boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: if the closure of `list_entries_batched` returns `Ok v` on the database cell `c`
for the namespace `(d, ns)`, from the cursor `cursor`, `v` is an intended page of the entries of
that namespace (`IntendedPage`): a prefix of the distinct aliases after the cursor in byte order,
not empty while one remains, within the size limit unless it has one descriptor, and all of them, in
order, when at most 10,000 remain and their descriptors fit the size limit. The database `kd`
behind the borrow of `c` is the one listed; the database that the listing returns and the write-back
of the borrow are discarded (idealisation I2). Hypotheses: the outcomes of `borrow_mut` on `c` and
of `deref_mut` of the borrow (`kd`); the contract for `list_key_entries` (`ListKeyEntriesContract`,
with the observation `entries`, and `walks`, `root`, `legacy` and `dbList` for its errors); the
outcome of the closure.
open: verification of this intended behaviour is incomplete
Intent: the doc comments utils.rs:555-561, 631-632; the test
`keystore2_list_entries_batched_with_long_aliases_success` (keystore2/tests/list_entries.rs:249),
which pages from the last alias of each page until every key is listed; the client model of the test
`test_list_keys_with_many_keys` (database/tests.rs:3093), which stops at an empty page; the tests
`keystore2_list_entries_batched_with_multi_procs_success` (keystore2/tests/list_entries.rs:338-339,
371-386: one call gives all 3, 5 and 8 keys) and
`keystore2_list_entries_batched_validate_count_and_order_success`
(keystore2/tests/list_entries.rs:494-618: one call gives all 10 keys, in order). -/
theorem list_entries_batched_closure_page
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbList : database.KeystoreDB → Domain.Domain → Std.I64 → Option Str →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (hlist : ListKeyEntriesContract walks root legacy dbList entries)
    (d : Domain.Domain) (ns : Std.I64) (cursor : Option Str)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (v : alloc.vec.Vec KeyDescriptor.KeyDescriptor)
    (hcl : batchClosure.call_once (d, ns, cursor) c = ok (.Ok v)) :
    IntendedPage (entries kd d ns) d ns cursor v.val := by
  sorry

/-- boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: if `list_key_entries` returns on the database `kd` behind the borrow of `c` for the
namespace `(d, ns)`, from the cursor `cursor`, and its legacy read returns an error `e`, or that
read succeeds and `list_past_alias` returns an error `e` (`PhaseErr`), whose cause chain can be
walked, the closure of `list_entries_batched` returns an error whose cause chain can be walked and
whose root cause is that of `e`: the first phase that fails decides the error, and the closure
passes it on. With `list_entries_batched_downstream_err` the method returns an error with that root
cause. The database that the listing returns and the write-back of the borrow are discarded
(idealisation I2).
Hypotheses: the outcomes of `borrow_mut` on `c` and of `deref_mut` of the borrow (`kd`); that
`list_key_entries` returns; the contract for `list_key_entries` (`ListKeyEntriesContract`, with the
observations `walks`, `root`, `legacy`, `dbList` and `entries`); the phase error `e` and `walks e`.
Intent: utils.rs:639-646 (the error of each phase is passed on with `?`); service.rs:343 (the
closure returns the result of `list_key_entries`). -/
theorem list_entries_batched_closure_err
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbList : database.KeystoreDB → Domain.Domain → Std.I64 → Option Str →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (hlist : ListKeyEntriesContract walks root legacy dbList entries)
    (d : Domain.Domain) (ns : Std.I64) (cursor : Option Str)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error)
    (kd' : database.KeystoreDB)
    (hcall : utils.list_key_entries kd d ns cursor = ok (r, kd'))
    (e : anyhow.Error) (herr : PhaseErr (legacy kd d ns) (dbList kd d ns cursor) e)
    (hwe : walks e) :
    ∃ e', batchClosure.call_once (d, ns, cursor) c = ok (.Err e') ∧ walks e' ∧
      root e' = root e := by
  sorry

/-- dropped write: the closure of `list_entries_batched` panics when the database cell `c` is
already borrowed (`RefCell::borrow_mut` panics with `BorrowMutError`, service.rs:343); this happens
only if the closure runs inside another borrow of the same cell on this thread. The write-back of
the borrow is discarded by the translation (idealisation I2). Hypothesis: the outcome of
`borrow_mut` on `c`.
Intent: `RefCell::borrow_mut` panics on a cell that is already borrowed (core/src/cell.rs). -/
theorem list_entries_batched_closure_borrow_panics (d : Domain.Domain) (ns : Std.I64)
    (cursor : Option Str)
    (c : core.cell.RefCell database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = fail Error.panic) :
    batchClosure.call_once (d, ns, cursor) c = fail Error.panic := by
  sorry

/-- dropped write: if `list_key_entries` fails with `er` on the database `kd` behind the borrow of
`c` (a panic, for example when the lock of the initializer of the legacy importer is poisoned,
legacy_importer.rs:155), the closure of `list_entries_batched` fails with `er`. The write-back of
the borrow is discarded (idealisation I2). Hypotheses: the outcomes of `borrow_mut` on `c`, of
`deref_mut` of the borrow (`kd`) and of `list_key_entries`.
Intent: service.rs:343 (the closure does not catch a panic of `list_key_entries`). -/
theorem list_entries_batched_closure_listing_fails (d : Domain.Domain) (ns : Std.I64)
    (cursor : Option Str)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2)) (er : Error)
    (hcall : utils.list_key_entries kd d ns cursor = fail er) :
    batchClosure.call_once (d, ns, cursor) c = fail er := by
  sorry
