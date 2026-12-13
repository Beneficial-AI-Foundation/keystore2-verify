import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.Service

namespace Keystore2Verify.Service
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open android_system_keystore2.aidl.android.system.keystore2
open service.KeystoreService
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut
open service.KeystoreService.count_num_entries.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultI32Error → countClosure

/-! `count_num_entries` resolves the namespace as the listings do and runs a closure on the
thread-local database (see `ListEntries.lean`). The closure statements give the count, or the error
of the first phase that fails, from the contract for `count_key_entries`, which states the intended
count. -/

/-- conditional: if the lookup for `(domain, ns)` accepts and gives the descriptor `k`
(`LookupResolves`), the thread's database is the cell `c`, and the closure returns `Ok v` on `c` for
the domain and namespace of `k` (not the requested ones), `count_num_entries` returns `Ok v`.
Hypotheses: the contract for `get_key_descriptor_for_lookup` (`GetKeyDescriptorForLookupContract`)
with the calling uid, the outcomes of the two permission checks, the observation `walks` and the
class `root`; the outcome of `DB` (it returns `lk`); the assumption about `LocalKey::with`
(`DbWithSpec`) with `cell lk = some c`; the outcome of the closure.
Intent: the doc comment utils.rs:664; the test
`keystore2_list_entries_batched_with_long_aliases_success` (keystore2/tests/list_entries.rs:249). -/
theorem count_num_entries_ok (self : service.KeystoreService) (domain : Domain.Domain)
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
    (hdb : globals.DB = ok lk) (hcell : cell lk = some c) (v : Std.I32)
    (hcl : countClosure.call_once (k.domain, k.nspace) c = ok (.Ok v)) :
    count_num_entries self domain ns = ok (.Ok v) := by
  sorry

/-- conditional: if the lookup accepts and gives `k`, the thread's database is the cell `c`, and the
closure returns an error `e` on `c`, `count_num_entries` returns an error with the same root cause
(nothing is added). Hypotheses: those of `count_num_entries_ok`, with the outcome of the closure
being `Err e`.
Intent: service.rs:313, 319, 343 (the result of `DB.with` is returned as it is). -/
theorem count_num_entries_downstream_err (self : service.KeystoreService) (domain : Domain.Domain)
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
    (hcl : countClosure.call_once (k.domain, k.nspace) c = ok (.Err e)) :
    ∃ e', count_num_entries self domain ns = ok (.Err e') ∧ root e' = root e := by
  sorry

/-- conditional: if the lookup for `(domain, ns)` rejects the call with the root cause `rc`
(`LookupRejects`: a domain other than `APP` and `SELINUX` gives `INVALID_ARGUMENT`; a failed
`GetInfo` check that is not a SELinux denial, or a failed `List` check after a denial, gives its
root cause), `count_num_entries` returns an error with the root cause `rc`. In the Rust source the
database is not touched on this path; the statement needs no hypothesis about it. Hypothesis: the
contract for `get_key_descriptor_for_lookup` with its observations.
Intent: the tests `keystore2_get_number_of_entries_fails_perm_denied` and
`keystore2_get_number_of_entries_fails_invalid_arg` (keystore2/tests/list_entries.rs:671, 692);
service.rs:275-307. -/
theorem count_num_entries_lookup_err (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (rc : ErrRoot) (hrej : LookupRejects uid getInfo listPerm walks root domain ns rc) :
    ∃ e', count_num_entries self domain ns = ok (.Err e') ∧ root e' = rc := by
  sorry

/-- conditional: if `get_key_descriptor_for_lookup` fails with `er` for `(domain, ns)` (a panic: the
`GetInfo` check of a `SELINUX` namespace panics when the lazy initialiser of the SELinux key backend
cannot open the key context handle, permission.rs:45-48, keystore2/selinux/src/lib.rs:174-182),
`count_num_entries` fails with `er`. In the Rust source the database is not touched on this path.
Hypothesis: the outcome of the lookup.
Intent: the lookup runs first (service.rs:317:
`self.get_key_descriptor_for_lookup(domain, namespace)?`), and the method does not catch a panic. -/
theorem count_num_entries_lookup_fails (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64) (er : Error)
    (hlook : service.KeystoreService.get_key_descriptor_for_lookup self domain ns = fail er) :
    count_num_entries self domain ns = fail er := by
  sorry

/-- conditional: if the lookup accepts and gives `k` and the access to the thread's database
panics (`cell lk = none`: its initialiser panics because the database cannot be opened or cleaned
up, globals.rs:68-91), `count_num_entries` panics. Hypotheses: the contract for
`get_key_descriptor_for_lookup` with `LookupResolves`, the outcome of `DB`, and the assumption
about `LocalKey::with` (`DbWithSpec`).
Intent: the initialiser of `DB` panics on these failures (globals.rs:69, 77, 85), and
`LocalKey::with` passes the panic on. -/
theorem count_num_entries_tls_panics (self : service.KeystoreService) (domain : Domain.Domain)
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
    count_num_entries self domain ns = fail Error.panic := by
  sorry

/-- conditional: if the lookup accepts and gives `k`, the thread's database is the cell `c`, and the
closure fails with `er` on `c` (a panic, for example on a cell that is already borrowed,
`count_num_entries_closure_borrow_panics`), `count_num_entries` fails with `er`. Hypotheses: the
contract for `get_key_descriptor_for_lookup` with `LookupResolves`, the outcome of `DB`, the
assumption about `LocalKey::with` (`DbWithSpec`) with `cell lk = some c`, and the failure of the
closure.
Intent: the closure is called through `LocalKey::with` (service.rs:319), which passes a panic of its
closure on. -/
theorem count_num_entries_closure_fails (self : service.KeystoreService) (domain : Domain.Domain)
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
    (hcl : countClosure.call_once (k.domain, k.nspace) c = fail er) :
    count_num_entries self domain ns = fail er := by
  sorry

/-- boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: if the closure of `count_num_entries` returns `Ok n` on the database cell `c` for
the namespace `(d, ns)`, and the namespace has at most `i32::MAX` distinct aliases, `n` is the
number of distinct aliases of its entries: the number of entries that the listing enumerates. The
database `kd` behind the borrow of `c` is the one read; the database that the count returns and the
write-back of the borrow are discarded (idealisation I2). Hypotheses: the outcomes of `borrow_mut`
on `c` and of `deref_mut` of the borrow (`kd`); the contract for `count_key_entries`
(`CountKeyEntriesContract`, with the observation `entries`, and `walks`, `root`, `legacy` and
`dbCount` for its errors); the outcome of the closure.
open: verification of this intended behaviour is incomplete
Intent: the doc comment utils.rs:664; the test
`keystore2_list_entries_batched_with_long_aliases_success` (keystore2/tests/list_entries.rs:264-268,
291-295), which compares the count with the number of keys that the listing enumerates. -/
theorem count_num_entries_closure_count
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbCount : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (hcount : CountKeyEntriesContract walks root legacy dbCount entries)
    (d : Domain.Domain) (ns : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (n : Std.I32)
    (hcl : countClosure.call_once (d, ns) c = ok (.Ok n))
    (hmax : ((entries kd d ns).dedup.length : Int) ≤ Std.I32.max) :
    n.val = (entries kd d ns).dedup.length := by
  sorry

/-- boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: if `count_key_entries` returns on the database `kd` behind the borrow of `c` for the
namespace `(d, ns)`, and its legacy read returns an error `e`, or that read succeeds and
`count_keys` returns an error `e` (`PhaseErr`), whose cause chain can be walked, the closure of
`count_num_entries` returns an error whose cause chain can be walked and whose root cause is that of
`e`: the first phase that fails decides the error, and the closure passes it on. With
`count_num_entries_downstream_err` the method returns an error with that root cause. The database
that the count returns and the write-back of the borrow are discarded (idealisation I2).
Hypotheses: the outcomes of `borrow_mut` on `c` and of `deref_mut` of the borrow (`kd`); that
`count_key_entries` returns; the contract for `count_key_entries` (`CountKeyEntriesContract`, with
the observations `walks`, `root`, `legacy`, `dbCount` and `entries`); the phase error `e` and
`walks e`.
Intent: utils.rs:666-670 (the error of each phase is passed on with `?`); service.rs:319 (the
closure returns the result of `count_key_entries`). -/
theorem count_num_entries_closure_err
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbCount : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (hcount : CountKeyEntriesContract walks root legacy dbCount entries)
    (d : Domain.Domain) (ns : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result Std.I32 anyhow.Error) (kd' : database.KeystoreDB)
    (hcall : utils.count_key_entries kd d ns = ok (r, kd'))
    (e : anyhow.Error) (herr : PhaseErr (legacy kd d ns) (dbCount kd d ns) e)
    (hwe : walks e) :
    ∃ e', countClosure.call_once (d, ns) c = ok (.Err e') ∧ walks e' ∧ root e' = root e := by
  sorry

/-- dropped write: the closure of `count_num_entries` panics when the database cell `c` is already
borrowed (`RefCell::borrow_mut` panics with `BorrowMutError`, service.rs:319); this happens only if
the closure runs inside another borrow of the same cell on this thread. The write-back of the borrow
is discarded by the translation (idealisation I2). Hypothesis: the outcome of `borrow_mut` on `c`.
Intent: `RefCell::borrow_mut` panics on a cell that is already borrowed (core/src/cell.rs). -/
theorem count_num_entries_closure_borrow_panics (d : Domain.Domain) (ns : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = fail Error.panic) :
    countClosure.call_once (d, ns) c = fail Error.panic := by
  sorry

/-- dropped write: if `count_key_entries` fails with `er` on the database `kd` behind the borrow of
`c` (a panic, for example when the lock of the initializer of the legacy importer is poisoned,
legacy_importer.rs:155), the closure of `count_num_entries` fails with `er`. The write-back of the
borrow is discarded (idealisation I2). Hypotheses: the outcomes of `borrow_mut` on `c`, of
`deref_mut` of the borrow (`kd`) and of `count_key_entries`.
Intent: service.rs:319 (the closure does not catch a panic of `count_key_entries`). -/
theorem count_num_entries_closure_counting_fails (d : Domain.Domain) (ns : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2)) (er : Error)
    (hcall : utils.count_key_entries kd d ns = fail er) :
    countClosure.call_once (d, ns) c = fail er := by
  sorry
