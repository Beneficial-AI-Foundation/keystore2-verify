import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.Service

/-!
# Spec theorems for `keystore2::service::{keystore2::service::KeystoreService}::count_num_entries`

`count_num_entries` resolves the namespace with `get_key_descriptor_for_lookup`, then counts
the distinct aliases of its entries on the thread's database. One spec theorem gives the outcome
of the method and one the error of its closure; the panics and the count that the closure intends
are separate statements.

Source: "keystore2/src/service.rs"
-/

/-! `count_num_entries` resolves the namespace as the listings do and runs a closure on the
thread-local database through `LocalKey::with` (see `ListEntries.lean`). The spec theorem of the
method gives its result from the outcome of the lookup and of `LocalKey::with`; under `DbWithSpec`
the outcome of `LocalKey::with` is that of the closure on the thread's database cell. The closure
statements give the count, or the error of the first phase that fails, from the contract for
`count_key_entries`, which states the intended count. -/

namespace keystore2.service.KeystoreService.count_num_entries.closure.Insts.CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultI32Error
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Service
open keystore2.android_system_keystore2.aidl.android.system.keystore2
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut

/-- **Spec theorem for `keystore2::service::{keystore2::service::KeystoreService}::count_num_entries::{impl core::ops::function::FnOnce<(&'_2 core::cell::RefCell<keystore2::database::KeystoreDB>,), core::result::Result<i32, anyhow::Error>> for keystore2::service::{keystore2::service::KeystoreService}::count_num_entries::{closure}<'_0, '_1>}::call_once`**

boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: if `count_key_entries` returns on the database `kd` behind the borrow of `db` for the
namespace `(domain, nspace)`, and its legacy read returns an error `e`, or that read succeeds and
`count_keys` returns an error `e` (`PhaseErr`), whose cause chain can be walked, the closure of
`count_num_entries` returns an error whose cause chain can be walked and whose root cause is that of
`e`: the first phase that fails decides the error, and the closure passes it on. With
`count_num_entries_spec` and `DbWithSpec` the method returns this error as it is. The database that
the count returns and the write-back of the borrow are discarded (idealisation I2).
Hypotheses: the outcomes of `borrow_mut` on `db` and of `deref_mut` of the borrow (`kd`); that
`count_key_entries` returns; the contract for `count_key_entries` (`CountKeyEntriesContract`, with
the observations `walks`, `root`, `legacy`, `dbCount` and `entries`); the phase error `e` and
`walks e`.
Intent: utils.rs:666-670 (the error of each phase is passed on with `?`); service.rs:319 (the
closure returns the result of `count_key_entries`). -/
@[step]
theorem call_once_spec
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbCount : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (hcount : CountKeyEntriesContract walks root legacy dbCount entries)
    (domain : Domain.Domain) (nspace : Std.I64)
    (db : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut db = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result Std.I32 anyhow.Error) (kd' : database.KeystoreDB)
    (hcall : utils.count_key_entries kd domain nspace = ok (r, kd'))
    (e : anyhow.Error) (herr : PhaseErr (legacy kd domain nspace) (dbCount kd domain nspace) e)
    (hwe : walks e) :
    call_once (domain, nspace) db
      ⦃ (result : core.result.Result Std.I32 anyhow.Error) =>
      ∃ e', result = .Err e' ∧ walks e' ∧ root e' = root e ⦄ := by
  sorry

end keystore2.service.KeystoreService.count_num_entries.closure.Insts.CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultI32Error

namespace keystore2.service.KeystoreService
open Aeneas Aeneas.Std Result
open keystore2.android_system_keystore2.aidl.android.system.keystore2
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore Keystore2Verify.Service
open count_num_entries.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultI32Error → countClosure

/-- **Spec theorem for `keystore2::service::{keystore2::service::KeystoreService}::count_num_entries`**

boundary(globals::DB): the statement pins the outcome of `DB` and the thread's database cell
`cell lk` behind it; which database the thread holds (its initialiser opens and cleans it up on the
first access of the thread, globals.rs:68-91) is ambient state that the model does not represent.
dropped write: on the path of the closure, the database that the count returns and the write-back
of the `RefCell` borrow of the cell `c` are discarded (idealisation I2, BD-028).
conditional: `count_num_entries` resolves the namespace with `get_key_descriptor_for_lookup` for
`(domain, namespace)`. If the lookup returns an error `e`, the result is `e`, returned as it is (the
`?` adds nothing); in the Rust source the database is not touched on this path. If the lookup gives
the descriptor `k`, the method runs its closure on the thread's database through `LocalKey::with`
on the key `DB`, for the domain and namespace of `k` (not the requested ones), and the result is
the outcome of `LocalKey::with`, `Ok v` or an error `e`, returned as it is (nothing is added).
With the contract for `get_key_descriptor_for_lookup` (`GetKeyDescriptorForLookupContract`, over
the calling uid `uid`, the outcomes `getInfo` and `listPerm` of the two permission checks, the
observation `walks` and the class `root`): when the lookup accepts and gives `k`
(`LookupResolves`), `DB` gives `lk` and the thread's database is the cell `c` (`cell lk = some c`),
the result is the outcome of the closure on `c` for the domain and namespace of `k` (under
`DbWithSpec`, the outcome of `LocalKey::with` on `lk` is that of the closure on `c`;
`call_once_spec`, `count_num_entries_closure_count`); when the lookup rejects (`LookupRejects`: a
domain other than `APP` and `SELINUX` gives `INVALID_ARGUMENT`; a failed `GetInfo` check that is
not a SELinux denial, or a failed `List` check after a denial, gives its root cause), the result is
an error with the root cause `rc`.
Hypotheses: the contract for `get_key_descriptor_for_lookup` with its observations; the lookup
returns (it does not panic, see `count_num_entries_lookup_fails`). Only when the lookup gives a
descriptor `k`: `DB` returns, the assumption about `LocalKey::with` (`DbWithSpec`, with the
observation `cell` of the thread's database cell), and `LocalKey::with` on `DB` returns (it does
not panic, see `count_num_entries_tls_panics` and `count_num_entries_closure_fails`).
Intent: the doc comment utils.rs:664; the test
`keystore2_list_entries_batched_with_long_aliases_success` (keystore2/tests/list_entries.rs:249).
Intent: service.rs:313, 319, 343 (the result of `DB.with` is returned as it is).
Intent: the tests `keystore2_get_number_of_entries_fails_perm_denied` and
`keystore2_get_number_of_entries_fails_invalid_arg` (keystore2/tests/list_entries.rs:671, 692);
service.rs:275-307. -/
@[step]
theorem count_num_entries_spec (self : service.KeystoreService) (domain : Domain.Domain)
    («namespace» : Std.I64)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (h_lookup : get_key_descriptor_for_lookup self domain «namespace» ⦃ fun _ => True ⦄)
    (h_db : ∀ k, get_key_descriptor_for_lookup self domain «namespace» = ok (.Ok k) →
      globals.DB ⦃ fun _ => True ⦄)
    (h_with : ∀ k lk, get_key_descriptor_for_lookup self domain «namespace» = ok (.Ok k) →
      globals.DB = ok lk →
      DbWithSpec cell ∧
      std.thread.local.LocalKey.with countClosure lk (k.domain, k.nspace) ⦃ fun _ => True ⦄) :
    count_num_entries self domain «namespace»
      ⦃ (result : core.result.Result Std.I32 anyhow.Error) =>
      (match result with
      | .Ok v => ∃ k lk, get_key_descriptor_for_lookup self domain «namespace» = ok (.Ok k) ∧
          globals.DB = ok lk ∧
          std.thread.local.LocalKey.with countClosure lk (k.domain, k.nspace) = ok (.Ok v)
      | .Err e => get_key_descriptor_for_lookup self domain «namespace» = ok (.Err e) ∨
          ∃ k lk, get_key_descriptor_for_lookup self domain «namespace» = ok (.Ok k) ∧
            globals.DB = ok lk ∧
            std.thread.local.LocalKey.with countClosure lk (k.domain, k.nspace) =
              ok (.Err e)) ∧
      (∀ k lk c, LookupResolves uid getInfo listPerm walks root domain «namespace» k →
        globals.DB = ok lk → cell lk = some c →
        countClosure.call_once (k.domain, k.nspace) c = ok result) ∧
      (∀ rc, LookupRejects uid getInfo listPerm walks root domain «namespace» rc →
        ∃ e, result = .Err e ∧ root e = rc) ⦄ := by
  sorry

end keystore2.service.KeystoreService

namespace Keystore2Verify.Service
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open android_system_keystore2.aidl.android.system.keystore2
open service.KeystoreService
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut
open service.KeystoreService.count_num_entries.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultI32Error → countClosure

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
