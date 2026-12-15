import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.Service
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorems for `keystore2::service::{keystore2::service::KeystoreService}::list_entries` and `list_entries_batched`

`list_entries` and `list_entries_batched` resolve the namespace with
`get_key_descriptor_for_lookup`, then list the entries of that namespace on the thread's
database, from the start or after a cursor alias. One spec theorem for each method gives its
outcome and one for each closure the error of the first phase that fails; the panics and the page
that the listing intends are separate statements.

Source: "keystore2/src/service.rs"
-/

/-! `list_entries` and `list_entries_batched` resolve the namespace with
`get_key_descriptor_for_lookup` and then run a closure on the thread-local database through
`LocalKey::with`. The spec theorems of the methods give their result from the outcome of the lookup
and of `LocalKey::with`. The other wrapper statements take the contract for the lookup
(`GetKeyDescriptorForLookupContract`) and the assumption about `with` (`DbWithSpec`, with the
observation `cell` of the thread's database cell): under it the outcome of `LocalKey::with` is that
of the closure on that cell. The closure statements (`call_once_spec`, `list_entries_closure_*`,
`list_entries_batched_closure_*`) give that outcome from the contract for `list_key_entries`, which
states the intended page and the error of the first phase that fails. The closures discard the
database that the listing returns and the write-back of their `RefCell` borrow (a dropped write,
idealisation I2). -/

namespace keystore2.service.KeystoreService.list_entries.closure.Insts.CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecKeyDescriptorError
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Service
open keystore2.android_system_keystore2.aidl.android.system.keystore2
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut

/-- **Spec theorem for `keystore2::service::{keystore2::service::KeystoreService}::list_entries::{impl core::ops::function::FnOnce<(&'_2 core::cell::RefCell<keystore2::database::KeystoreDB>,), core::result::Result<alloc::vec::Vec<android_system_keystore2::aidl::android::system::keystore2::KeyDescriptor::KeyDescriptor>, anyhow::Error>> for keystore2::service::{keystore2::service::KeystoreService}::list_entries::{closure}<'_0, '_1>}::call_once`**

boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: if `list_key_entries` returns on the database `kd` behind the borrow of `db` for the
namespace `(domain, nspace)`, and its legacy read returns an error `e`, or that read succeeds and
`list_past_alias` returns an error `e` (`PhaseErr`), whose cause chain can be walked, the closure of
`list_entries` returns an error whose cause chain can be walked and whose root cause is that of
`e`: the first phase that fails decides the error, and the closure passes it on. With
`list_entries_spec` and `DbWithSpec` the method returns this error as it is. The database that the
listing returns and the write-back of the borrow are discarded (idealisation I2).
Hypotheses: the outcomes of `borrow_mut` on `db` and of `deref_mut` of the borrow (`kd`); that
`list_key_entries` returns; the contract for `list_key_entries` (`ListKeyEntriesContract`, with the
observations `walks`, `root`, `legacy`, `dbList` and `entries`); the phase error `e` and `walks e`.
Intent: utils.rs:639-646 (the error of each phase is passed on with `?`); service.rs:313 (the
closure returns the result of `list_key_entries`). -/
@[step]
theorem call_once_spec
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbList : database.KeystoreDB → Domain.Domain → Std.I64 → Option Str →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (hlist : ListKeyEntriesContract walks root legacy dbList entries)
    (domain : Domain.Domain) (nspace : Std.I64)
    (db : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut db = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error)
    (kd' : database.KeystoreDB)
    (hcall : utils.list_key_entries kd domain nspace none = ok (r, kd'))
    (e : anyhow.Error)
    (herr : PhaseErr (legacy kd domain nspace) (dbList kd domain nspace none) e)
    (hwe : walks e) :
    call_once (domain, nspace) db
      ⦃ (result : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ walks e' ∧ root e' = root e ⦄ := by
  obtain ⟨e', he', hwe', hre'⟩ := hlist.2 kd domain nspace none r kd' e hcall herr hwe
  subst he'
  unfold call_once
  simp only [hb, bind_ok, uncurry_apply_pair, hd, hcall]
  exact Keystore2Verify.SpecStyle.spec_of_ok rfl ⟨e', rfl, hwe', hre'⟩

end keystore2.service.KeystoreService.list_entries.closure.Insts.CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecKeyDescriptorError

namespace keystore2.service.KeystoreService.list_entries_batched.closure.Insts.CoreOpsFunctionFnOnceTupleShared4RefCellKeystoreDBResultVecKeyDescriptorError
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Service
open keystore2.android_system_keystore2.aidl.android.system.keystore2
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut

/-- **Spec theorem for `keystore2::service::{keystore2::service::KeystoreService}::list_entries_batched::{impl core::ops::function::FnOnce<(&'_4 core::cell::RefCell<keystore2::database::KeystoreDB>,), core::result::Result<alloc::vec::Vec<android_system_keystore2::aidl::android::system::keystore2::KeyDescriptor::KeyDescriptor>, anyhow::Error>> for keystore2::service::{keystore2::service::KeystoreService}::list_entries_batched::{closure}<'_0, '_1, '_2, '_3>}::call_once`**

boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: if `list_key_entries` returns on the database `kd` behind the borrow of `db` for the
namespace `(domain, nspace)`, from the cursor `start_past_alias`, and its legacy read returns an
error `e`, or that read succeeds and `list_past_alias` returns an error `e` (`PhaseErr`), whose
cause chain can be walked, the closure of `list_entries_batched` returns an error whose cause chain
can be walked and whose root cause is that of `e`: the first phase that fails decides the error,
and the closure passes it on. With `list_entries_batched_spec` and `DbWithSpec` the method returns
this error as it is. The database that the listing returns and the write-back of the borrow are
discarded (idealisation I2).
Hypotheses: the outcomes of `borrow_mut` on `db` and of `deref_mut` of the borrow (`kd`); that
`list_key_entries` returns; the contract for `list_key_entries` (`ListKeyEntriesContract`, with the
observations `walks`, `root`, `legacy`, `dbList` and `entries`); the phase error `e` and `walks e`.
Intent: utils.rs:639-646 (the error of each phase is passed on with `?`); service.rs:343 (the
closure returns the result of `list_key_entries`). -/
@[step]
theorem call_once_spec
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (legacy : database.KeystoreDB → Domain.Domain → Std.I64 →
      Option (core.result.Result Unit anyhow.Error))
    (dbList : database.KeystoreDB → Domain.Domain → Std.I64 → Option Str →
      Option (core.result.Result Unit anyhow.Error))
    (entries : database.KeystoreDB → Domain.Domain → Std.I64 → List String)
    (hlist : ListKeyEntriesContract walks root legacy dbList entries)
    (domain : Domain.Domain) (nspace : Std.I64) (start_past_alias : Option Str)
    (db : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut db = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error)
    (kd' : database.KeystoreDB)
    (hcall : utils.list_key_entries kd domain nspace start_past_alias = ok (r, kd'))
    (e : anyhow.Error)
    (herr : PhaseErr (legacy kd domain nspace) (dbList kd domain nspace start_past_alias) e)
    (hwe : walks e) :
    call_once (domain, nspace, start_past_alias) db
      ⦃ (result : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ walks e' ∧ root e' = root e ⦄ := by
  obtain ⟨e', he', hwe', hre'⟩ := hlist.2 kd domain nspace start_past_alias r kd' e hcall herr hwe
  subst he'
  unfold call_once
  simp only [hb, bind_ok, uncurry_apply_pair, hd, hcall]
  exact Keystore2Verify.SpecStyle.spec_of_ok rfl ⟨e', rfl, hwe', hre'⟩

end keystore2.service.KeystoreService.list_entries_batched.closure.Insts.CoreOpsFunctionFnOnceTupleShared4RefCellKeystoreDBResultVecKeyDescriptorError

namespace keystore2.service.KeystoreService
open Aeneas Aeneas.Std Result
open keystore2.android_system_keystore2.aidl.android.system.keystore2
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore Keystore2Verify.Service
open list_entries.closure.Insts
  renaming
    CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecKeyDescriptorError → listClosure
open list_entries_batched.closure.Insts
  renaming
    CoreOpsFunctionFnOnceTupleShared4RefCellKeystoreDBResultVecKeyDescriptorError → batchClosure

/-- **Spec theorem for `keystore2::service::{keystore2::service::KeystoreService}::list_entries`**

boundary(globals::DB): the statement pins the outcome of `DB` and the thread's database cell
`cell lk` behind it; which database the thread holds (its initialiser opens and cleans it up on the
first access of the thread, globals.rs:68-91) is ambient state that the model does not represent.
dropped write: on the path of the closure, the database that the listing returns and the
write-back of the `RefCell` borrow of the cell `c` are discarded (idealisation I2, BD-028).
conditional: `list_entries` resolves the namespace with `get_key_descriptor_for_lookup` for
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
`call_once_spec`, `list_entries_closure_page`); when the lookup rejects (`LookupRejects`: a domain
other than `APP` and `SELINUX` gives `INVALID_ARGUMENT`; a failed `GetInfo` check that is not a
SELinux denial, or a failed `List` check after a denial, gives its root cause), the result is an
error with the root cause `rc`.
Hypotheses: the contract for `get_key_descriptor_for_lookup` with its observations; the lookup
returns (it does not panic, see `list_entries_lookup_fails`). Only when the lookup gives a
descriptor `k`: `DB` returns, the assumption about `LocalKey::with` (`DbWithSpec`, with the
observation `cell` of the thread's database cell), and `LocalKey::with` on `DB` returns (it does
not panic, see `list_entries_tls_panics` and `list_entries_closure_fails`).
Intent: the doc comment utils.rs:631-632; the test `keystore2_list_entries_success`
(keystore2/tests/list_entries.rs:53).
Intent: service.rs:313, 319, 343 (the result of `DB.with` is returned as it is).
Intent: the tests `keystore2_list_entries_fails_perm_denied` and
`keystore2_list_entries_fails_invalid_arg` (keystore2/tests/list_entries.rs:151, 172);
service.rs:275-307. -/
@[step]
theorem list_entries_spec (self : service.KeystoreService) (domain : Domain.Domain)
    («namespace» : Std.I64)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hcalls : ServiceLookupDispatchContract listClosure (fun k => (k.domain, k.nspace)) self domain
      «namespace» cell) :
    list_entries self domain «namespace»
      ⦃ (result : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error) =>
      ServiceLookupDispatchOutcome listClosure (fun k => (k.domain, k.nspace)) self domain
        «namespace» result ∧
      (∀ k lk c, LookupResolves uid getInfo listPerm walks root domain «namespace» k →
        globals.DB = ok lk → cell lk = some c →
        listClosure.call_once (k.domain, k.nspace) c = ok result) ∧
      (∀ rc, LookupRejects uid getInfo listPerm walks root domain «namespace» rc →
        ∃ e, result = .Err e ∧ root e = rc) ⦄ := by
  obtain ⟨r, hr, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hcalls.1
  cases r with
  | Ok k =>
    obtain ⟨lk, hlk, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp (hcalls.2.1 k hr)
    obtain ⟨hwith, hw_spec⟩ := hcalls.2.2 k lk hr hlk
    obtain ⟨res, hres, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hw_spec
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := res) ?_ ⟨?_, ?_, ?_⟩
    · unfold list_entries
      simp only [hr, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hlk, hres]
    · cases res with
      | Ok v => exact ⟨k, lk, hr, hlk, hres⟩
      | Err e => exact Or.inr ⟨k, lk, hr, hlk, hres⟩
    · intro k' lk' c hresolves hlk' hc
      have hk' := (hlook self domain «namespace»).1 k' hresolves
      rw [hr] at hk'
      obtain rfl := core.result.Result.Ok.inj (Result.ok_injective hk')
      rw [hlk] at hlk'
      obtain rfl := Result.ok_injective hlk'
      exact ((hwith.2.2.2.2.2.1 lk (k.domain, k.nspace)).2 c hc).symm.trans hres
    · intro rc hrej
      obtain ⟨e, he, _⟩ := (hlook self domain «namespace»).2 rc hrej
      rw [hr] at he
      exact nomatch Result.ok_injective he
  | Err e =>
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := .Err e) ?_ ⟨Or.inl hr, ?_, ?_⟩
    · unfold list_entries
      simp [hr, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · intro k lk c hresolves _ _
      have hk := (hlook self domain «namespace»).1 k hresolves
      rw [hr] at hk
      exact nomatch Result.ok_injective hk
    · intro rc hrej
      obtain ⟨e', he', hroot⟩ := (hlook self domain «namespace»).2 rc hrej
      rw [hr] at he'
      obtain rfl := core.result.Result.Err.inj (Result.ok_injective he')
      exact ⟨e, rfl, hroot⟩

/-- **Spec theorem for `keystore2::service::{keystore2::service::KeystoreService}::list_entries_batched`**

boundary(globals::DB): the statement pins the outcome of `DB` and the thread's database cell
`cell lk` behind it; which database the thread holds (its initialiser opens and cleans it up on the
first access of the thread, globals.rs:68-91) is ambient state that the model does not represent.
dropped write: on the path of the closure, the database that the listing returns and the
write-back of the `RefCell` borrow of the cell `c` are discarded (idealisation I2, BD-028).
conditional: `list_entries_batched` resolves the namespace with `get_key_descriptor_for_lookup`
for `(domain, namespace)`. If the lookup returns an error `e`, the result is `e`, returned as it is
(the `?` adds nothing); in the Rust source the database is not touched on this path. If the lookup
gives the descriptor `k`, the method runs its closure on the thread's database through
`LocalKey::with` on the key `DB`, for the domain and namespace of `k` (not the requested ones) and
the cursor `start_past_alias`, and the result is the outcome of `LocalKey::with`, `Ok v` or an
error `e`, returned as it is (nothing is added).
With the contract for `get_key_descriptor_for_lookup` (`GetKeyDescriptorForLookupContract`, over
the calling uid `uid`, the outcomes `getInfo` and `listPerm` of the two permission checks, the
observation `walks` and the class `root`): when the lookup accepts and gives `k`
(`LookupResolves`), `DB` gives `lk` and the thread's database is the cell `c` (`cell lk = some c`),
the result is the outcome of the closure on `c` for the domain and namespace of `k` and the cursor
(under `DbWithSpec`, the outcome of `LocalKey::with` on `lk` is that of the closure on `c`;
`call_once_spec`, `list_entries_batched_closure_page`); when the lookup rejects (`LookupRejects`: a
domain other than `APP` and `SELINUX` gives `INVALID_ARGUMENT`; a failed `GetInfo` check that is
not a SELinux denial, or a failed `List` check after a denial, gives its root cause), the result is
an error with the root cause `rc`.
Hypotheses: the contract for `get_key_descriptor_for_lookup` with its observations; the lookup
returns (it does not panic, see `list_entries_batched_lookup_fails`). Only when the lookup gives a
descriptor `k`: `DB` returns, the assumption about `LocalKey::with` (`DbWithSpec`, with the
observation `cell` of the thread's database cell), and `LocalKey::with` on `DB` returns (it does
not panic, see `list_entries_batched_tls_panics` and `list_entries_batched_closure_fails`).
Intent: the test `keystore2_list_entries_batched_with_long_aliases_success`
(keystore2/tests/list_entries.rs:249).
Intent: service.rs:313, 319, 343 (the result of `DB.with` is returned as it is).
Intent: the tests `keystore2_list_entries_batched_fails_perm_denied` and
`keystore2_list_entries_batched_fails_invalid_arg` (keystore2/tests/list_entries.rs:632, 655);
service.rs:275-307. -/
@[step]
theorem list_entries_batched_spec (self : service.KeystoreService) (domain : Domain.Domain)
    («namespace» : Std.I64) (start_past_alias : Option Str)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (cell : std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hcalls : ServiceLookupDispatchContract batchClosure
      (fun k => (k.domain, k.nspace, start_past_alias)) self domain «namespace» cell) :
    list_entries_batched self domain «namespace» start_past_alias
      ⦃ (result : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error) =>
      ServiceLookupDispatchOutcome batchClosure (fun k => (k.domain, k.nspace, start_past_alias))
        self domain «namespace» result ∧
      (∀ k lk c, LookupResolves uid getInfo listPerm walks root domain «namespace» k →
        globals.DB = ok lk → cell lk = some c →
        batchClosure.call_once (k.domain, k.nspace, start_past_alias) c = ok result) ∧
      (∀ rc, LookupRejects uid getInfo listPerm walks root domain «namespace» rc →
        ∃ e, result = .Err e ∧ root e = rc) ⦄ := by
  obtain ⟨r, hr, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hcalls.1
  cases r with
  | Ok k =>
    obtain ⟨lk, hlk, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp (hcalls.2.1 k hr)
    obtain ⟨hwith, hw_spec⟩ := hcalls.2.2 k lk hr hlk
    obtain ⟨res, hres, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hw_spec
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := res) ?_ ⟨?_, ?_, ?_⟩
    · unfold list_entries_batched
      simp only [hr, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hlk, hres]
    · cases res with
      | Ok v => exact ⟨k, lk, hr, hlk, hres⟩
      | Err e => exact Or.inr ⟨k, lk, hr, hlk, hres⟩
    · intro k' lk' c hresolves hlk' hc
      have hk' := (hlook self domain «namespace»).1 k' hresolves
      rw [hr] at hk'
      obtain rfl := core.result.Result.Ok.inj (Result.ok_injective hk')
      rw [hlk] at hlk'
      obtain rfl := Result.ok_injective hlk'
      exact ((hwith.2.2.2.2.2.2.1 lk (k.domain, k.nspace, start_past_alias)).2 c hc).symm.trans hres
    · intro rc hrej
      obtain ⟨e, he, _⟩ := (hlook self domain «namespace»).2 rc hrej
      rw [hr] at he
      exact nomatch Result.ok_injective he
  | Err e =>
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := .Err e) ?_ ⟨Or.inl hr, ?_, ?_⟩
    · unfold list_entries_batched
      simp [hr, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · intro k lk c hresolves _ _
      have hk := (hlook self domain «namespace»).1 k hresolves
      rw [hr] at hk
      exact nomatch Result.ok_injective hk
    · intro rc hrej
      obtain ⟨e', he', hroot⟩ := (hlook self domain «namespace»).2 rc hrej
      rw [hr] at he'
      obtain rfl := core.result.Result.Err.inj (Result.ok_injective he')
      exact ⟨e, rfl, hroot⟩

end keystore2.service.KeystoreService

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
  unfold list_entries
  simp [hlook]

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
  have hk := (hlook self domain ns).1 k hres
  have hw := (hwith.2.2.2.2.2.1 lk (k.domain, k.nspace)).1 hcell
  unfold list_entries
  simp [hk, core.result.Result.Insts.CoreOpsTry.branch, hdb, hw]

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
  have hk := (hlook self domain ns).1 k hres
  have hw := (hwith.2.2.2.2.2.1 lk (k.domain, k.nspace)).2 c hcell
  unfold list_entries
  simp [hk, core.result.Result.Insts.CoreOpsTry.branch, hdb, hw, hcl]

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
  unfold list_entries_batched
  simp [hlook]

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
  have hk := (hlook self domain ns).1 k hres
  have hw := (hwith.2.2.2.2.2.2.1 lk (k.domain, k.nspace, start_past_alias)).1 hcell
  unfold list_entries_batched
  simp [hk, core.result.Result.Insts.CoreOpsTry.branch, hdb, hw]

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
  have hk := (hlook self domain ns).1 k hres
  have hw := (hwith.2.2.2.2.2.2.1 lk (k.domain, k.nspace, start_past_alias)).2 c hcell
  unfold list_entries_batched
  simp [hk, core.result.Result.Insts.CoreOpsTry.branch, hdb, hw, hcl]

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
  unfold list_entries.closure.Insts.CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecKeyDescriptorError.call_once at hcl
  simp [hb, hd] at hcl
  cases hcall : utils.list_key_entries kd d ns none with
  | ret p =>
    rcases p with ⟨r, kd'⟩
    simp [hcall] at hcl
    subst hcl
    exact hlist.1 kd d ns none v kd' hcall
  | vis _ _ => simp [hcall] at hcl
  | div => simp [hcall] at hcl

/-- dropped write: the closure of `list_entries` panics when the database cell `c` is already
borrowed (`RefCell::borrow_mut` panics with `BorrowMutError`, service.rs:313); this happens only if
the closure runs inside another borrow of the same cell on this thread. The write-back of the borrow
is discarded by the translation (idealisation I2). Hypothesis: the outcome of `borrow_mut` on `c`.
Intent: `RefCell::borrow_mut` panics on a cell that is already borrowed (core/src/cell.rs). -/
theorem list_entries_closure_borrow_panics (d : Domain.Domain) (ns : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = fail Error.panic) :
    listClosure.call_once (d, ns) c = fail Error.panic := by
  unfold list_entries.closure.Insts.CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecKeyDescriptorError.call_once
  simp [hb]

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
  unfold list_entries.closure.Insts.CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecKeyDescriptorError.call_once
  simp [hb, hd, hcall]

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
  unfold list_entries_batched.closure.Insts.CoreOpsFunctionFnOnceTupleShared4RefCellKeystoreDBResultVecKeyDescriptorError.call_once at hcl
  simp [hb, hd] at hcl
  cases hcall : utils.list_key_entries kd d ns cursor with
  | ret p =>
    rcases p with ⟨r, kd'⟩
    simp [hcall] at hcl
    subst hcl
    exact hlist.1 kd d ns cursor v kd' hcall
  | vis _ _ => simp [hcall] at hcl
  | div => simp [hcall] at hcl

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
  unfold list_entries_batched.closure.Insts.CoreOpsFunctionFnOnceTupleShared4RefCellKeystoreDBResultVecKeyDescriptorError.call_once
  simp [hb]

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
  unfold list_entries_batched.closure.Insts.CoreOpsFunctionFnOnceTupleShared4RefCellKeystoreDBResultVecKeyDescriptorError.call_once
  simp [hb, hd, hcall]
