import Keystore2Verify.Proofs.Service.ListEntries
import Keystore2Verify.Proofs.Service.CountNumEntries
import Keystore2Verify.Proofs.Service.GetSupplementaryAttestationInfo

namespace Keystore2Verify.Service

section ListEntries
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

recall list_entries_ok (self : service.KeystoreService) (domain : Domain.Domain)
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
    list_entries self domain ns = ok (.Ok v)

recall list_entries_downstream_err (self : service.KeystoreService) (domain : Domain.Domain)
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
    ∃ e', list_entries self domain ns = ok (.Err e') ∧ root e' = root e

recall list_entries_lookup_err (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (rc : ErrRoot) (hrej : LookupRejects uid getInfo listPerm walks root domain ns rc) :
    ∃ e', list_entries self domain ns = ok (.Err e') ∧ root e' = rc

recall list_entries_lookup_fails (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64) (er : Error)
    (hlook : service.KeystoreService.get_key_descriptor_for_lookup self domain ns = fail er) :
    list_entries self domain ns = fail er

recall list_entries_tls_panics (self : service.KeystoreService) (domain : Domain.Domain)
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
    list_entries self domain ns = fail Error.panic

recall list_entries_closure_fails (self : service.KeystoreService) (domain : Domain.Domain)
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
    list_entries self domain ns = fail er

recall list_entries_batched_ok (self : service.KeystoreService) (domain : Domain.Domain)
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
    list_entries_batched self domain ns start_past_alias = ok (.Ok v)

recall list_entries_batched_downstream_err (self : service.KeystoreService)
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
      root e' = root e

recall list_entries_batched_lookup_err (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64) (start_past_alias : Option Str)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (rc : ErrRoot) (hrej : LookupRejects uid getInfo listPerm walks root domain ns rc) :
    ∃ e', list_entries_batched self domain ns start_past_alias = ok (.Err e') ∧
      root e' = rc

recall list_entries_batched_lookup_fails (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64) (start_past_alias : Option Str) (er : Error)
    (hlook : service.KeystoreService.get_key_descriptor_for_lookup self domain ns = fail er) :
    list_entries_batched self domain ns start_past_alias = fail er

recall list_entries_batched_tls_panics (self : service.KeystoreService) (domain : Domain.Domain)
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
    list_entries_batched self domain ns start_past_alias = fail Error.panic

recall list_entries_batched_closure_fails (self : service.KeystoreService) (domain : Domain.Domain)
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
    list_entries_batched self domain ns start_past_alias = fail er

recall list_entries_closure_page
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
    IntendedPage (entries kd d ns) d ns none v.val

recall list_entries_closure_err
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
    ∃ e', listClosure.call_once (d, ns) c = ok (.Err e') ∧ walks e' ∧ root e' = root e

recall list_entries_closure_borrow_panics (d : Domain.Domain) (ns : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = fail Error.panic) :
    listClosure.call_once (d, ns) c = fail Error.panic

recall list_entries_closure_listing_fails (d : Domain.Domain) (ns : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2)) (er : Error)
    (hcall : utils.list_key_entries kd d ns none = fail er) :
    listClosure.call_once (d, ns) c = fail er

recall list_entries_batched_closure_page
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
    IntendedPage (entries kd d ns) d ns cursor v.val

recall list_entries_batched_closure_err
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
      root e' = root e

recall list_entries_batched_closure_borrow_panics (d : Domain.Domain) (ns : Std.I64)
    (cursor : Option Str)
    (c : core.cell.RefCell database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = fail Error.panic) :
    batchClosure.call_once (d, ns, cursor) c = fail Error.panic

recall list_entries_batched_closure_listing_fails (d : Domain.Domain) (ns : Std.I64)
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
    batchClosure.call_once (d, ns, cursor) c = fail er

end ListEntries

section CountNumEntries
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open android_system_keystore2.aidl.android.system.keystore2
open service.KeystoreService
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut
open service.KeystoreService.count_num_entries.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultI32Error → countClosure

recall count_num_entries_ok (self : service.KeystoreService) (domain : Domain.Domain)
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
    count_num_entries self domain ns = ok (.Ok v)

recall count_num_entries_downstream_err (self : service.KeystoreService) (domain : Domain.Domain)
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
    ∃ e', count_num_entries self domain ns = ok (.Err e') ∧ root e' = root e

recall count_num_entries_lookup_err (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64)
    (uid : Std.U32)
    (getInfo : KeyDescriptor.KeyDescriptor → core.result.Result Unit anyhow.Error)
    (listPerm : core.result.Result Unit anyhow.Error) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hlook : GetKeyDescriptorForLookupContract uid getInfo listPerm walks root)
    (rc : ErrRoot) (hrej : LookupRejects uid getInfo listPerm walks root domain ns rc) :
    ∃ e', count_num_entries self domain ns = ok (.Err e') ∧ root e' = rc

recall count_num_entries_lookup_fails (self : service.KeystoreService) (domain : Domain.Domain)
    (ns : Std.I64) (er : Error)
    (hlook : service.KeystoreService.get_key_descriptor_for_lookup self domain ns = fail er) :
    count_num_entries self domain ns = fail er

recall count_num_entries_tls_panics (self : service.KeystoreService) (domain : Domain.Domain)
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
    count_num_entries self domain ns = fail Error.panic

recall count_num_entries_closure_fails (self : service.KeystoreService) (domain : Domain.Domain)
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
    count_num_entries self domain ns = fail er

recall count_num_entries_closure_count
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
    n.val = (entries kd d ns).dedup.length

recall count_num_entries_closure_err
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
    ∃ e', countClosure.call_once (d, ns) c = ok (.Err e') ∧ walks e' ∧ root e' = root e

recall count_num_entries_closure_borrow_panics (d : Domain.Domain) (ns : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = fail Error.panic) :
    countClosure.call_once (d, ns) c = fail Error.panic

recall count_num_entries_closure_counting_fails (d : Domain.Domain) (ns : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2)) (er : Error)
    (hcall : utils.count_key_entries kd d ns = fail er) :
    countClosure.call_once (d, ns) c = fail er

end CountNumEntries

section GetSupplementaryAttestationInfo
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.AttestationKeyUtils
open Keystore2Verify.Permission (invalidArgumentError)
open android_system_keystore2.aidl.android.system.keystore2
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open service.KeystoreService renaming get_supplementary_attestation_info → getSupp
open std.sync.poison.rwlock

recall get_supplementary_attestation_info_other (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hks : KsCtxAssumption root (alloc.vec.Vec Std.U8))
    (self : service.KeystoreService) (tag : Tag.Tag) (h : tag ≠ (-1879047468)#i32) :
    ∃ e, getSupp self tag = ok (.Err e) ∧ root e = ErrRoot.ks invalidArgumentError

recall get_supplementary_attestation_info_poisoned (self : service.KeystoreService)
    (rl : RwLock (Option (alloc.vec.Vec Std.U8))) (hrl : globals.ENCODED_MODULE_INFO = ok rl)
    (pe : std.sync.poison.PoisonError (RwLockReadGuard (Option (alloc.vec.Vec Std.U8))))
    (hread : RwLock.read rl = ok (.Err pe)) :
    getSupp self (-1879047468)#i32 = fail Error.panic

recall get_supplementary_attestation_info_some (root : anyhow.Error → ErrRoot)
    (hks : KsCtxAssumption root (alloc.vec.Vec Std.U8)) (hclone : ExternalsMore.OptionBytesCloneSpec)
    (self : service.KeystoreService)
    (rl : RwLock (Option (alloc.vec.Vec Std.U8))) (hrl : globals.ENCODED_MODULE_INFO = ok rl)
    (g : RwLockReadGuard (Option (alloc.vec.Vec Std.U8))) (hread : RwLock.read rl = ok (.Ok g))
    (v : alloc.vec.Vec Std.U8)
    (hderef : RwLockReadGuard.Insts.CoreOpsDerefDeref.deref g = ok (some v))
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (rc : ResponseCode.ResponseCode)
    (hrc : ResponseCode.ResponseCode.INFO_NOT_AVAILABLE = ok rc) :
    getSupp self (-1879047468)#i32 = ok (.Ok v)

recall get_supplementary_attestation_info_none (root : anyhow.Error → ErrRoot)
    (hks : KsCtxAssumption root (alloc.vec.Vec Std.U8)) (hclone : ExternalsMore.OptionBytesCloneSpec)
    (self : service.KeystoreService)
    (rl : RwLock (Option (alloc.vec.Vec Std.U8))) (hrl : globals.ENCODED_MODULE_INFO = ok rl)
    (g : RwLockReadGuard (Option (alloc.vec.Vec Std.U8))) (hread : RwLock.read rl = ok (.Ok g))
    (hderef : RwLockReadGuard.Insts.CoreOpsDerefDeref.deref g = ok none)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hK : InfoNotAvailableSpec) :
    ∃ e, getSupp self (-1879047468)#i32 = ok (.Err e) ∧
      root e = ErrRoot.ks (error.Error.Rc 28#i32)

end GetSupplementaryAttestationInfo

end Keystore2Verify.Service
