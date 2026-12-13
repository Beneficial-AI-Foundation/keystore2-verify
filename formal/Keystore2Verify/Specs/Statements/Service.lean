import Keystore2Verify.Proofs.Service.ListEntries
import Keystore2Verify.Proofs.Service.CountNumEntries
import Keystore2Verify.Proofs.Service.GetSupplementaryAttestationInfo

namespace keystore2.service.KeystoreService.list_entries.closure.Insts.CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecKeyDescriptorError
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Service
open keystore2.android_system_keystore2.aidl.android.system.keystore2
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut

recall call_once_spec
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
      ∃ e', result = .Err e' ∧ walks e' ∧ root e' = root e ⦄

end keystore2.service.KeystoreService.list_entries.closure.Insts.CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecKeyDescriptorError

namespace keystore2.service.KeystoreService.list_entries_batched.closure.Insts.CoreOpsFunctionFnOnceTupleShared4RefCellKeystoreDBResultVecKeyDescriptorError
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Service
open keystore2.android_system_keystore2.aidl.android.system.keystore2
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut

recall call_once_spec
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
      ∃ e', result = .Err e' ∧ walks e' ∧ root e' = root e ⦄

end keystore2.service.KeystoreService.list_entries_batched.closure.Insts.CoreOpsFunctionFnOnceTupleShared4RefCellKeystoreDBResultVecKeyDescriptorError

namespace keystore2.service.KeystoreService.count_num_entries.closure.Insts.CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultI32Error
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Service
open keystore2.android_system_keystore2.aidl.android.system.keystore2
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut

recall call_once_spec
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
      ∃ e', result = .Err e' ∧ walks e' ∧ root e' = root e ⦄

end keystore2.service.KeystoreService.count_num_entries.closure.Insts.CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultI32Error

namespace keystore2.service.KeystoreService
open Aeneas Aeneas.Std Result
open keystore2.android_system_keystore2.aidl.android.system.keystore2
open list_entries.closure.Insts
  renaming
    CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultVecKeyDescriptorError → listClosure
open list_entries_batched.closure.Insts
  renaming
    CoreOpsFunctionFnOnceTupleShared4RefCellKeystoreDBResultVecKeyDescriptorError → batchClosure
open count_num_entries.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared2RefCellKeystoreDBResultI32Error → countClosure
open Keystore2Verify.Externals Keystore2Verify.AttestationKeyUtils
open Keystore2Verify.ExternalsMore Keystore2Verify.Service
open Keystore2Verify.Permission (invalidArgumentError)
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open keystore2.std.sync.poison.rwlock

recall list_entries_spec (self : service.KeystoreService) (domain : Domain.Domain)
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
      std.thread.local.LocalKey.with listClosure lk (k.domain, k.nspace) ⦃ fun _ => True ⦄) :
    list_entries self domain «namespace»
      ⦃ (result : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error) =>
      (match result with
      | .Ok v => ∃ k lk, get_key_descriptor_for_lookup self domain «namespace» = ok (.Ok k) ∧
          globals.DB = ok lk ∧
          std.thread.local.LocalKey.with listClosure lk (k.domain, k.nspace) = ok (.Ok v)
      | .Err e => get_key_descriptor_for_lookup self domain «namespace» = ok (.Err e) ∨
          ∃ k lk, get_key_descriptor_for_lookup self domain «namespace» = ok (.Ok k) ∧
            globals.DB = ok lk ∧
            std.thread.local.LocalKey.with listClosure lk (k.domain, k.nspace) =
              ok (.Err e)) ∧
      (∀ k lk c, LookupResolves uid getInfo listPerm walks root domain «namespace» k →
        globals.DB = ok lk → cell lk = some c →
        listClosure.call_once (k.domain, k.nspace) c = ok result) ∧
      (∀ rc, LookupRejects uid getInfo listPerm walks root domain «namespace» rc →
        ∃ e, result = .Err e ∧ root e = rc) ⦄

recall list_entries_batched_spec (self : service.KeystoreService) (domain : Domain.Domain)
    («namespace» : Std.I64) (start_past_alias : Option Str)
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
      std.thread.local.LocalKey.with batchClosure lk (k.domain, k.nspace, start_past_alias)
        ⦃ fun _ => True ⦄) :
    list_entries_batched self domain «namespace» start_past_alias
      ⦃ (result : core.result.Result (alloc.vec.Vec KeyDescriptor.KeyDescriptor) anyhow.Error) =>
      (match result with
      | .Ok v => ∃ k lk, get_key_descriptor_for_lookup self domain «namespace» = ok (.Ok k) ∧
          globals.DB = ok lk ∧
          std.thread.local.LocalKey.with batchClosure lk (k.domain, k.nspace, start_past_alias) =
            ok (.Ok v)
      | .Err e => get_key_descriptor_for_lookup self domain «namespace» = ok (.Err e) ∨
          ∃ k lk, get_key_descriptor_for_lookup self domain «namespace» = ok (.Ok k) ∧
            globals.DB = ok lk ∧
            std.thread.local.LocalKey.with batchClosure lk
              (k.domain, k.nspace, start_past_alias) = ok (.Err e)) ∧
      (∀ k lk c, LookupResolves uid getInfo listPerm walks root domain «namespace» k →
        globals.DB = ok lk → cell lk = some c →
        batchClosure.call_once (k.domain, k.nspace, start_past_alias) c = ok result) ∧
      (∀ rc, LookupRejects uid getInfo listPerm walks root domain «namespace» rc →
        ∃ e, result = .Err e ∧ root e = rc) ⦄

recall count_num_entries_spec (self : service.KeystoreService) (domain : Domain.Domain)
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
        ∃ e, result = .Err e ∧ root e = rc) ⦄

recall get_supplementary_attestation_info_spec (root : anyhow.Error → ErrRoot)
    (self : service.KeystoreService) (tag : Tag.Tag)
    (hfmt : AllocFmtFormatSpec) (hks : KsCtxAssumption root (alloc.vec.Vec Std.U8))
    (h_info : tag = (-1879047468)#i32 → globals.ENCODED_MODULE_INFO ⦃ fun _ => True ⦄)
    (h_read : ∀ rl, tag = (-1879047468)#i32 → globals.ENCODED_MODULE_INFO = ok rl →
      RwLock.read rl ⦃ (r : core.result.Result (RwLockReadGuard (Option (alloc.vec.Vec Std.U8)))
        (std.sync.poison.PoisonError (RwLockReadGuard (Option (alloc.vec.Vec Std.U8))))) =>
        ∃ g, r = .Ok g ⦄)
    (h_deref : ∀ rl g, tag = (-1879047468)#i32 → globals.ENCODED_MODULE_INFO = ok rl →
      RwLock.read rl = ok (.Ok g) →
      RwLockReadGuard.Insts.CoreOpsDerefDeref.deref g ⦃ fun _ => True ⦄)
    (h_rest : ∀ rl g o, tag = (-1879047468)#i32 → globals.ENCODED_MODULE_INFO = ok rl →
      RwLock.read rl = ok (.Ok g) → RwLockReadGuard.Insts.CoreOpsDerefDeref.deref g = ok o →
      Keystore2Verify.ExternalsMore.OptionBytesCloneSpec ∧
      ResponseCode.ResponseCode.INFO_NOT_AVAILABLE ⦃ fun _ => True ⦄ ∧
      CoreFmtArgumentsFromStrNonconstSpec) :
    get_supplementary_attestation_info self tag
      ⦃ (result : core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) =>
      match result with
      | .Ok v => tag = (-1879047468)#i32 ∧ ∃ rl g, globals.ENCODED_MODULE_INFO = ok rl ∧
          RwLock.read rl = ok (.Ok g) ∧
          RwLockReadGuard.Insts.CoreOpsDerefDeref.deref g = ok (some v)
      | .Err e =>
          (tag ≠ (-1879047468)#i32 ∧ root e = ErrRoot.ks invalidArgumentError) ∨
          (tag = (-1879047468)#i32 ∧ ∃ rl g rc, globals.ENCODED_MODULE_INFO = ok rl ∧
            RwLock.read rl = ok (.Ok g) ∧
            RwLockReadGuard.Insts.CoreOpsDerefDeref.deref g = ok none ∧
            ResponseCode.ResponseCode.INFO_NOT_AVAILABLE = ok rc ∧
            root e = ErrRoot.ks (error.Error.Rc rc)) ⦄

end keystore2.service.KeystoreService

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

recall get_supplementary_attestation_info_poisoned (self : service.KeystoreService)
    (rl : RwLock (Option (alloc.vec.Vec Std.U8))) (hrl : globals.ENCODED_MODULE_INFO = ok rl)
    (pe : std.sync.poison.PoisonError (RwLockReadGuard (Option (alloc.vec.Vec Std.U8))))
    (hread : RwLock.read rl = ok (.Err pe)) :
    getSupp self (-1879047468)#i32 = fail Error.panic

end GetSupplementaryAttestationInfo

end Keystore2Verify.Service
