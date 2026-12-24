/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.AuditLog.KeyOwner
import Keystore2Verify.Proofs.AuditLog.LogKeyGenerated
import Keystore2Verify.Proofs.AuditLog.LogKeyImported
import Keystore2Verify.Proofs.AuditLog.LogKeyDeleted

/-!
# Exported statements for `AuditLog`

The statements of `Proofs/AuditLog/`, restated with `recall`.
-/

namespace keystore2.audit_log
open Aeneas Aeneas.Std Result
open android_system_keystore2.aidl.android.system.keystore2
open Keystore2Verify.Externals
open Keystore2Verify.AuditLog

recall key_owner_spec (domain : Domain.Domain) (nspace : Std.I64) (uid : Std.I32)
    (hcmp : domain ≠ 0#i32 → domain ≠ 2#i32 → LogLevelPartialCmpSpec)
    (hmax : domain ≠ 0#i32 → domain ≠ 2#i32 → LogMaxLevelSpec)
    (hloc : domain ≠ 0#i32 → domain ≠ 2#i32 → LogLocSpec)
    (hlog : domain ≠ 0#i32 → domain ≠ 2#i32 → LogPrivateApiLogSpec) :
    key_owner domain nspace uid ⦃ (result : Std.I32) =>
      (domain = 0#i32 → result = uid) ∧
      (domain = 2#i32 → result.bv = nspace.bv.setWidth 32 ||| 0x80000000#32 ∧ result.val < 0) ∧
      (domain ≠ 0#i32 → domain ≠ 2#i32 → result = 0#i32) ⦄

/-- info: 'keystore2.audit_log.key_owner_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 log.Metadata,
 log.Record,
 log.max_level,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 core.panic.location.Location,
 key_owner_spec._native.bv_decide.ax_1_13,
 key_owner_spec._native.bv_decide.ax_1_18,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log,
 Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms key_owner_spec

recall log_key_generated_spec (key : KeyDescriptor.KeyDescriptor)
    (calling_app : Std.U32) (success : Bool)
    (obs : AuditEnqueueObs) (occ : Nat)
    (hc : LogKeyEventContract obs occ)
    (hocc : HasCallArgs obs occ 210024#u32 key calling_app success)
    (hcmp : key.domain ≠ 0#i32 → key.domain ≠ 2#i32 → LogLevelPartialCmpSpec)
    (hmax : key.domain ≠ 0#i32 → key.domain ≠ 2#i32 → LogMaxLevelSpec)
    (hloc : key.domain ≠ 0#i32 → key.domain ≠ 2#i32 → LogLocSpec)
    (hlog : key.domain ≠ 0#i32 → key.domain ≠ 2#i32 → LogPrivateApiLogSpec)
    (hret : log_key_event 210024#u32 key calling_app success ⦃ fun _ => True ⦄) :
    log_key_generated key calling_app success ⦃ (result : Unit) =>
      result = () ∧
      ∃ o : Std.I32,
        (key.domain = 0#i32 → o.bv = calling_app.bv) ∧
        (key.domain = 2#i32 →
          o.bv = key.nspace.bv.setWidth 32 ||| 0x80000000#32 ∧ o.val < 0) ∧
        (key.domain ≠ 0#i32 → key.domain ≠ 2#i32 → o = 0#i32) ∧
        FreshAuditEnqueue obs occ 210024#u32 key calling_app success o ⦄

/-- info: 'keystore2.audit_log.log_key_generated_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 log_key_event,
 log.Metadata,
 log.Record,
 log.max_level,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 core.panic.location.Location,
 key_owner_spec._native.bv_decide.ax_1_13,
 key_owner_spec._native.bv_decide.ax_1_18,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log,
 Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms log_key_generated_spec

recall log_key_imported_spec (key : KeyDescriptor.KeyDescriptor)
    (calling_app : Std.U32) (success : Bool)
    (obs : AuditEnqueueObs) (occ : Nat)
    (hc : LogKeyEventContract obs occ)
    (hocc : HasCallArgs obs occ 210025#u32 key calling_app success)
    (hcmp : key.domain ≠ 0#i32 → key.domain ≠ 2#i32 → LogLevelPartialCmpSpec)
    (hmax : key.domain ≠ 0#i32 → key.domain ≠ 2#i32 → LogMaxLevelSpec)
    (hloc : key.domain ≠ 0#i32 → key.domain ≠ 2#i32 → LogLocSpec)
    (hlog : key.domain ≠ 0#i32 → key.domain ≠ 2#i32 → LogPrivateApiLogSpec)
    (hret : log_key_event 210025#u32 key calling_app success ⦃ fun _ => True ⦄) :
    log_key_imported key calling_app success ⦃ (result : Unit) =>
      result = () ∧
      ∃ o : Std.I32,
        (key.domain = 0#i32 → o.bv = calling_app.bv) ∧
        (key.domain = 2#i32 →
          o.bv = key.nspace.bv.setWidth 32 ||| 0x80000000#32 ∧ o.val < 0) ∧
        (key.domain ≠ 0#i32 → key.domain ≠ 2#i32 → o = 0#i32) ∧
        FreshAuditEnqueue obs occ 210025#u32 key calling_app success o ⦄

/-- info: 'keystore2.audit_log.log_key_imported_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 log_key_event,
 log.Metadata,
 log.Record,
 log.max_level,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 core.panic.location.Location,
 key_owner_spec._native.bv_decide.ax_1_13,
 key_owner_spec._native.bv_decide.ax_1_18,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log,
 Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms log_key_imported_spec

recall log_key_deleted_spec (key : KeyDescriptor.KeyDescriptor)
    (calling_app : Std.U32) (success : Bool)
    (obs : AuditEnqueueObs) (occ : Nat)
    (hc : LogKeyEventContract obs occ)
    (hocc : HasCallArgs obs occ 210026#u32 key calling_app success)
    (hcmp : key.domain ≠ 0#i32 → key.domain ≠ 2#i32 → LogLevelPartialCmpSpec)
    (hmax : key.domain ≠ 0#i32 → key.domain ≠ 2#i32 → LogMaxLevelSpec)
    (hloc : key.domain ≠ 0#i32 → key.domain ≠ 2#i32 → LogLocSpec)
    (hlog : key.domain ≠ 0#i32 → key.domain ≠ 2#i32 → LogPrivateApiLogSpec)
    (hret : log_key_event 210026#u32 key calling_app success ⦃ fun _ => True ⦄) :
    log_key_deleted key calling_app success ⦃ (result : Unit) =>
      result = () ∧
      ∃ o : Std.I32,
        (key.domain = 0#i32 → o.bv = calling_app.bv) ∧
        (key.domain = 2#i32 →
          o.bv = key.nspace.bv.setWidth 32 ||| 0x80000000#32 ∧ o.val < 0) ∧
        (key.domain ≠ 0#i32 → key.domain ≠ 2#i32 → o = 0#i32) ∧
        FreshAuditEnqueue obs occ 210026#u32 key calling_app success o ⦄

/-- info: 'keystore2.audit_log.log_key_deleted_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 log_key_event,
 log.Metadata,
 log.Record,
 log.max_level,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 core.panic.location.Location,
 key_owner_spec._native.bv_decide.ax_1_13,
 key_owner_spec._native.bv_decide.ax_1_18,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log,
 Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms log_key_deleted_spec

end keystore2.audit_log

namespace Keystore2Verify.AuditLog

section LogKeyGenerated
open Aeneas Aeneas.Std Result keystore2
open android_system_keystore2.aidl.android.system.keystore2

recall log_key_generated_eq_log_key_event (key : KeyDescriptor.KeyDescriptor)
    (calling_app : Std.U32) (success : Bool) :
    audit_log.log_key_generated key calling_app success =
      audit_log.log_key_event audit_log.TAG_KEY_GENERATED key calling_app success ∧
    audit_log.TAG_KEY_GENERATED = 210024#u32

/-- info: 'Keystore2Verify.AuditLog.log_key_generated_eq_log_key_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 audit_log.log_key_event] -/
#guard_msgs (whitespace := lax) in
#print axioms log_key_generated_eq_log_key_event

recall log_key_generated_event (obs : AuditEnqueueObs) (occ : Nat)
    (hc : LogKeyEventContract obs occ)
    (key : KeyDescriptor.KeyDescriptor) (calling_app : Std.U32) (success : Bool)
    (hocc : HasCallArgs obs occ 210024#u32 key calling_app success)
    (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32) (c o : Std.I32)
    (hcast : c.bv = calling_app.bv) (ho : audit_log.key_owner key.domain key.nspace c = ok o) :
    (audit_log.log_key_generated key calling_app success = ok () →
      FreshAuditEnqueue obs occ 210024#u32 key calling_app success o) ∧
    (∀ e, audit_log.log_key_generated key calling_app success = fail e → e = Error.panic)

/-- info: 'Keystore2Verify.AuditLog.log_key_generated_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 audit_log.log_key_event,
 log.Metadata,
 log.Record,
 log.max_level,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 core.panic.location.Location,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log,
 Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms log_key_generated_event

end LogKeyGenerated

section LogKeyImported
open Aeneas Aeneas.Std Result keystore2
open android_system_keystore2.aidl.android.system.keystore2

recall log_key_imported_eq_log_key_event (key : KeyDescriptor.KeyDescriptor)
    (calling_app : Std.U32) (success : Bool) :
    audit_log.log_key_imported key calling_app success =
      audit_log.log_key_event audit_log.TAG_KEY_IMPORTED key calling_app success ∧
    audit_log.TAG_KEY_IMPORTED = 210025#u32

/-- info: 'Keystore2Verify.AuditLog.log_key_imported_eq_log_key_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 audit_log.log_key_event] -/
#guard_msgs (whitespace := lax) in
#print axioms log_key_imported_eq_log_key_event

recall log_key_imported_event (obs : AuditEnqueueObs) (occ : Nat)
    (hc : LogKeyEventContract obs occ)
    (key : KeyDescriptor.KeyDescriptor) (calling_app : Std.U32) (success : Bool)
    (hocc : HasCallArgs obs occ 210025#u32 key calling_app success)
    (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32) (c o : Std.I32)
    (hcast : c.bv = calling_app.bv) (ho : audit_log.key_owner key.domain key.nspace c = ok o) :
    (audit_log.log_key_imported key calling_app success = ok () →
      FreshAuditEnqueue obs occ 210025#u32 key calling_app success o) ∧
    (∀ e, audit_log.log_key_imported key calling_app success = fail e → e = Error.panic)

/-- info: 'Keystore2Verify.AuditLog.log_key_imported_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 audit_log.log_key_event,
 log.Metadata,
 log.Record,
 log.max_level,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 core.panic.location.Location,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log,
 Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms log_key_imported_event

end LogKeyImported

section LogKeyDeleted
open Aeneas Aeneas.Std Result keystore2
open android_system_keystore2.aidl.android.system.keystore2

recall log_key_deleted_eq_log_key_event (key : KeyDescriptor.KeyDescriptor)
    (calling_app : Std.U32) (success : Bool) :
    audit_log.log_key_deleted key calling_app success =
      audit_log.log_key_event audit_log.TAG_KEY_DESTROYED key calling_app success ∧
    audit_log.TAG_KEY_DESTROYED = 210026#u32

/-- info: 'Keystore2Verify.AuditLog.log_key_deleted_eq_log_key_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 audit_log.log_key_event] -/
#guard_msgs (whitespace := lax) in
#print axioms log_key_deleted_eq_log_key_event

recall log_key_deleted_event (obs : AuditEnqueueObs) (occ : Nat)
    (hc : LogKeyEventContract obs occ)
    (key : KeyDescriptor.KeyDescriptor) (calling_app : Std.U32) (success : Bool)
    (hocc : HasCallArgs obs occ 210026#u32 key calling_app success)
    (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32) (c o : Std.I32)
    (hcast : c.bv = calling_app.bv) (ho : audit_log.key_owner key.domain key.nspace c = ok o) :
    (audit_log.log_key_deleted key calling_app success = ok () →
      FreshAuditEnqueue obs occ 210026#u32 key calling_app success o) ∧
    (∀ e, audit_log.log_key_deleted key calling_app success = fail e → e = Error.panic)

/-- info: 'Keystore2Verify.AuditLog.log_key_deleted_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 audit_log.log_key_event,
 log.Metadata,
 log.Record,
 log.max_level,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 core.panic.location.Location,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log,
 Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms log_key_deleted_event

end LogKeyDeleted

end Keystore2Verify.AuditLog
