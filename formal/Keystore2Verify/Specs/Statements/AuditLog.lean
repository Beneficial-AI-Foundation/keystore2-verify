import Keystore2Verify.Proofs.AuditLog.KeyOwner
import Keystore2Verify.Proofs.AuditLog.LogKeyGenerated
import Keystore2Verify.Proofs.AuditLog.LogKeyImported
import Keystore2Verify.Proofs.AuditLog.LogKeyDeleted

namespace Keystore2Verify.AuditLog

section KeyOwner
open Aeneas Aeneas.Std Result keystore2
open android_system_keystore2.aidl.android.system.keystore2
open Keystore2Verify.Externals

recall key_owner_app (nspace : Std.I64) (uid : Std.I32) :
    audit_log.key_owner (0#i32 : Domain.Domain) nspace uid
      ⦃ (result : Std.I32) =>
      result = uid ⦄

recall key_owner_selinux (nspace : Std.I64) (uid : Std.I32) :
    audit_log.key_owner (2#i32 : Domain.Domain) nspace uid
      ⦃ (result : Std.I32) =>
      result.bv = nspace.bv.setWidth 32 ||| 0x80000000#32 ∧ result.val < 0 ⦄

recall key_owner_other (hcmp : LogLevelPartialCmpSpec) (hmax : LogMaxLevelSpec)
    (hloc : LogLocSpec) (hlog : LogPrivateApiLogSpec)
    (domain : Domain.Domain) (h0 : domain ≠ 0#i32) (h2 : domain ≠ 2#i32)
    (nspace : Std.I64) (uid : Std.I32) :
    audit_log.key_owner domain nspace uid
      ⦃ (result : Std.I32) =>
      result = 0#i32 ⦄

end KeyOwner

section LogKeyGenerated
open Aeneas Aeneas.Std Result keystore2
open android_system_keystore2.aidl.android.system.keystore2

recall log_key_generated_eq_log_key_event (key : KeyDescriptor.KeyDescriptor)
    (calling_app : Std.U32) (success : Bool) :
    audit_log.log_key_generated key calling_app success =
      audit_log.log_key_event audit_log.TAG_KEY_GENERATED key calling_app success ∧
    audit_log.TAG_KEY_GENERATED = 210024#u32

recall log_key_generated_event (obs : AuditEnqueueObs) (occ : Nat)
    (hc : LogKeyEventContract obs occ)
    (key : KeyDescriptor.KeyDescriptor) (calling_app : Std.U32) (success : Bool)
    (hocc : HasCallArgs obs occ 210024#u32 key calling_app success)
    (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32) (c o : Std.I32)
    (hcast : c.bv = calling_app.bv) (ho : audit_log.key_owner key.domain key.nspace c = ok o) :
    (audit_log.log_key_generated key calling_app success = ok () →
      FreshAuditEnqueue obs occ 210024#u32 key calling_app success o) ∧
    (∀ e, audit_log.log_key_generated key calling_app success = fail e → e = Error.panic)

end LogKeyGenerated

section LogKeyImported
open Aeneas Aeneas.Std Result keystore2
open android_system_keystore2.aidl.android.system.keystore2

recall log_key_imported_eq_log_key_event (key : KeyDescriptor.KeyDescriptor)
    (calling_app : Std.U32) (success : Bool) :
    audit_log.log_key_imported key calling_app success =
      audit_log.log_key_event audit_log.TAG_KEY_IMPORTED key calling_app success ∧
    audit_log.TAG_KEY_IMPORTED = 210025#u32

recall log_key_imported_event (obs : AuditEnqueueObs) (occ : Nat)
    (hc : LogKeyEventContract obs occ)
    (key : KeyDescriptor.KeyDescriptor) (calling_app : Std.U32) (success : Bool)
    (hocc : HasCallArgs obs occ 210025#u32 key calling_app success)
    (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32) (c o : Std.I32)
    (hcast : c.bv = calling_app.bv) (ho : audit_log.key_owner key.domain key.nspace c = ok o) :
    (audit_log.log_key_imported key calling_app success = ok () →
      FreshAuditEnqueue obs occ 210025#u32 key calling_app success o) ∧
    (∀ e, audit_log.log_key_imported key calling_app success = fail e → e = Error.panic)

end LogKeyImported

section LogKeyDeleted
open Aeneas Aeneas.Std Result keystore2
open android_system_keystore2.aidl.android.system.keystore2

recall log_key_deleted_eq_log_key_event (key : KeyDescriptor.KeyDescriptor)
    (calling_app : Std.U32) (success : Bool) :
    audit_log.log_key_deleted key calling_app success =
      audit_log.log_key_event audit_log.TAG_KEY_DESTROYED key calling_app success ∧
    audit_log.TAG_KEY_DESTROYED = 210026#u32

recall log_key_deleted_event (obs : AuditEnqueueObs) (occ : Nat)
    (hc : LogKeyEventContract obs occ)
    (key : KeyDescriptor.KeyDescriptor) (calling_app : Std.U32) (success : Bool)
    (hocc : HasCallArgs obs occ 210026#u32 key calling_app success)
    (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32) (c o : Std.I32)
    (hcast : c.bv = calling_app.bv) (ho : audit_log.key_owner key.domain key.nspace c = ok o) :
    (audit_log.log_key_deleted key calling_app success = ok () →
      FreshAuditEnqueue obs occ 210026#u32 key calling_app success o) ∧
    (∀ e, audit_log.log_key_deleted key calling_app success = fail e → e = Error.panic)

end LogKeyDeleted

end Keystore2Verify.AuditLog
