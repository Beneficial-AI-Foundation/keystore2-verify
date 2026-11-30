import Keystore2Verify.Specs.Defs.Externals

/-!
# Definitions for the statements about `audit_log.rs`

The security audit event that `log_key_event` writes, and the contract of `log_key_event`, which
the translation keeps opaque. Nothing here is an axiom.
-/

namespace Keystore2Verify.AuditLog
open Aeneas Aeneas.Std Result keystore2
open android_system_keystore2.aidl.android.system.keystore2

/-- An event of the security log (`LOG_ID_SECURITY`) about a key: the event tag, the success
flag as an `i32` (1 or 0), the alias of the key and its encoded owner (audit_log.rs:70-77). -/
structure AuditEvent where
  /-- the event tag: 210024 for a generated key, 210025 for an imported key, 210026 for a deleted
  key (audit_log.rs:26-28) -/
  tag : Std.U32
  /-- `i32::from(success)` -/
  success : Std.I32
  /-- the alias of the key, or `"none"` -/
  «alias» : String
  /-- the owner that `key_owner` encodes -/
  owner : Std.I32

/-- The event that `log_key_event tag key calling_app success` writes, for the owner `owner` that
`key_owner(key.domain, key.nspace, calling_app as i32)` returns: the tag, 1 or 0 for the success
flag, the alias of `key` or `"none"`, and the owner (audit_log.rs:70-77). -/
def keyEvent (tag : Std.U32) (key : KeyDescriptor.KeyDescriptor) (success : Bool)
    (owner : Std.I32) : AuditEvent :=
  { tag := tag, success := if success then 1#i32 else 0#i32, «alias» := key.«alias».getD "none",
    owner := owner }

/-- The shape of the contract of `log_key_event`, over the observation `queued` of the audit queue
and the function `log_key_event`, for a key of the domain `APP` (0) or `SELINUX` (2): on its
returning path the call has queued the event of the key, with the owner that `key_owner` gives for
the calling uid read as an `i32` (`c`, the same 32 bits as `calling_app`); a failure of the call is
a panic. Whether the call returns is not stated (idealisation I7). The case of another domain is
not stated.
`queued ev` says that the low-priority queue of the logs handler (`LOGS_HANDLER`, globals.rs:174)
has received a job that writes `ev` to the security log. The queue and the later write by the worker
are state that the model does not represent (idealisation I9): this is an observation, and that the
worker writes the event, and when, is not stated.
The function `key_owner` that it names is called only inside the opaque `log_key_event`
(audit_log.rs:71) and the opaque `log_key_integrity_violation` (audit_log.rs:62), so the translation
has no call of it.
Domain: keys of the domains `APP` and `SELINUX`, every tag, uid and flag; call sites: all translated
uses (not restricted). -/
def LogKeyEventAssumption (queued : AuditEvent → Prop)
    (log_key_event : Std.U32 → KeyDescriptor.KeyDescriptor → Std.U32 → Bool → Result Unit) :
    Prop :=
  ∀ tag key calling_app success, (key.domain = 0#i32 ∨ key.domain = 2#i32) →
    (∀ (c o : Std.I32), c.bv = calling_app.bv →
      audit_log.key_owner key.domain key.nspace c = ok o →
      log_key_event tag key calling_app success = ok () → queued (keyEvent tag key success o)) ∧
    (∀ e, log_key_event tag key calling_app success = fail e → e = Error.panic)

/-- Unproved assumption about keystore2 code: `log_key_event` (audit_log.rs:70-77, record
`ks2-ext-audit-log-log-key-event`; opaque in the translation, which cannot translate the
`structured_log!` closure). It is `LogKeyEventAssumption` at the opaque function: for a key of
the domain `APP` or `SELINUX`, when the call returns, the low-priority queue of the logs handler has
received the job that writes the event of the key (tag, success 0 or 1, alias or `"none"`, owner)
to `LOG_ID_SECURITY`; a failure is a panic (the lock of the queue, or the start of its worker,
`AsyncTask::queue_if`). That the worker writes the event, and the result of the write, which it
ignores, are not stated. The case of another domain is not stated.
Intent: the module doc comment audit_log.rs:15-16 (audit events for NIAP compliance) and the doc
comments of `log_key_generated`, `log_key_imported` and `log_key_deleted` (audit_log.rs:45, 50,
55); the callers in security_level.rs pass the outcome of the operation as `success`.
Domain: keys of the domains `APP` and `SELINUX`, every tag, uid and flag; call sites:
audit_log.rs:47, 52, 57. -/
def LogKeyEventContract (queued : AuditEvent → Prop) : Prop :=
  LogKeyEventAssumption queued audit_log.log_key_event

end Keystore2Verify.AuditLog
