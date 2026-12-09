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

/-- Target log buffer for `structured_log!` (audit_log.rs:24, 75). -/
inductive AuditLogTarget where
  | security
deriving DecidableEq

/-- A single job enqueued on `LOGS_HANDLER`'s low-priority queue by a returning call to
`log_key_event` (audit_log.rs:73-76). `id` uniquely identifies this enqueue occurrence. When the
worker executes the job, it invokes the `structured_log!` macro `structuredLogCalls` times with the
log id `target` (`LOG_ID_SECURITY`) and the Rust arguments `event` (`tag`, `i32::from(success)`,
the alias or `"none"`, `owner`), and it discards the value that the macro returns when
`discardsMacroResult` is `true` (`let _result`, audit_log.rs:74-75). This observes keystore2's
invocation of `structured_log!` at audit_log.rs:75 only. It does not state that the Android
`structured_log` crate and `liblog` below the macro create a log context, reach `LogContext::write`
or deliver the event unchanged; for example, security logging may be disabled, or `liblog` may
reject or alter a field. -/
structure AuditJob where
  id : Nat
  target : AuditLogTarget
  event : AuditEvent
  structuredLogCalls : Nat
  discardsMacroResult : Bool

/-- Per-call occurrence observation on `LOGS_HANDLER`'s low-priority queue (globals.rs:174,
audit_log.rs:73-76). For a dynamic call context `ctx`, `seenBefore ctx` records occurrence
identifiers already created before the call starts, and `enqueued ctx tag key calling_app success`
lists the jobs pushed onto the low-priority queue by that call. Because other threads may
concurrently enqueue or drain jobs, this observes only the call's own fresh enqueue and imposes
no concrete queue post-state or delivery guarantee. -/
structure AuditEnqueueObs (Ctx : Type) where
  seenBefore : Ctx → Nat → Prop
  enqueued : Ctx → Std.U32 → KeyDescriptor.KeyDescriptor → Std.U32 → Bool → List AuditJob

/-- A returning call to `log_key_event` pushes exactly one fresh job onto `LOGS_HANDLER`'s
low-priority queue whose identifier was not created before the call and is distinct from every job
identifier enqueued by any other invocation `ctx' ≠ ctx` (including overlapping concurrent calls
under `LOGS_HANDLER`'s queue mutex). When the worker executes that job, it invokes
`structured_log!` once with `LOG_ID_SECURITY` and the exact Rust arguments
`keyEvent tag key success owner`, and it discards the macro's result (audit_log.rs:70-77,
async_task.rs:177-196). Whether the Android logging backend below the macro creates a log context,
reaches `LogContext::write` or delivers the event is not stated. -/
def FreshAuditEnqueue {Ctx : Type} (obs : AuditEnqueueObs Ctx) (ctx : Ctx)
    (tag : Std.U32) (key : KeyDescriptor.KeyDescriptor) (calling_app : Std.U32)
    (success : Bool) (owner : Std.I32) : Prop :=
  ∃ job, obs.enqueued ctx tag key calling_app success = [job] ∧
    ¬ obs.seenBefore ctx job.id ∧
    (∀ ctx' tag' key' app' succ' job',
      ctx' ≠ ctx → job' ∈ obs.enqueued ctx' tag' key' app' succ' → job'.id ≠ job.id) ∧
    job.target = .security ∧
    job.event = keyEvent tag key success owner ∧
    job.structuredLogCalls = 1 ∧
    job.discardsMacroResult = true

/-- The shape of the contract of `log_key_event`, over a per-call occurrence observation `obs` on
`LOGS_HANDLER`'s low-priority queue and the function `log_key_event`, for a key of the domain
`APP` (0) or `SELINUX` (2): on every returning call in context `ctx`, the call enqueues a fresh
low-priority audit job (`FreshAuditEnqueue`) carrying the exact `keyEvent` (with owner from
`key_owner` for `calling_app` read as an `i32`), whose execution invokes `structured_log!` once
with `LOG_ID_SECURITY` and those arguments and discards the macro's result; a failure of the call
is a panic. Whether the call returns, the rest of the queue state, and whether or when the worker
runs the job are not stated (idealisations I7, I9). Whether the Android logging backend below the
macro creates a log context, reaches `LogContext::write` or delivers the event is not stated. The
case of another domain is not stated.
The function `key_owner` that it names is called only inside the opaque `log_key_event`
(audit_log.rs:71) and the opaque `log_key_integrity_violation` (audit_log.rs:62), so the translation
has no call of it.
Domain: keys of the domains `APP` and `SELINUX`, every tag, uid, flag and call context; call sites:
all translated uses (not restricted). -/
def LogKeyEventAssumption {Ctx : Type} (obs : AuditEnqueueObs Ctx)
    (log_key_event : Std.U32 → KeyDescriptor.KeyDescriptor → Std.U32 → Bool → Result Unit) :
    Prop :=
  ∀ ctx tag key calling_app success, (key.domain = 0#i32 ∨ key.domain = 2#i32) →
    (∀ (c o : Std.I32), c.bv = calling_app.bv →
      audit_log.key_owner key.domain key.nspace c = ok o →
      log_key_event tag key calling_app success = ok () →
      FreshAuditEnqueue obs ctx tag key calling_app success o) ∧
    (∀ e, log_key_event tag key calling_app success = fail e → e = Error.panic)

/-- Unproved assumption about keystore2 code: `log_key_event` (audit_log.rs:70-77, record
`ks2-ext-audit-log-log-key-event`; opaque in the translation, which cannot translate the
`structured_log!` closure). It is `LogKeyEventAssumption` at the opaque function: for a key of
the domain `APP` or `SELINUX`, every returning call enqueues a fresh occurrence on the low-priority
queue of `LOGS_HANDLER` whose job invokes `structured_log!` once with `LOG_ID_SECURITY` and the
exact event fields (tag, success 0 or 1, alias or `"none"`, owner) and discards the macro's result;
a failure is a panic (the lock of the queue, or the start of its worker, `AsyncTask::queue_if`). No
concrete queue post-state or delivery guarantee is stated, and nothing is stated about the Android
logging backend below the macro (log context creation, `LogContext::write`, delivery). The case of
another domain is not stated.
Intent: the module doc comment audit_log.rs:15-16 (audit events for NIAP compliance) and the doc
comments of `log_key_generated`, `log_key_imported` and `log_key_deleted` (audit_log.rs:45, 50,
55); the callers in security_level.rs pass the outcome of the operation as `success`.
Domain: keys of the domains `APP` and `SELINUX`, every tag, uid, flag and call context; call sites:
audit_log.rs:47, 52, 57. -/
def LogKeyEventContract {Ctx : Type} (obs : AuditEnqueueObs Ctx) : Prop :=
  LogKeyEventAssumption obs audit_log.log_key_event

end Keystore2Verify.AuditLog
