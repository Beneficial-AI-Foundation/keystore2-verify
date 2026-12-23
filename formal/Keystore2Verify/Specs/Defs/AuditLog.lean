/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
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
  /-- Unique identifier of this enqueue occurrence. -/
  id : Nat
  /-- Log buffer targeted by the `structured_log!` invocation. -/
  target : AuditLogTarget
  /-- Audit event fields passed to `structured_log!`. -/
  event : AuditEvent
  /-- Number of `structured_log!` invocations executed by the worker for this job. -/
  structuredLogCalls : Nat
  /-- Whether the worker discards the value returned by `structured_log!`. -/
  discardsMacroResult : Bool

/-- One dynamic call of `log_key_event` (audit_log.rs:70-77): its arguments `tag`, `key`,
`calling_app` and `success`, its outcome (it returns or fails), and the list of jobs that it pushed
onto `LOGS_HANDLER`'s low-priority queue (audit_log.rs:73-76). -/
structure AuditInvocation where
  /-- Event tag passed to `log_key_event`. -/
  tag : Std.U32
  /-- Key descriptor passed to `log_key_event`. -/
  key : KeyDescriptor.KeyDescriptor
  /-- Calling application UID passed to `log_key_event`. -/
  calling_app : Std.U32
  /-- Outcome flag passed to `log_key_event`. -/
  success : Bool
  /-- Result of executing this `log_key_event` call. -/
  outcome : Result Unit
  /-- Jobs pushed onto `LOGS_HANDLER`'s low-priority queue by this call. -/
  enqueued : List AuditJob

/-- Occurrence observation of the dynamic calls of `log_key_event` on `LOGS_HANDLER`'s
low-priority queue (globals.rs:174, audit_log.rs:73-76). The calls are indexed by `occ : Nat`, so
two distinct calls are never the same index. `invocation occ` records the arguments, the outcome
and the pushed jobs of the call `occ`, or `none` when no call has the index `occ`. `seenBefore occ`
records the job identifiers already created before the call `occ` starts. Because other threads may
concurrently enqueue or drain jobs, this observes only each call's own enqueue and imposes no
concrete queue post-state or delivery guarantee. -/
structure AuditEnqueueObs where
  /-- Recorded arguments, outcome, and enqueued jobs for call index `occ`, if any. -/
  invocation : Nat → Option AuditInvocation
  /-- Job identifiers already created before call index `occ` starts. -/
  seenBefore : Nat → Nat → Prop

/-- The call `occ` of `obs` is a call of `log_key_event` with the arguments `tag`, `key`,
`calling_app` and `success`. -/
def HasCallArgs (obs : AuditEnqueueObs) (occ : Nat)
    (tag : Std.U32) (key : KeyDescriptor.KeyDescriptor)
    (calling_app : Std.U32) (success : Bool) : Prop :=
  ∃ inv, obs.invocation occ = some inv ∧
    inv.tag = tag ∧ inv.key = key ∧ inv.calling_app = calling_app ∧ inv.success = success

/-- The call `occ` of `obs` has the arguments `tag`, `key`, `calling_app` and `success`, returns,
and pushes exactly one fresh job onto `LOGS_HANDLER`'s low-priority queue. The identifier of the job
was not created before the call and is distinct from the identifier of every job pushed by any other
call `occ' ≠ occ`, including a repeated call with the same arguments and an overlapping concurrent
call under `LOGS_HANDLER`'s queue mutex. When the worker executes that job, it invokes
`structured_log!` once with `LOG_ID_SECURITY` and the exact Rust arguments
`keyEvent tag key success owner`, and it discards the macro's result (audit_log.rs:70-77,
async_task.rs:177-196). Whether the Android logging backend below the macro creates a log context,
reaches `LogContext::write` or delivers the event is not stated. -/
def FreshAuditEnqueue (obs : AuditEnqueueObs) (occ : Nat)
    (tag : Std.U32) (key : KeyDescriptor.KeyDescriptor) (calling_app : Std.U32)
    (success : Bool) (owner : Std.I32) : Prop :=
  ∃ inv job,
    obs.invocation occ = some inv ∧
    inv.tag = tag ∧ inv.key = key ∧ inv.calling_app = calling_app ∧ inv.success = success ∧
    inv.outcome = ok () ∧
    inv.enqueued = [job] ∧
    ¬ obs.seenBefore occ job.id ∧
    (∀ occ' inv' job', occ' ≠ occ →
      obs.invocation occ' = some inv' → job' ∈ inv'.enqueued → job'.id ≠ job.id) ∧
    job.target = .security ∧
    job.event = keyEvent tag key success owner ∧
    job.structuredLogCalls = 1 ∧
    job.discardsMacroResult = true

/-- The shape of the contract of `log_key_event`, over an occurrence observation `obs` of the calls
on `LOGS_HANDLER`'s low-priority queue, a call `occ` of `obs` and the function `log_key_event`:
* every observed call `i` of `obs` that returns, for which `audit_log.key_owner` at the key domain
  and namespace gives `ok o` for `calling_app` read as an `i32` (`c.bv = inv.calling_app.bv`),
  enqueues a fresh low-priority audit job for its own arguments (`FreshAuditEnqueue obs i`)
  carrying the exact `keyEvent` (with owner `o`), whose execution invokes `structured_log!` once
  with `LOG_ID_SECURITY` and those arguments and discards the macro's result; on an observed call
  where `key_owner` has no `ok o` result the clause imposes no enqueue requirement; a failure of
  the call `i` is a panic;
* the outcome of the call `occ` is `log_key_event` at the arguments of that call;
* a failure of `log_key_event` is a panic.
The primary wrapper theorems `log_key_generated_spec`, `log_key_imported_spec` and
`log_key_deleted_spec` obtain the `key_owner` return at the selected call `occ` from their
hypotheses: `key_owner_spec` proves that `key_owner` returns for domain `APP` (`0#i32`) and
`SELINUX` (`2#i32`) unconditionally, and for the other domains the domain-guarded hypotheses
`hcmp : key.domain ≠ 0#i32 → key.domain ≠ 2#i32 → LogLevelPartialCmpSpec`, `hmax : ... →
LogMaxLevelSpec`, `hloc : ... → LogLocSpec` and `hlog : ... → LogPrivateApiLogSpec` supply it.
Those hypotheses give the owner result at `occ`, not for other observations `i ≠ occ` of `obs`.
Each call constrains only its own arguments and outcome, so a trace may mix tags, and two calls
with the same arguments may have different outcomes. Whether a call returns, the rest of the queue
state, and whether or when the worker runs the job are not stated (idealisations I7, I9). Whether
the Android logging backend below the macro creates a log context, reaches `LogContext::write` or
delivers the event is not stated.
The function `key_owner` that it names is called only inside the opaque `log_key_event`
(audit_log.rs:71) and the opaque `log_key_integrity_violation` (audit_log.rs:62), so the translation
has no call of it.
Domain: every key descriptor, tag, uid, flag and call occurrence;
call sites: all translated uses (not restricted). -/
def LogKeyEventAssumption (obs : AuditEnqueueObs) (occ : Nat)
    (log_key_event : Std.U32 → KeyDescriptor.KeyDescriptor → Std.U32 → Bool → Result Unit) :
    Prop :=
  (∀ i inv, obs.invocation i = some inv →
    (∀ (c o : Std.I32), c.bv = inv.calling_app.bv →
      audit_log.key_owner inv.key.domain inv.key.nspace c = ok o →
      inv.outcome = ok () →
      FreshAuditEnqueue obs i inv.tag inv.key inv.calling_app inv.success o) ∧
    (∀ e, inv.outcome = fail e → e = Error.panic)) ∧
  (∃ inv, obs.invocation occ = some inv ∧
    inv.outcome = log_key_event inv.tag inv.key inv.calling_app inv.success) ∧
  (∀ tag key calling_app success e,
    log_key_event tag key calling_app success = fail e → e = Error.panic)

/-- Unproved assumption about keystore2 code: `log_key_event` (audit_log.rs:70-77, record
`ks2-ext-audit-log-log-key-event`; opaque in the translation, which cannot translate the
`structured_log!` closure). It is `LogKeyEventAssumption` at the opaque function and the call
`occ` of the occurrence observation `obs`: every returning observed call `i` whose owner computation
`audit_log.key_owner` succeeds (`= ok o`, for `c.bv = inv.calling_app.bv`) enqueues a fresh
occurrence on the low-priority queue of `LOGS_HANDLER` whose job invokes `structured_log!` once with
`LOG_ID_SECURITY` and the exact event fields of that call (tag, success 0 or 1, alias or `"none"`,
owner `o`) and discards the macro's result; on an observed call with no `key_owner` result `ok o`
the clause imposes no enqueue requirement. At the selected call `occ`, the hypotheses of the primary
wrapper theorems `log_key_generated_spec`, `log_key_imported_spec` and `log_key_deleted_spec` supply
that return: `key_owner_spec` proves it for `APP` (`0#i32`) and `SELINUX` (`2#i32`) unconditionally,
and the domain-guarded `hcmp : key.domain ≠ 0#i32 → key.domain ≠ 2#i32 → LogLevelPartialCmpSpec`,
`hmax : ... → LogMaxLevelSpec`, `hloc : ... → LogLocSpec` and `hlog : ... → LogPrivateApiLogSpec`
supply it for the other domains; they do not supply it for observations `i ≠ occ`. The call `occ`
has the outcome of
`log_key_event` at its arguments; a failure is a panic (the lock of the queue, or the start of its
worker, `AsyncTask::queue_if`). Distinct calls push jobs with distinct identifiers, also when their
arguments are the same. No concrete queue post-state or delivery guarantee is stated, and nothing is
stated about the Android logging backend below the macro (log context creation, `LogContext::write`,
delivery).
Intent: the module doc comment audit_log.rs:15-16 (audit events for NIAP compliance) and the doc
comments of `log_key_generated`, `log_key_imported` and `log_key_deleted` (audit_log.rs:45, 50,
55); the callers in security_level.rs pass the outcome of the operation as `success`.
Domain: every key descriptor, tag, uid, flag and call occurrence;
call sites: audit_log.rs:47, 52, 57. -/
def LogKeyEventContract (obs : AuditEnqueueObs) (occ : Nat) : Prop :=
  LogKeyEventAssumption obs occ audit_log.log_key_event

end Keystore2Verify.AuditLog
