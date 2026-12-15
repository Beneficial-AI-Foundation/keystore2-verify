import Keystore2Verify.Specs.Defs.AuditLog

namespace Keystore2Verify.AuditLog
open Aeneas Aeneas.Std Result keystore2
open android_system_keystore2.aidl.android.system.keystore2

/-- boundary(audit_log::log_key_event): the statement pins the tag (210024), the key descriptor, the
calling uid and the success flag passed to `log_key_event`; the audit queue that it writes to is
state that the model does not represent (idealisation I9).
exact: `log_key_generated` returns what `log_key_event` returns for the tag
`TAG_KEY_GENERATED` and the same key descriptor,
calling uid and success flag. The tag is 210024. The function has no other effect and no other
failure.
Intent: audit_log.rs:26, 46-47 define the event tag and forward the wrapper arguments. -/
theorem log_key_generated_eq_log_key_event (key : KeyDescriptor.KeyDescriptor)
    (calling_app : Std.U32) (success : Bool) :
    audit_log.log_key_generated key calling_app success =
      audit_log.log_key_event audit_log.TAG_KEY_GENERATED key calling_app success ∧
    audit_log.TAG_KEY_GENERATED = 210024#u32 := by
  exact ⟨rfl, by unfold audit_log.TAG_KEY_GENERATED; rfl⟩

/-- boundary(audit_log::log_key_event): the statement pins the tag (210024), the key descriptor, the
calling uid and the success flag passed to `log_key_event`; the rest of the audit queue and worker
delivery are ambient state not represented in the model (idealisation I9).
conditional: for a key of the domain `APP` (0) or `SELINUX` (2), every normally returning call to
`log_key_generated` whose `log_key_event` call is the call `occ` of `obs` enqueues a fresh
occurrence on `LOGS_HANDLER`'s low-priority queue (`FreshAuditEnqueue`) with the exact event
payload (tag 210024, 1 or 0 for `success`, alias of
`key` or `"none"`, and owner `o` from `key_owner` for the calling uid read as `i32`), whose job
invokes `structured_log!` once targeting `LOG_ID_SECURITY` with those Rust arguments and discards
the macro result, without asserting backend context creation, `LogContext::write` reachability
or delivery. A failure is a panic. No concrete queue post-state or delivery guarantee is stated.
Hypotheses: the contract of `log_key_event` at the call `occ` (`LogKeyEventContract obs occ`);
the call `occ` has the arguments of this call (`HasCallArgs`, tag 210024); the outcome `o` of
`key_owner`; the domain of `key` is `APP` or `SELINUX`. The case of another domain is not stated.
Intent: the doc comment audit_log.rs:45 ("Logs key generation event to NIAP audit log") and the
module doc comment audit_log.rs:15-16. -/
theorem log_key_generated_event (obs : AuditEnqueueObs) (occ : Nat)
    (hc : LogKeyEventContract obs occ)
    (key : KeyDescriptor.KeyDescriptor) (calling_app : Std.U32) (success : Bool)
    (hocc : HasCallArgs obs occ 210024#u32 key calling_app success)
    (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32) (c o : Std.I32)
    (hcast : c.bv = calling_app.bv) (ho : audit_log.key_owner key.domain key.nspace c = ok o) :
    (audit_log.log_key_generated key calling_app success = ok () →
      FreshAuditEnqueue obs occ 210024#u32 key calling_app success o) ∧
    (∀ e, audit_log.log_key_generated key calling_app success = fail e → e = Error.panic) := by
  obtain ⟨heq, htag_val⟩ := log_key_generated_eq_log_key_event key calling_app success
  rw [heq, htag_val]
  obtain ⟨h1, ⟨inv0, hinv0, hout0⟩, h3⟩ := hc
  obtain ⟨inv, hinv, htag, hkey, happ, hsucc⟩ := hocc
  rw [hinv] at hinv0
  obtain rfl := Option.some.inj hinv0
  constructor
  · intro hok
    have hout : inv.outcome = ok () := by
      rw [hout0, htag, hkey, happ, hsucc, hok]
    have hfresh := (h1 occ inv hinv (by rwa [hkey])).1 c o (by rwa [happ]) (by rwa [hkey]) hout
    rwa [htag, hkey, happ, hsucc] at hfresh
  · intro e hfail
    exact h3 210024#u32 key calling_app success hdom e hfail
