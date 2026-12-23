/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.AuditLog
import Keystore2Verify.Proofs.AuditLog.KeyOwner
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::audit_log::log_key_generated`

Specifications for logging key generation audit events.

Source: "keystore2/src/audit_log.rs"
-/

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
  have _ := hdom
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
    have hfresh := (h1 occ inv hinv).1 c o (by rwa [happ]) (by rwa [hkey]) hout
    rwa [htag, hkey, happ, hsucc] at hfresh
  · intro e hfail
    exact h3 210024#u32 key calling_app success e hfail

end Keystore2Verify.AuditLog

namespace keystore2.audit_log
open Aeneas Aeneas.Std Result
open android_system_keystore2.aidl.android.system.keystore2
open Keystore2Verify.AuditLog Keystore2Verify.Externals

/-- **Spec theorem for `keystore2::audit_log::log_key_generated`**

boundary(audit_log::log_key_event): `log_key_event` is left opaque by extraction, so the enqueue
postcondition (`FreshAuditEnqueue`) comes from its contract (`LogKeyEventContract obs occ`), while
`log_key_generated` proves the forwarding of `TAG_KEY_GENERATED` (`210024`), `key`, `calling_app`,
and `success`, and `key_owner_spec` determines the encoded owner `o`. The audit queue and backend
delivery are ambient state not represented in the model (idealisation I9).
conditional: for any key descriptor, when `log_key_event` returns on tag `210024`, `key`,
`calling_app`, and `success` at call occurrence `occ` of `obs`, `log_key_generated` returns `()`
and enqueues a fresh low-priority security audit job with tag `210024` and the owner `o` encoded by
`key_owner` (`o.bv = calling_app.bv` for `APP`; `o.bv = key.nspace.bv.setWidth 32 ||| 0x80000000#32`
and `o.val < 0` for `SELINUX`; `o = 0` otherwise).
Intent: audit_log.rs:26, 45-48 (`log_key_generated` forwards `TAG_KEY_GENERATED` = 210024 to
`log_key_event` to log key generation events to the NIAP audit log). -/
@[step]
theorem log_key_generated_spec (key : KeyDescriptor.KeyDescriptor)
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
        FreshAuditEnqueue obs occ 210024#u32 key calling_app success o ⦄ := by
  unfold log_key_generated TAG_KEY_GENERATED
  step with Keystore2Verify.StepAdapters.spec_with_eq hret as ⟨hr⟩
  let c : Std.I32 := ⟨calling_app.bv⟩
  have hown : key_owner key.domain key.nspace c ⦃ (o : Std.I32) =>
      (key.domain = 0#i32 → o = c) ∧
      (key.domain = 2#i32 → o.bv = key.nspace.bv.setWidth 32 ||| 0x80000000#32 ∧ o.val < 0) ∧
      (key.domain ≠ 0#i32 → key.domain ≠ 2#i32 → o = 0#i32) ⦄ :=
    key_owner_spec key.domain key.nspace c hcmp hmax hloc hlog
  obtain ⟨o, ho, happ, hsel, hoth⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hown
  refine ⟨o, fun h0 => by rw [happ h0], hsel, hoth, ?_⟩
  obtain ⟨h1, ⟨inv0, hinv0, hout0⟩, -⟩ := hc
  obtain ⟨inv, hinv, htag, hkey, happ', hsucc⟩ := hocc
  rw [hinv] at hinv0
  obtain rfl := Option.some.inj hinv0
  have hout : inv.outcome = ok () := by
    rw [hout0, htag, hkey, happ', hsucc, hr]
  have hfresh := (h1 occ inv hinv).1 c o (by rw [happ']) (by rwa [hkey]) hout
  rwa [htag, hkey, happ', hsucc] at hfresh

end keystore2.audit_log
