/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Globals
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `keystore2::globals::boot_completed`

`boot_completed` says whether the system has finished booting, and so whether permanent changes to
state are safe: it loads the shared `BOOT_COMPLETED` flag with `Acquire` ordering.

Source: "keystore2/src/globals.rs"
-/

namespace keystore2.globals
open Aeneas Aeneas.Std Result
open Keystore2Verify.Globals
open core.sync.atomic
open core.sync.atomic.private

/-- **Spec theorem for `keystore2::globals::boot_completed`**

boundary(BOOT_COMPLETED, AtomicBool::load, await_boot_completed): the statement pins the opaque
shared `BOOT_COMPLETED` flag, the `Acquire` load order, and the shared flag state `s` via
`BootFlagContract obs s`, which is the contract for the opaque `BOOT_COMPLETED` static,
`AtomicBool::load`, and `await_boot_completed` (globals.rs:455-482). The postcondition equalities
`b = obs.loadVal s Ordering.Acquire` and `b = s.value` come directly from `BootFlagContract obs s`,
while the extracted `boot_completed` proves only that `BOOT_COMPLETED` is read and loaded with
`Ordering::Acquire` returning `result = b`.
conditional: at shared flag state `s`, `boot_completed` returns `result = b`, with
`b = obs.loadVal s Ordering.Acquire` and `b = s.value` (by `BootFlagContract obs s`). The initial
`false` state (`s = obs.initial → s.value = false`) and the post-watch `Release` store of `true`
by opaque `await_boot_completed` (`s = obs.afterWatch pre → s.value = true`) are clauses of
`BootFlagContract obs s` rather than separate conjuncts in this theorem's postcondition.
Hypotheses: `BootFlagContract obs s`, the outcome of `globals.BOOT_COMPLETED` (`a`), and the
outcome of `AtomicBool::load a Ordering.Acquire` (`b`).
Intent: the doc comment globals.rs:457-459 (whether boot is complete, and so whether permanent
changes to state are safe), globals.rs:466-482 (`await_boot_completed` stores `true` with
`Release`), and the caller in gc.rs:138-149, which skips garbage collection until the flag is
set. -/
@[step]
theorem boot_completed_spec (obs : BootFlagObs) (s : BootFlagState)
    (hflag : BootFlagContract obs s)
    (a : Atomic Bool (Align1 Std.U8))
    (b : Bool) (hstatic : BOOT_COMPLETED = ok a)
    (hload : AtomicBoolAlign1U8.load a Ordering.Acquire = ok b) :
    boot_completed ⦃ (result : Bool) =>
      result = b ∧ b = obs.loadVal s Ordering.Acquire ∧ b = s.value ⦄ := by
  have hb1 : b = obs.loadVal s Ordering.Acquire := hflag.2.2.2 a b hstatic hload
  have hb2 : b = s.value := hb1.trans (hflag.2.2.1 s)
  have hstatic_spec : BOOT_COMPLETED ⦃ (x : Atomic Bool (Align1 Std.U8)) => x = a ⦄ :=
    Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hstatic
  have hload_spec : AtomicBoolAlign1U8.load a Ordering.Acquire ⦃ (r : Bool) => r = b ⦄ :=
    Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hload
  unfold boot_completed
  step*

end keystore2.globals
