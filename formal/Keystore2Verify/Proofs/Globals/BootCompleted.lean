import Keystore2Verify.Specs.Defs.Globals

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

boundary(AtomicBool::load): the statement pins the shared `BOOT_COMPLETED` flag, the `Acquire`
load order, and the shared flag state `s` (`BootFlagContract obs s`), tying `boot_completed` to
the initial `false` state and the post-watch `Release` store of `true` in `await_boot_completed`
(globals.rs:455-482).
conditional: at shared flag state `s`, `boot_completed` returns `b = obs.loadVal s Ordering.Acquire
= s.value` (preserving `Acquire` ordering). Before a successful watch (`s = obs.initial`), `s.value
= false` (`true` is not forced). Once `await_boot_completed` completes its watch and stores `true`
with `Ordering::Release` (`s = obs.afterWatch pre`), `s.value = true` and `boot_completed` returns
`ok true` (`false` is rejected).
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
  unfold boot_completed
  simp only [hstatic, bind_ok, hload, WP.spec_ok, true_and]
  exact ⟨hb1, hb2⟩

end keystore2.globals
