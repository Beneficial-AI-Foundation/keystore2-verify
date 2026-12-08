import Keystore2Verify.Specs.Defs.Globals

namespace Keystore2Verify.Globals
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals
open core.sync.atomic
open core.sync.atomic.private
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- boundary(AtomicBool::load): the statement pins the shared `BOOT_COMPLETED` flag, the `Acquire`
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
`Release`), and the caller in gc.rs:138-149, which skips garbage collection until the flag is set. -/
theorem boot_completed_load (obs : BootFlagObs) (s : BootFlagState)
    (hflag : BootFlagContract obs s)
    (a : Atomic Bool (Align1 Std.U8))
    (b : Bool) (hstatic : globals.BOOT_COMPLETED = ok a)
    (hload : AtomicBoolAlign1U8.load a Ordering.Acquire = ok b) :
    globals.boot_completed = ok b ∧ b = obs.loadVal s Ordering.Acquire ∧ b = s.value := by
  sorry

end Keystore2Verify.Globals
