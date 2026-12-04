import Keystore2Verify.Specs.Defs.Globals

namespace Keystore2Verify.Globals
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals
open core.sync.atomic
open core.sync.atomic.private
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- boundary(AtomicBool::load): the statement pins the static that is read, the `Acquire` order
and the outcome `b` of the load; the flag is ambient state that the model does not represent.
dropped write: `BOOT_COMPLETED` is one static flag, `false` at start, that
`await_boot_completed` sets to `true` with `Release` order once the watch of `sys.boot_completed`
has succeeded (globals.rs:455, 477). The translation builds the static anew at each call, as
`AtomicBool::new(false)`, and keeps `await_boot_completed` opaque, so that store, and the flag
shared between the calls, are not represented (idealisation I2). The load is therefore an
observation of the flag as the process holds it when the call runs, one read (idealisation I3),
and not a read of the value that the translated constructor gives: the statement claims no value
of the flag, and `b` is the value that the load returns.
conditional: `boot_completed` returns the value that `load` with `Acquire` order gives on the
static `BOOT_COMPLETED`. Hypotheses: the outcome of the constructor of the static (`a`) and of
`load` on it (`b`).
Intent: the doc comment globals.rs:457-459 (whether boot is complete, and so whether permanent
changes to state are safe) and the caller in gc.rs:138-149, which skips garbage collection until
the flag is set. -/
theorem boot_completed_load (a : Atomic Bool
      (Align1 Std.U8))
    (b : Bool) (hstatic : globals.BOOT_COMPLETED = ok a)
    (hload : AtomicBoolAlign1U8.load a Ordering.Acquire = ok b) :
    globals.boot_completed = ok b := by
  sorry

end Keystore2Verify.Globals
