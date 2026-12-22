/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Database

/-!
# Open intent statements for `Database`

Each `def` here states an intended behaviour as a `Prop`. None has a proof, and no theorem assumes
any of them. The proved statements about the same functions are in `Proofs/`.
-/

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.BootTime renaming now → bootTimeNow

/-- boundary(get_current_time_in_milliseconds): one CLOCK_BOOTTIME observation supplies the reading.
conditional: every time returned by `BootTime::now` equals the successful reading in milliseconds.
open: verification of this intended behaviour is incomplete
Intent: utils.rs:512-521 and database.rs:835-837. -/
def boot_time_now_clock_intent : Prop :=
  ∀ (t : Std.I64) (clock : BootClockRead)
    (_hsample : bootClockObservation = clock)
    (_h : BootClockAssumption clock utils.get_current_time_in_milliseconds)
    (_returned : bootTimeNow = ok t),
    ∃ success : clock.status.val = 0, bootClockMillis clock success = ok t

end Keystore2Verify.Database
