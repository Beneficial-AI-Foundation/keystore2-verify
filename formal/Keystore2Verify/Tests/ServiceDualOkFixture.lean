/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Service

/-!
# Shared historical closure precondition for service dual-`Ok` regression tests
-/

namespace Keystore2Verify.Tests.ServiceDualOkFixture
open Aeneas Aeneas.Std keystore2
open Keystore2Verify.Service (PhaseErr)

/-- Historical closure precondition requiring a `PhaseErr` witness over the two observed
phase outcomes. Independent of the current production contracts. -/
def OldClosurePre
    (legacy dbPhase : Option (core.result.Result Unit anyhow.Error)) : Prop :=
  ∃ e : anyhow.Error, PhaseErr legacy dbPhase e

end Keystore2Verify.Tests.ServiceDualOkFixture
