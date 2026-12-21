/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `TokenReceiver::is_obsolete`

`is_obsolete` tells whether the weak reference of the receiver to its auth request can no
longer be upgraded.

Source: "keystore2/src/enforcements.rs"
-/

namespace keystore2.enforcements.TokenReceiver
open Aeneas Aeneas.Std Result
open alloc.sync
open alloc.alloc.Global.Insts renaming CoreAllocAllocatorClone → globalAllocClone

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::TokenReceiver}::is_obsolete`**

boundary(Weak::upgrade): the statement pins the outcome `o` of the upgrade of the weak reference
`self.req` (one read); whether the auth request is still alive is ambient state, the strong count
that other threads hold (BD-119, compare BD-112).
conditional: `is_obsolete` returns `true` exactly when the weak reference of the receiver
cannot be upgraded: if `Weak::upgrade` on `self.req` returns `none`, the result is `true`, and if
it returns the request `some a`, the result is `false`. Hypothesis: the outcome `o` of
`Weak::upgrade` on `self.req`.
Intent: the code enforcements.rs:212-214 (`self.req.upgrade().is_none()`): a receiver is
obsolete once its auth request is gone. -/
@[step]
theorem is_obsolete_spec (self : TokenReceiver)
    (o : Option (alloc.sync.Arc AuthRequest))
    (hup : Weak.upgrade globalAllocClone self.req = ok o) :
    is_obsolete self ⦃ (result : Bool) =>
      result = o.isNone ⦄ := by
  unfold is_obsolete
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hup as ⟨o', ho'⟩
  subst ho'
  step*

end keystore2.enforcements.TokenReceiver
