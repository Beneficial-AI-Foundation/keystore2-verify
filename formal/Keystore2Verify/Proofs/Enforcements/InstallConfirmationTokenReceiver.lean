/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `Enforcements::install_confirmation_token_receiver`

`install_confirmation_token_receiver` stores the receiver of the confirmation token in its
slot. The translation drops the store, so the statement says only that the function
returns.

Source: "keystore2/src/enforcements.rs"
-/

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open std.sync.poison
open std.sync.poison.mutex
open MutexGuard.Insts
open CoreOpsDerefDerefMut renaming deref_mut → guardDerefMut

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::Enforcements}::
install_confirmation_token_receiver`**

dropped write: the receiver is stored in the slot through the mutex guard
(enforcements.rs:395); the translation discards that write (idealisation I2), and no
statement says that the slot holds the receiver afterwards.
conditional: if the confirmation token slot can be locked, `install_confirmation_token_receiver`
returns `()`. In the Rust source the call also stores `Some(confirmation_token_receiver)` in the
slot. The translation drops that store: `deref_mut` is called, its result is discarded and the
receiver argument is not used, so no statement can say that the slot is set (blocked by
extraction). Hypotheses: the outcomes of `deref` on the `Arc` of the slot (it returns `m`), of
`Mutex::lock` on `m` (it returns the guard `g`) and of `deref_mut` on `g` (it returns `x`).
Intent: the doc comment enforcements.rs:388-390. -/
@[step]
theorem install_confirmation_token_receiver_spec (self : Enforcements)
    (confirmation_token_receiver : ByteReceiver)
    (m : Mutex (Option (ByteReceiver)))
    (g : MutexGuard (Option (ByteReceiver)))
    (x : Option (ByteReceiver) ×
      (Option (ByteReceiver) →
        MutexGuard (Option (ByteReceiver))))
    (hderef : arcDeref alloc.alloc.Global
      self.confirmation_token_receiver = ok m)
    (hlock : Mutex.lock m = ok (.Ok g)) (hmut : guardDerefMut g = ok x) :
    install_confirmation_token_receiver self confirmation_token_receiver
      ⦃ (result : Unit) =>
      result = () ⦄ := by
  unfold install_confirmation_token_receiver
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hderef as ⟨m', hm'⟩
  subst hm'
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hlock as ⟨g', hg'⟩
  subst hg'
  step as ⟨mg, hmg⟩
  cases hmg
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hmut

end keystore2.enforcements.Enforcements
