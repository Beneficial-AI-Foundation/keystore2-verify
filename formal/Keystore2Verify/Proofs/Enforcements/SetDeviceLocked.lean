/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `Enforcements::set_device_locked`

`set_device_locked` removes a user from the set of unlocked users or inserts the user.
The translation drops the new set, so the statement says only that the function returns.

Source: "keystore2/src/enforcements.rs"
-/

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open std.sync.poison
open std.sync.poison.mutex
open MutexGuard.Insts
open CoreOpsDerefDerefMut renaming deref_mut → guardDerefMut

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::Enforcements}::set_device_locked`**

dropped write: the user is removed from or inserted into the set of unlocked users through
the mutex guard (enforcements.rs:719-725); the translation discards the new set (idealisation
I2), and no statement says which users the set holds afterwards.
conditional: the function returns `()`. In the Rust source, if `device_locked_status` is
`true` ("locked"), it removes the user from the set, and if it is `false` ("unlocked"), it inserts
the user. The translation discards the new set that `remove` and `insert` return, and the write
back of `deref_mut`, so no statement can say that the set changed (blocked by extraction).
Hypotheses: the outcomes of `Mutex::lock` (the guard `g`) and of `deref_mut` on `g` (the set
`hs`); when the status is `true`, that `remove` on `hs` and `user` returns; when it is `false`,
that `insert` on `hs` and `user` returns.
Intent: the doc comment enforcements.rs:717. -/
@[step]
theorem set_device_locked_spec (self : Enforcements) (user : utils.AndroidUserId)
    (device_locked_status : Bool)
    (g : MutexGuard UserSet) (f : UserSet → MutexGuard UserSet) (hs : UserSet)
    (hlock : Mutex.lock self.device_unlocked_set = ok (.Ok g))
    (hmut : guardDerefMut g = ok (hs, f))
    (hrem : device_locked_status = true → ∃ r, userSetRemove hs user = ok r)
    (hins : device_locked_status = false → ∃ r, userSetInsert hs user = ok r) :
    set_device_locked self user device_locked_status ⦃ (result : Unit) =>
      result = () ⦄ := by
  unfold set_device_locked
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hlock as ⟨g', hg'⟩
  subst hg'
  step as ⟨mg, hmg⟩
  cases hmg
  cases device_locked_status with
  | true =>
    simp only [↓reduceIte]
    obtain ⟨r, hr⟩ := hrem rfl
    dsimp only [userSetRemove] at hr
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hmut as ⟨hs', f', hhs', hf'⟩
    subst hhs'
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hr
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r, hr⟩ := hins rfl
    dsimp only [userSetInsert] at hr
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hmut as ⟨hs', f', hhs', hf'⟩
    subst hhs'
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hr

end keystore2.enforcements.Enforcements
