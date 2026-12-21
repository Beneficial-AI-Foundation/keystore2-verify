/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.Database.BootTime

/-!
# Spec theorems for `AuthTokenEntry`

An `AuthTokenEntry` pairs a hardware auth token with the time at which keystore2 received
it. The statements cover `clone`, the accessors `auth_token`, `take_auth_token`,
`time_received` and `challenge`, and `satisfies`, which tests the token against a list of
secure user ids and an authenticator type, together with the closure that `satisfies`
passes to `Iter::any`.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.AuthTokenEntry.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database Keystore2Verify.Externals

/-- **Spec theorem for
`keystore2::database::{impl core::clone::Clone for keystore2::database::AuthTokenEntry}::clone`**

conditional: `clone` never fails and returns an equal entry. Hypothesis:
`HardwareAuthTokenCloneSpec` (the `BootTime` clone is a copy). -/
@[step]
theorem clone_spec (self : database.AuthTokenEntry) (h : HardwareAuthTokenCloneSpec) :
    clone self ⦃ (result : database.AuthTokenEntry) =>
      result = self ⦄ := by
  unfold clone
  step*
  subst hat_post bt_post
  rfl

end keystore2.database.AuthTokenEntry.Insts.CoreCloneClone

namespace keystore2.database.AuthTokenEntry.satisfies.closure.Insts
namespace CoreOpsFunctionFnOnceTupleShared0SecureUserIdBool
open Aeneas Aeneas.Std Result

open database.AuthTokenEntry.satisfies.closure.Insts
  renaming CoreOpsFunctionFnMutTupleShared0SecureUserIdBool → fnMut

private theorem call_mut_spec (c : database.AuthTokenEntry.satisfies.closure)
    (sui : utils.SecureUserId) :
    fnMut.call_mut c sui ⦃ (r : Bool × database.AuthTokenEntry.satisfies.closure) =>
      r = (decide ((sui = c.1.auth_token.userId ∨ sui = c.1.auth_token.authenticatorId) ∧
        (c.2 &&& c.1.auth_token.authenticatorType) ≠ 0#i32), c) ⦄ := by
  rcases c with ⟨ate, i⟩
  unfold fnMut.call_mut
  step*
  · refine Prod.ext ?_ rfl
    have hi2 : i2 = i &&& ate.auth_token.authenticatorType := IScalar.val_eq_imp _ _ i2_post
    subst hi2
    exact Bool.eq_iff_iff.mpr (by simp only [bne_iff_ne, decide_eq_true_eq, true_or, true_and])
  · refine Prod.ext ?_ rfl
    have hi2 : i2 = i &&& ate.auth_token.authenticatorType := IScalar.val_eq_imp _ _ i2_post
    subst hi2
    exact Bool.eq_iff_iff.mpr (by simp only [bne_iff_ne, decide_eq_true_eq, or_true, true_and])

/-- **Spec theorem for
`keystore2::database::{keystore2::database::AuthTokenEntry}::satisfies::{impl
core::ops::function::FnOnce<(&'_0 keystore2::utils::SecureUserId,), bool> for
keystore2::database::{keystore2::database::AuthTokenEntry}::satisfies::{closure}<'_0, '_1,
'_2>}::call_once`**

exact: the predicate, with the captured entry `c.1` and authenticator type `c.2`, accepts either
matching SID when the authenticator types overlap.
Intent: database.rs:888-891. -/
@[step]
theorem call_once_spec (c : database.AuthTokenEntry.satisfies.closure)
    (sui : utils.SecureUserId) :
    call_once c sui ⦃ (result : Bool) =>
      result = decide ((sui = c.1.auth_token.userId ∨ sui = c.1.auth_token.authenticatorId) ∧
        (c.2 &&& c.1.auth_token.authenticatorType) ≠ 0#i32) ⦄ := by
  unfold call_once
  step with call_mut_spec c sui
  simp_all only

end CoreOpsFunctionFnOnceTupleShared0SecureUserIdBool
end keystore2.database.AuthTokenEntry.satisfies.closure.Insts

namespace keystore2.database.AuthTokenEntry
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database Keystore2Verify.Externals
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open satisfies.closure.Insts
  renaming CoreOpsFunctionFnMutTupleShared0SecureUserIdBool → satisfiesFnMut
open satisfies.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SecureUserIdBool
  renaming call_mut_spec → satisfiesCallMutSpec

/-- **Spec theorem for `keystore2::database::{keystore2::database::AuthTokenEntry}::satisfies`**

conditional: `satisfies` never fails. It returns `true` exactly when some user id `sid` of the
list equals the `userId` or the `authenticatorId` of the token, and the bitwise `and` of
`auth_type` and the `authenticatorType` of the token is not zero. The empty list gives `false`.
Hypothesis: `IterAnySpec` for the closure (assumption about `Iter::any`). -/
@[step]
theorem satisfies_spec (self : database.AuthTokenEntry) (user_sids : Slice utils.SecureUserId)
    (auth_type : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (h : IterAnySpec satisfiesFnMut) :
    satisfies self user_sids auth_type ⦃ (result : Bool) =>
      result = true ↔ ∃ sid ∈ user_sids.val,
        (sid = self.auth_token.userId ∨ sid = self.auth_token.authenticatorId) ∧
        (auth_type &&& self.auth_token.authenticatorType) ≠ 0#i32 ⦄ := by
  let c : satisfies.closure := (self, auth_type)
  let p : utils.SecureUserId → Bool := fun sid =>
    decide ((sid = self.auth_token.userId ∨ sid = self.auth_token.authenticatorId) ∧
      (auth_type &&& self.auth_token.authenticatorType) ≠ 0#i32)
  have hp : ∀ x ∈ List.drop 0 user_sids.val,
      satisfiesFnMut.call_mut c x = ok (p x, c) := fun x _ =>
    Keystore2Verify.SpecStyle.spec_eq_iff_ok.mp (satisfiesCallMutSpec c x)
  have hiter : core.slice.Slice.iter user_sids ⦃ it => it = ⟨user_sids, 0⟩ ⦄ := by
    unfold core.slice.Slice.iter
    step*
  have hany : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      satisfiesFnMut ⟨user_sids, 0⟩ c
      ⦃ r => r.1 = (List.drop 0 user_sids.val).any p ⦄ := by
    obtain ⟨it', hit', -⟩ := h Keystore2Verify.ExternalsMore.DropSafe.satisfiesClosure
      ⟨user_sids, 0⟩ c p hp
    exact Keystore2Verify.SpecStyle.spec_of_ok hit' rfl
  unfold satisfies
  step with hiter as ⟨it, hit⟩
  subst hit
  step with hany as ⟨b, _, hb⟩
  rw [hb, List.drop_zero, List.any_eq_true]
  simp only [decide_eq_true_eq]

/-- **Spec theorem for
`keystore2::database::{keystore2::database::AuthTokenEntry}::take_auth_token`**

exact: `take_auth_token` never fails and returns the token. -/
@[step]
theorem take_auth_token_spec (self : database.AuthTokenEntry) :
    take_auth_token self ⦃ (result : HardwareAuthToken.HardwareAuthToken) =>
      result = self.auth_token ⦄ := by
  unfold take_auth_token
  step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::AuthTokenEntry}::challenge`**

exact: `challenge` never fails and returns the challenge of the token. -/
@[step]
theorem challenge_spec (self : database.AuthTokenEntry) :
    challenge self ⦃ (result : utils.Challenge) =>
      result = self.auth_token.challenge ⦄ := by
  unfold challenge
  step*

end keystore2.database.AuthTokenEntry

namespace keystore2.database.AuthTokenEntry.impl
open Aeneas Aeneas.Std Result
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for `keystore2::database::{keystore2::database::AuthTokenEntry}::auth_token`**

exact: `auth_token` never fails and returns the token. -/
@[step]
theorem auth_token_spec (self : database.AuthTokenEntry) :
    auth_token self ⦃ (result : HardwareAuthToken.HardwareAuthToken) =>
      result = self.auth_token ⦄ := by
  unfold auth_token
  step*

/-- **Spec theorem for `keystore2::database::{keystore2::database::AuthTokenEntry}::time_received`**

exact: `time_received` never fails and returns the time at which the token was received. -/
@[step]
theorem time_received_spec (self : database.AuthTokenEntry) :
    time_received self ⦃ (result : database.BootTime) =>
      result = self.time_received ⦄ := by
  unfold time_received
  step*

end keystore2.database.AuthTokenEntry.impl
