import Keystore2Verify.Specs.Defs.Database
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

/-- **Spec theorem for `keystore2::database::{impl core::clone::Clone for keystore2::database::AuthTokenEntry}::clone`**

conditional: `clone` never fails and returns an equal entry. Hypothesis:
`HardwareAuthTokenCloneSpec` (the `BootTime` clone is a copy). -/
@[step]
theorem clone_spec (self : database.AuthTokenEntry) (h : HardwareAuthTokenCloneSpec) :
    clone self ⦃ (result : database.AuthTokenEntry) =>
      result = self ⦄ := by
  unfold clone database.BootTime.Insts.CoreCloneClone.clone
  simp [h self.auth_token]

end keystore2.database.AuthTokenEntry.Insts.CoreCloneClone

namespace keystore2.database.AuthTokenEntry.satisfies.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SecureUserIdBool
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::database::{keystore2::database::AuthTokenEntry}::satisfies::{impl core::ops::function::FnOnce<(&'_0 keystore2::utils::SecureUserId,), bool> for keystore2::database::{keystore2::database::AuthTokenEntry}::satisfies::{closure}<'_0, '_1, '_2>}::call_once`**

exact: the predicate, with the captured entry `c.1` and authenticator type `c.2`, accepts either
matching SID when the authenticator types overlap.
Intent: database.rs:888-891. -/
@[step]
theorem call_once_spec (c : database.AuthTokenEntry.satisfies.closure)
    (sui : utils.SecureUserId) :
    call_once c sui ⦃ (result : Bool) =>
      result = decide ((sui = c.1.auth_token.userId ∨ sui = c.1.auth_token.authenticatorId) ∧
        (c.2 &&& c.1.auth_token.authenticatorType) ≠ 0#i32) ⦄ := by
  have hmut :
      database.AuthTokenEntry.satisfies.closure.Insts.CoreOpsFunctionFnMutTupleShared0SecureUserIdBool.call_mut
        c sui =
      ok (decide ((sui = c.1.auth_token.userId ∨ sui = c.1.auth_token.authenticatorId) ∧
        (c.2 &&& c.1.auth_token.authenticatorType) ≠ 0#i32), c) := by
    rcases c with ⟨ate, i⟩
    unfold
      database.AuthTokenEntry.satisfies.closure.Insts.CoreOpsFunctionFnMutTupleShared0SecureUserIdBool.call_mut
    by_cases h1 : sui = ate.auth_token.userId
    · by_cases h0 : (i &&& ate.auth_token.authenticatorType) = 0#i32
      · simp [h1, lift, h0]
      · have hb : (i &&& ate.auth_token.authenticatorType != 0#i32) = true := bne_iff_ne.mpr h0
        simp [h1, lift, h0, hb]
    · by_cases h2 : sui = ate.auth_token.authenticatorId
      · by_cases h0 : (i &&& ate.auth_token.authenticatorType) = 0#i32
        · simp [h2, lift, h0]
        · have hb : (i &&& ate.auth_token.authenticatorType != 0#i32) = true := bne_iff_ne.mpr h0
          simp [h2, lift, h0, hb]
      · simp [h1, h2]
  unfold call_once
  simp [hmut]

end keystore2.database.AuthTokenEntry.satisfies.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SecureUserIdBool

namespace keystore2.database.AuthTokenEntry
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database Keystore2Verify.Externals
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open satisfies.closure.Insts
  renaming CoreOpsFunctionFnMutTupleShared0SecureUserIdBool → satisfiesFnMut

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
  unfold satisfies
  simp only [core.slice.Slice.iter, bind_ok]
  let p : utils.SecureUserId → Bool := fun sid =>
    decide ((sid = self.auth_token.userId ∨ sid = self.auth_token.authenticatorId) ∧
      (auth_type &&& self.auth_token.authenticatorType) ≠ 0#i32)
  have hp : ∀ x ∈ List.drop 0 user_sids.val,
      satisfiesFnMut.call_mut (self, auth_type) x = ok (p x, (self, auth_type)) := by
    intro x _
    simp only [satisfies.closure.Insts.CoreOpsFunctionFnMutTupleShared0SecureUserIdBool.call_mut, p]
    by_cases h1 : x = self.auth_token.userId
    · by_cases h0 : (auth_type &&& self.auth_token.authenticatorType) = 0#i32
      · simp [h1, lift, h0]; rfl
      · have hb : (auth_type &&& self.auth_token.authenticatorType != 0#i32) = true :=
          bne_iff_ne.mpr h0
        simp [h1, lift, h0, hb]; rfl
    · by_cases h2 : x = self.auth_token.authenticatorId
      · by_cases h0 : (auth_type &&& self.auth_token.authenticatorType) = 0#i32
        · simp [h2, lift, h0]; rfl
        · have hb : (auth_type &&& self.auth_token.authenticatorType != 0#i32) = true :=
            bne_iff_ne.mpr h0
          simp [h2, lift, h0, hb]; rfl
      · simp [h1, h2]; rfl
  obtain ⟨it', hit', -⟩ :=
    h Keystore2Verify.ExternalsMore.DropSafe.satisfiesClosure
      ⟨user_sids, 0⟩ (self, auth_type) p hp
  simp [hit', p]

/-- **Spec theorem for `keystore2::database::{keystore2::database::AuthTokenEntry}::take_auth_token`**

exact: `take_auth_token` never fails and returns the token. -/
@[step]
theorem take_auth_token_spec (self : database.AuthTokenEntry) :
    take_auth_token self ⦃ (result : HardwareAuthToken.HardwareAuthToken) =>
      result = self.auth_token ⦄ := by
  unfold take_auth_token
  simp

/-- **Spec theorem for `keystore2::database::{keystore2::database::AuthTokenEntry}::challenge`**

exact: `challenge` never fails and returns the challenge of the token. -/
@[step]
theorem challenge_spec (self : database.AuthTokenEntry) :
    challenge self ⦃ (result : utils.Challenge) =>
      result = self.auth_token.challenge ⦄ := by
  unfold challenge
  simp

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
  simp

/-- **Spec theorem for `keystore2::database::{keystore2::database::AuthTokenEntry}::time_received`**

exact: `time_received` never fails and returns the time at which the token was received. -/
@[step]
theorem time_received_spec (self : database.AuthTokenEntry) :
    time_received self ⦃ (result : database.BootTime) =>
      result = self.time_received ⦄ := by
  unfold time_received
  simp

end keystore2.database.AuthTokenEntry.impl
