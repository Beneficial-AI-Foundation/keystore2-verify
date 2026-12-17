import Keystore2Verify.Specs.Defs.DatabasePerboot
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.Database.AuthTokenEntry
import Keystore2Verify.Proofs.DatabasePerboot.AuthTokenId

/-!
# Spec theorems for `AuthTokenEntryWrap`

`AuthTokenEntryWrap` wraps an authentication token with the time it was received. Its `Clone`,
`Hash` and `PartialEq` compare and hash only the three fields that make the `AuthTokenId` of the
token. The statements are for `clone`, `hash` and `eq`.

Source: "keystore2/src/database/perboot.rs"
-/

namespace keystore2.database.perboot.AuthTokenEntryWrap.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open Keystore2Verify.DatabasePerboot

/-- **Spec theorem for
`keystore2::database::perboot::{impl core::clone::Clone for keystore2::database::perboot::AuthTokenEntryWrap}::clone`**

conditional: `clone` returns an entry equal to `self`. Hypothesis:
`HardwareAuthTokenCloneSpec`.
Intent: the derived `Clone` of `AuthTokenEntryWrap` (database/perboot.rs:47), which clones the
wrapped entry. -/
@[step]
theorem clone_spec (self : AuthTokenEntryWrap) (hC : HardwareAuthTokenCloneSpec) :
    clone self ⦃ (result : AuthTokenEntryWrap) =>
      result = self ⦄ := by
  unfold clone database.AuthTokenEntry.Insts.CoreCloneClone.clone
    database.BootTime.Insts.CoreCloneClone.clone
  simp [hC self.auth_token]

end keystore2.database.perboot.AuthTokenEntryWrap.Insts.CoreCloneClone

namespace keystore2.database.perboot.AuthTokenEntryWrap.Insts.CoreCmpPartialEqAuthTokenEntryWrap
open Aeneas Aeneas.Std Result
open Keystore2Verify.DatabasePerboot

/-- **Spec theorem for
`keystore2::database::perboot::{impl core::cmp::PartialEq<keystore2::database::perboot::AuthTokenEntryWrap> for keystore2::database::perboot::AuthTokenEntryWrap}::eq`**

exact: if the `user_id`s or the `auth_id`s of the two tokens differ, `eq` returns `false`.
The `time_received` fields take no part.
conditional: `eq` never fails and is `true` exactly when the three identifying fields of the
two tokens are equal. Hypothesis: `HardwareAuthenticatorTypeEqSpec`, taken only when the
`user_id`s and the `auth_id`s of the two tokens are equal, because only that path compares the
authenticator types.
Intent: the comment at database/perboot.rs:45-46 (`Eq` works only on the `AuthTokenId` part of
the entry) and `eq` (database/perboot.rs:57-60), which compares the two `AuthTokenId`s. -/
@[step]
theorem eq_spec (self other : AuthTokenEntryWrap)
    (hEq : self.auth_token.userId = other.auth_token.userId →
      self.auth_token.authenticatorId = other.auth_token.authenticatorId →
      HardwareAuthenticatorTypeEqSpec) :
    eq self other ⦃ (result : Bool) =>
      (result = true ↔ idOf self.auth_token = idOf other.auth_token) ⦄ := by
  unfold eq AuthTokenId.from_auth_token AuthTokenId.Insts.CoreCmpPartialEqAuthTokenId.eq
    utils.SecureUserId.Insts.CoreCmpPartialEqSecureUserId.eq
  by_cases h1 : self.auth_token.userId = other.auth_token.userId
  · by_cases h2 : self.auth_token.authenticatorId = other.auth_token.authenticatorId
    · obtain ⟨r, hr, hiff⟩ :=
        hEq h1 h2 self.auth_token.authenticatorType other.auth_token.authenticatorType
      simp [h1, h2, hr, hiff, idOf]
    · simp [h1, h2, idOf]
  · simp [h1, idOf]

end keystore2.database.perboot.AuthTokenEntryWrap.Insts.CoreCmpPartialEqAuthTokenEntryWrap

namespace Keystore2Verify.DatabasePerboot
open Aeneas Aeneas.Std Result keystore2
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open database.perboot
open AuthTokenEntryWrap.Insts
open CoreCloneClone renaming clone → wrapClone
open CoreHashHash renaming hash → wrapHash
open CoreCmpPartialEqAuthTokenEntryWrap renaming eq → wrapEq
open AuthTokenId.Insts.CoreHashHash renaming hash → idHash
open HardwareAuthToken.HardwareAuthToken.Insts.CoreCloneClone renaming clone → hatClone
open HardwareAuthenticatorType.HardwareAuthenticatorType.Insts
open CoreCmpPartialEqHardwareAuthenticatorType renaming eq → hatyEq

/-- exact: `hash` feeds the `AuthTokenId` of the token into the hasher and returns what that hash
returns (`ok` or `fail`). The `time_received` field and the fields of the token other than the
three that make the id take no part. -/
theorem auth_token_entry_wrap_hash {H : Type} (inst : core.hash.Hasher H)
    (self : AuthTokenEntryWrap) (state : H) :
    wrapHash inst self state
      = idHash inst (idOf self.auth_token) state := by
  unfold wrapHash AuthTokenId.from_auth_token idOf
  simp only [bind_ok]

end Keystore2Verify.DatabasePerboot

namespace keystore2.database.perboot.AuthTokenEntryWrap.Insts.CoreHashHash
open Aeneas Aeneas.Std Result
open Keystore2Verify.DatabasePerboot

/-- **Spec theorem for `keystore2::database::perboot::AuthTokenEntryWrap::hash`**

boundary(AuthTokenId::hash): `AuthTokenId::hash` calls opaque `core::hash::Hash` instances for
`i64` and `HardwareAuthenticatorType`, so its termination on `idOf self.auth_token` and `state`
is taken as `h_id_hash`.
conditional: when `AuthTokenId::hash` returns on `idOf self.auth_token` and `state`,
`AuthTokenEntryWrap::hash` returns that same hasher state `result`. Furthermore, every entry
`other` with `idOf other.auth_token = idOf self.auth_token` hashes to the exact same `result`
from `state` regardless of `time_received`, `challenge`, `timestamp`, or `mac`, maintaining
consistency between `Hash` and `PartialEq` for `HashSet`.
Intent: database/perboot.rs:45-54 (`Hash` delegates to `AuthTokenId::from_auth_token` so `HashSet`
keys entries solely by `user_id`, `auth_id`, and `authenticator_type`). -/
@[step]
theorem hash_spec {H : Type} (corehashHasherInst : core.hash.Hasher H)
    (self : AuthTokenEntryWrap) (state : H)
    (h_id_hash : AuthTokenId.Insts.CoreHashHash.hash corehashHasherInst
      (idOf self.auth_token) state ⦃ fun _ => True ⦄) :
    hash corehashHasherInst self state ⦃ (result : H) =>
      AuthTokenId.Insts.CoreHashHash.hash corehashHasherInst
        (idOf self.auth_token) state = ok result ∧
      ∀ other : AuthTokenEntryWrap,
        idOf other.auth_token = idOf self.auth_token →
        hash corehashHasherInst other state = ok result ⦄ := by
  unfold hash
  step*
  have hati : ati = idOf self.auth_token := by
    rw [ati_post]
    rfl
  rw [hati]
  step with Keystore2Verify.StepAdapters.spec_with_eq h_id_hash as ⟨res, hres⟩
  refine ⟨hres, fun other hid => ?_⟩
  unfold AuthTokenId.from_auth_token
  simp only [bind_ok]
  change AuthTokenId.Insts.CoreHashHash.hash corehashHasherInst (idOf other.auth_token) state =
    ok res
  rw [hid, hres]

end keystore2.database.perboot.AuthTokenEntryWrap.Insts.CoreHashHash
