import Keystore2Verify.Specs.Defs.DatabasePerboot
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorems for `AuthTokenId`

`AuthTokenId` is the key of a token in the per-boot database: the `user_id`, the `auth_id` and the
`authenticator_type` of a `HardwareAuthToken`. The statements are for the derived `PartialEq::eq`,
`Ord::cmp` and `PartialOrd::partial_cmp`, and for `from_auth_token`. Each assumption about a called
function is taken only for the ids that reach the call.

Source: "keystore2/src/database/perboot.rs"
-/

namespace keystore2.database.perboot.AuthTokenId.Insts.CoreCmpPartialEqAuthTokenId
open Aeneas Aeneas.Std Result
open Keystore2Verify.DatabasePerboot

/-- **Spec theorem for
`keystore2::database::perboot::{impl core::cmp::PartialEq<keystore2::database::perboot::AuthTokenId> for keystore2::database::perboot::AuthTokenId}::eq`**

exact: when the `user_id`s differ, `eq` returns `false`. In the Rust source the other fields
are not compared on this path. When the `user_id`s are equal and the `auth_id`s differ, `eq`
returns `false`. In the Rust source `authenticator_type` is not compared on this path.
conditional: `eq` never fails and is `true` exactly when the three fields are equal.
Hypothesis: `HardwareAuthenticatorTypeEqSpec`, taken only when the `user_id`s and the `auth_id`s
are equal, because only that path compares the authenticator types.
Intent: the derived `PartialEq` of `AuthTokenId` (database/perboot.rs:28), field by field in
order. -/
@[step]
theorem eq_spec (self other : AuthTokenId)
    (hEq : self.user_id = other.user_id → self.auth_id = other.auth_id →
      HardwareAuthenticatorTypeEqSpec) :
    eq self other ⦃ (result : Bool) =>
      (result = true ↔ self = other) ⦄ := by
  unfold eq utils.SecureUserId.Insts.CoreCmpPartialEqSecureUserId.eq
  rcases self with ⟨u1, a1, t1⟩
  rcases other with ⟨u2, a2, t2⟩
  by_cases h1 : u1 = u2
  · by_cases h2 : a1 = a2
    · obtain ⟨r, hr, hiff⟩ := hEq h1 h2 t1 t2
      simp [h1, h2, hr, hiff]
    · simp [h1, h2]
  · simp [h1]

end keystore2.database.perboot.AuthTokenId.Insts.CoreCmpPartialEqAuthTokenId

namespace keystore2.database.perboot.AuthTokenId.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.DatabasePerboot

/-- **Spec theorem for
`keystore2::database::perboot::{impl core::cmp::Ord for keystore2::database::perboot::AuthTokenId}::cmp`**

exact: when the `user_id`s differ, `cmp` returns the signed order of the two numbers. When the
`user_id`s are equal and the `auth_id`s differ, `cmp` returns the signed order of the two `auth_id`
numbers.
conditional: `cmp` never fails and returns the lexicographic order of the signed `user_id`, the
signed `auth_id` and the backing `i32` of `authenticator_type`. When `user_id` and `auth_id` are
equal it is the signed order of the two `authenticator_type` values. Hypothesis: the assumption
about the traits of `HardwareAuthenticatorType`, taken only when the `user_id`s and the `auth_id`s
are equal, because only that path compares the authenticator types.
Intent: the derived `Ord` of `AuthTokenId` (database/perboot.rs:28), field by field in order,
and of the AIDL enum (fvs-harness/binder/src/lib.rs:471), which orders by the backing `i32`. -/
@[step]
theorem cmp_spec (self other : AuthTokenId)
    (h : self.user_id = other.user_id → self.auth_id = other.auth_id →
      ExternalsMore.HardwareAuthenticatorTypeTraitsSpec) :
    cmp self other ⦃ (result : Ordering) =>
      result = (compare (idNum self.user_id) (idNum other.user_id)).then
        ((compare (idNum self.auth_id) (idNum other.auth_id)).then
          (compare (self.authenticator_type : Std.I32).val
            (other.authenticator_type : Std.I32).val)) ⦄ := by
  unfold cmp utils.SecureUserId.Insts.CoreCmpOrd.cmp
  have hord1 : core.cmp.impls.OrdI64.cmp self.user_id other.user_id =
      compare (idNum self.user_id) (idNum other.user_id) := by
    simp [core.cmp.impls.OrdI64.cmp, idNum, compare, compareOfLessAndEq]
  have hord2 : core.cmp.impls.OrdI64.cmp self.auth_id other.auth_id =
      compare (idNum self.auth_id) (idNum other.auth_id) := by
    simp [core.cmp.impls.OrdI64.cmp, idNum, compare, compareOfLessAndEq]
  simp only [bind_ok, hord1]
  cases hc1 : compare (idNum self.user_id) (idNum other.user_id) with
  | lt => simp
  | gt => simp
  | eq =>
    have h1 : self.user_id = other.user_id := by
      have hval : (self.user_id : Std.I64).val = (other.user_id : Std.I64).val := by
        simp [idNum, compare, compareOfLessAndEq] at hc1
        split at hc1
        · cases hc1
        · split at hc1
          · assumption
          · cases hc1
      exact Std.IScalar.val_eq_imp _ _ hval
    simp only [hord2]
    cases hc2 : compare (idNum self.auth_id) (idNum other.auth_id) with
    | lt => simp
    | gt => simp
    | eq =>
      have h2 : self.auth_id = other.auth_id := by
        have hval : (self.auth_id : Std.I64).val = (other.auth_id : Std.I64).val := by
          simp [idNum, compare, compareOfLessAndEq] at hc2
          split at hc2
          · cases hc2
          · split at hc2
            · assumption
            · cases hc2
        exact Std.IScalar.val_eq_imp _ _ hval
      have h3 := (h h1 h2).2 self.authenticator_type other.authenticator_type
      simp [h3]

end keystore2.database.perboot.AuthTokenId.Insts.CoreCmpOrd

namespace keystore2.database.perboot.AuthTokenId.Insts.CoreCmpPartialOrdAuthTokenId
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::perboot::{impl core::cmp::PartialOrd<keystore2::database::perboot::AuthTokenId> for keystore2::database::perboot::AuthTokenId}::partial_cmp`**

exact: if `cmp` returns `ok o`, then `partial_cmp` returns `ok (some o)`.
conditional: with the spec of `cmp` (`CoreCmpOrd.cmp_spec`) this is `Some` of the lexicographic
order of the fields. Hypothesis: the call of `cmp` returns. If `cmp` fails, so does
`partial_cmp`.
Intent: the derived `PartialOrd` of `AuthTokenId` (database/perboot.rs:28), which agrees with the
derived `Ord`. -/
@[step]
theorem partial_cmp_spec (self other : AuthTokenId)
    (h : CoreCmpOrd.cmp self other ⦃ fun _ => True ⦄) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      ∃ o, CoreCmpOrd.cmp self other = ok o ∧ result = some o ⦄ := by
  obtain ⟨o, ho, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp h
  unfold partial_cmp
  simp [ho]

end keystore2.database.perboot.AuthTokenId.Insts.CoreCmpPartialOrdAuthTokenId

namespace keystore2.database.perboot.AuthTokenId
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for
`keystore2::database::perboot::{keystore2::database::perboot::AuthTokenId}::from_auth_token`**

exact: `from_auth_token` never fails. It copies `userId`, `authenticatorId` and
`authenticatorType` of the token. The other fields of the token are not used.
Intent: `from_auth_token` (database/perboot.rs:36-42) builds the id from the user id, the
authenticator id and the authenticator type of the token. -/
@[step]
theorem from_auth_token_spec (tok : HardwareAuthToken.HardwareAuthToken) :
    from_auth_token tok ⦃ (result : AuthTokenId) =>
      result =
        { user_id := tok.userId, auth_id := tok.authenticatorId,
          authenticator_type := tok.authenticatorType } ⦄ := by
  unfold from_auth_token
  simp

end keystore2.database.perboot.AuthTokenId

namespace Keystore2Verify.DatabasePerboot
open Aeneas Aeneas.Std Result keystore2
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open database.perboot
open AuthTokenId.Insts
open CoreCmpPartialEqAuthTokenId renaming eq → idEq
open CoreCmpOrd renaming cmp → idCmp
open CoreCmpPartialOrdAuthTokenId renaming partial_cmp → idPartialCmp
open HardwareAuthenticatorType.HardwareAuthenticatorType.Insts
open CoreCmpPartialEqHardwareAuthenticatorType renaming eq → hatyEq
open HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpOrd renaming cmp → hatyCmp

/-- exact: when `user_id` and `auth_id` are equal, `eq` returns what the equality of the two
`authenticator_type` values returns (`ok` or `fail`). -/
theorem auth_token_id_eq_same_ids (a b : AuthTokenId) (h1 : a.user_id = b.user_id)
    (h2 : a.auth_id = b.auth_id) :
    idEq a b
      = hatyEq a.authenticator_type b.authenticator_type := by
  unfold idEq utils.SecureUserId.Insts.CoreCmpPartialEqSecureUserId.eq
  simp [h1, h2]

end Keystore2Verify.DatabasePerboot
