import Keystore2Verify.Specs.Defs.SuperKey

/-!
# Spec theorems for `SuperKeyManager::get_credential_encrypted_key_by_user_id_internal`

`get_credential_encrypted_key_by_user_id_internal` looks up the credential-encrypted super key
of a user in `user_keys` and returns a clone of its `Arc`. The statements are for the function
(a user with a key, a user with no key, and a user that is not in the map) and for the closure
that reads the key.

Source: "keystore2/src/super_key.rs"
-/

namespace keystore2.super_key.SuperKeyManager
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey

/-- **Spec theorem for `keystore2::super_key::{keystore2::super_key::SuperKeyManager}::get_credential_encrypted_key_by_user_id_internal`**

conditional: if `user_keys` has an entry `e` for `user`, the function returns
`e.credential_encrypted`: `Some(k)` as a clone of the same `Arc`, or `None`. If `user` is not a
key of `user_keys`, the function returns `None`. Nothing else changes (the Rust takes `&self`).
Hypotheses: the assumptions about `HashMap::get` on `user_keys` (read through `ents`) and
`Option::and_then` at the closure of this function; only when `user_keys` has an entry for
`user`: the assumptions about `Option::as_ref` and `Option::cloned` at `Arc<SuperKey>`, with the
observation `strong` of the clone, and the strong count of the key `k` of that entry stays at most
`isize::MAX` during the clone (above it `Arc::clone` aborts the process, a run that is not stated,
idealisation I5).
Intent: the doc comment of the caller `get_credential_encrypted_key_by_user_id`
(super_key.rs:414-415: the user's key once the user has unlocked since boot, `None` if the user
has not unlocked since boot) and of `UserSuperKeys::credential_encrypted`
(super_key.rs:266-272). -/
@[step]
theorem get_credential_encrypted_key_by_user_id_internal_spec
    (ents : UserKeyEntries) (hget : UserKeysGetSpec ents) (hand : CredentialAndThenSpec)
    (strong : SuperKeyArc → Nat) (self : SuperKeyManager) (user : utils.AndroidUserId)
    (hclone : ∀ e, (user, e) ∈ ents self.data.user_keys →
      OptionAsRefSpec SuperKeyArc ∧ OptionClonedArcSpec strong ∧
      ∀ k, e.credential_encrypted = some k → (strong k : Int) ≤ Std.Isize.max) :
    get_credential_encrypted_key_by_user_id_internal self user
      ⦃ (result : Option SuperKeyArc) =>
      (∀ e, (user, e) ∈ ents self.data.user_keys → result = e.credential_encrypted) ∧
      ((∀ e, (user, e) ∉ ents self.data.user_keys) → result = none) ⦄ := by
  sorry

end keystore2.super_key.SuperKeyManager

namespace keystore2.super_key.SuperKeyManager.get_credential_encrypted_key_by_user_id_internal.closure.Insts.CoreOpsFunctionFnOnceTupleShared0UserSuperKeysOptionArcSuperKey
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey

/-- **Spec theorem for `keystore2::super_key::{keystore2::super_key::SuperKeyManager}::get_credential_encrypted_key_by_user_id_internal::{impl core::ops::function::FnOnce<(&'_0 keystore2::super_key::UserSuperKeys,), core::option::Option<alloc::sync::Arc<keystore2::super_key::SuperKey>>> for keystore2::super_key::{keystore2::super_key::SuperKeyManager}::get_credential_encrypted_key_by_user_id_internal::{closure}<'_0>}::call_once`**

conditional: the closure that `get_credential_encrypted_key_by_user_id_internal` passes to
`Option::and_then` (super_key.rs:429), on the super keys `e` of a user, returns
`e.credential_encrypted`: `Some(k)` as a clone of the same `Arc`, or `None`. Hypotheses: the
assumptions about `Option::as_ref` and `Option::cloned` at `Arc<SuperKey>`, with the observation
`strong` of the clone; the strong count of the key stays at most `isize::MAX` during the clone
(above it `Arc::clone` aborts the process, a run that is not stated, idealisation I5).
Intent: the code super_key.rs:429 (`|e| e.credential_encrypted.as_ref().cloned()`) and the doc
comment of `UserSuperKeys::credential_encrypted` (super_key.rs:266-272). -/
@[step]
theorem call_once_spec (hasref : OptionAsRefSpec SuperKeyArc) (strong : SuperKeyArc → Nat)
    (hcl : OptionClonedArcSpec strong) (e : UserSuperKeys)
    (hstrong : ∀ k, e.credential_encrypted = some k → (strong k : Int) ≤ Std.Isize.max) :
    call_once () e ⦃ (result : Option SuperKeyArc) =>
      result = e.credential_encrypted ⦄ := by
  sorry

end keystore2.super_key.SuperKeyManager.get_credential_encrypted_key_by_user_id_internal.closure.Insts.CoreOpsFunctionFnOnceTupleShared0UserSuperKeysOptionArcSuperKey
