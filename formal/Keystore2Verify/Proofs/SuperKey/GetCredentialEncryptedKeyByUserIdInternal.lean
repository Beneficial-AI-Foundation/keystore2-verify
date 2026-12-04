import Keystore2Verify.Specs.Defs.SuperKey

namespace Keystore2Verify.SuperKey
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.Globals

/-- conditional: if `user_keys` has an entry for `user` whose `credential_encrypted` is
`Some(k)`, the function returns `Some(k)`: a clone of the same `Arc`. Nothing else changes (the
Rust takes `&self`). Hypotheses: the assumptions about `HashMap::get` on `user_keys` (read through
`ents`), `Option::and_then` at the closure of this function, `Option::as_ref` and
`Option::cloned` at `Arc<SuperKey>`, with the observation `strong` of the clone; the strong count
of `k` stays at most `isize::MAX` during the clone (above it `Arc::clone` aborts the process, a
run that is not stated, idealisation I5).
Intent: the doc comment of the caller `get_credential_encrypted_key_by_user_id`
(super_key.rs:414-415: the user's key once the user has unlocked since boot) and of
`UserSuperKeys::credential_encrypted` (super_key.rs:266-272). -/
theorem SuperKeyManager_get_credential_encrypted_key_by_user_id_internal_some
    (ents : UserKeyEntries) (hget : UserKeysGetSpec ents) (hand : CredentialAndThenSpec)
    (hasref : OptionAsRefSpec SuperKeyArc) (strong : SuperKeyArc → Nat)
    (hcl : OptionClonedArcSpec strong)
    (self : super_key.SuperKeyManager) (user : utils.AndroidUserId)
    (e : super_key.UserSuperKeys) (k : SuperKeyArc)
    (he : (user, e) ∈ ents self.data.user_keys) (hk : e.credential_encrypted = some k)
    (hstrong : (strong k : Int) ≤ Std.Isize.max) :
    super_key.SuperKeyManager.get_credential_encrypted_key_by_user_id_internal self user =
      ok (some k) := by
  sorry

/-- conditional: if `user` is not a key of `user_keys`, the function returns `None`.
Hypotheses: the assumptions about `HashMap::get` on `user_keys` and about `Option::and_then` at
the closure of this function. -/
theorem SuperKeyManager_get_credential_encrypted_key_by_user_id_internal_no_user
    (ents : UserKeyEntries) (hget : UserKeysGetSpec ents) (hand : CredentialAndThenSpec)
    (self : super_key.SuperKeyManager) (user : utils.AndroidUserId)
    (h : ∀ e, (user, e) ∉ ents self.data.user_keys) :
    super_key.SuperKeyManager.get_credential_encrypted_key_by_user_id_internal self user =
      ok none := by
  sorry

/-- conditional: if `user_keys` has an entry for `user` whose `credential_encrypted` is `None`,
the function returns `None`. Hypotheses: the assumptions about `HashMap::get` on `user_keys`,
`Option::and_then` at the closure of this function, `Option::as_ref` and `Option::cloned` at
`Arc<SuperKey>` (with any observation `strong`: `None` is not cloned).
Intent: the doc comment of the caller `get_credential_encrypted_key_by_user_id`
(super_key.rs:414-415: `None` if the user has not unlocked since boot). -/
theorem SuperKeyManager_get_credential_encrypted_key_by_user_id_internal_none
    (ents : UserKeyEntries) (hget : UserKeysGetSpec ents) (hand : CredentialAndThenSpec)
    (hasref : OptionAsRefSpec SuperKeyArc) (strong : SuperKeyArc → Nat)
    (hcl : OptionClonedArcSpec strong)
    (self : super_key.SuperKeyManager) (user : utils.AndroidUserId)
    (e : super_key.UserSuperKeys)
    (he : (user, e) ∈ ents self.data.user_keys) (hk : e.credential_encrypted = none) :
    super_key.SuperKeyManager.get_credential_encrypted_key_by_user_id_internal self user =
      ok none := by
  sorry

open super_key.SuperKeyManager.get_credential_encrypted_key_by_user_id_internal.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared0UserSuperKeysOptionArcSuperKey → credentialFnOnce in
/-- conditional: the closure that `get_credential_encrypted_key_by_user_id_internal` passes to
`Option::and_then` (super_key.rs:429), on the super keys `e` of a user, returns
`e.credential_encrypted`: `Some(k)` as a clone of the same `Arc`, or `None`. Hypotheses: the
assumptions about `Option::as_ref` and `Option::cloned` at `Arc<SuperKey>`, with the observation
`strong` of the clone; the strong count of the key stays at most `isize::MAX` during the clone
(above it `Arc::clone` aborts the process, a run that is not stated, idealisation I5).
Intent: the code super_key.rs:429 (`|e| e.credential_encrypted.as_ref().cloned()`) and the doc
comment of `UserSuperKeys::credential_encrypted` (super_key.rs:266-272). -/
theorem SuperKeyManager_get_credential_encrypted_key_by_user_id_internal_closure
    (hasref : OptionAsRefSpec SuperKeyArc) (strong : SuperKeyArc → Nat)
    (hcl : OptionClonedArcSpec strong) (e : super_key.UserSuperKeys)
    (hstrong : ∀ k, e.credential_encrypted = some k → (strong k : Int) ≤ Std.Isize.max) :
    credentialFnOnce.call_once () e = ok e.credential_encrypted := by
  sorry

end Keystore2Verify.SuperKey
