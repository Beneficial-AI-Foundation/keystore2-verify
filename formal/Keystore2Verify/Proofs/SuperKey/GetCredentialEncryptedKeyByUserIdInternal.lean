/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Proofs.Lemmas.StepAdapters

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

/-- **Spec theorem for
`keystore2::super_key::{keystore2::super_key::SuperKeyManager}::
get_credential_encrypted_key_by_user_id_internal`**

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
  have hget' := Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hget self.data.user_keys user)
  unfold get_credential_encrypted_key_by_user_id_internal
  step with hget' as ⟨o, ho_iff⟩
  have huniq : ∀ {v1 v2 : UserSuperKeys},
      (user, v1) ∈ ents self.data.user_keys → (user, v2) ∈ ents self.data.user_keys → v1 = v2 := by
    intro v1 v2 h1 h2
    exact Option.some.inj (((ho_iff v1).mpr h1).symm.trans ((ho_iff v2).mpr h2))
  cases o with
  | none =>
    have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr
      (hand.1 Keystore2Verify.ExternalsMore.DropSafe.captureless ())
    step*
    exact ⟨fun e he => (nomatch ((ho_iff e).mpr he)), fun _ => result_post⟩
  | some e =>
    have hmem : (user, e) ∈ ents self.data.user_keys := (ho_iff e).mp rfl
    obtain ⟨hasref, hcl, hstrong⟩ := hclone e hmem
    rw [hand.2 e ()]
    have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hasref e.credential_encrypted)
    have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hcl e.credential_encrypted hstrong)
    open get_credential_encrypted_key_by_user_id_internal.closure.Insts in
    unfold CoreOpsFunctionFnOnceTupleShared0UserSuperKeysOptionArcSuperKey
      CoreOpsFunctionFnOnceTupleShared0UserSuperKeysOptionArcSuperKey.call_once
    step as ⟨o1, ho1⟩
    subst ho1
    step*
    subst result_post
    exact ⟨fun e' he' => by rw [huniq hmem he'], fun hno => False.elim (hno e hmem)⟩

end keystore2.super_key.SuperKeyManager

namespace keystore2.super_key.SuperKeyManager.get_credential_encrypted_key_by_user_id_internal
namespace closure.Insts
namespace CoreOpsFunctionFnOnceTupleShared0UserSuperKeysOptionArcSuperKey
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey

/-- **Spec theorem for
`keystore2::super_key::{keystore2::super_key::SuperKeyManager}::
get_credential_encrypted_key_by_user_id_internal::{impl
core::ops::function::FnOnce<(&'_0 keystore2::super_key::UserSuperKeys,),
core::option::Option<alloc::sync::Arc<keystore2::super_key::SuperKey>>> for
keystore2::super_key::{keystore2::super_key::SuperKeyManager}::
get_credential_encrypted_key_by_user_id_internal::{closure}<'_0>}::call_once`**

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
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hasref e.credential_encrypted)
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hcl e.credential_encrypted hstrong)
  unfold call_once
  step*

end CoreOpsFunctionFnOnceTupleShared0UserSuperKeysOptionArcSuperKey
end closure.Insts
end keystore2.super_key.SuperKeyManager.get_credential_encrypted_key_by_user_id_internal
