/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.Enforcements.FindAuthToken

/-!
# Spec theorems for `Enforcements::get_last_auth_time`

`get_last_auth_time` returns the time at which the latest token for a secure user ID and an
authenticator type was received, or `None` when no token matches. The spec theorem takes the
outcome of the search for the token as a hypothesis; the failure of the search stays an
equation.

Source: "keystore2/src/enforcements.rs"
-/

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open enforcements.Enforcements.get_last_auth_time.closure.Insts renaming
  CoreOpsFunctionFnTupleShared2AuthTokenEntryBool → lastAuthPredicate

/-- conditional: if the search for a token that satisfies `(sid, auth_type)` fails with `er` (a
panic when the thread-local database cannot be accessed or when its cell is mutably borrowed),
`get_last_auth_time` fails with `er`. Hypothesis: the outcome of `find_auth_token` with the
predicate for `sid` and `auth_type`.
Intent: enforcements.rs:846; the failure of the search is passed on. -/
theorem get_last_auth_time_search_fails (self : enforcements.Enforcements)
    (sid : utils.SecureUserId) (auth_type : AuthType) (er : Error)
    (hfind : enforcements.Enforcements.find_auth_token lastAuthPredicate (sid, auth_type)
      = fail er) :
    enforcements.Enforcements.get_last_auth_time self sid auth_type = fail er := by
  simp [enforcements.Enforcements.get_last_auth_time, hfind]

end Keystore2Verify.Enforcements

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open get_last_auth_time.closure.Insts renaming
  CoreOpsFunctionFnTupleShared2AuthTokenEntryBool → lastAuthPredicate

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::Enforcements}::get_last_auth_time`**

conditional: if the search for a token that satisfies `(sid, auth_type)` returns `o`,
`get_last_auth_time` returns the time at which the entry of `o` was received: `None` when the
search finds nothing, and `Some e.time_received` when it finds the entry `e` (the most recently
received matching token). What the outcome of the search means is
`find_auth_token_closure_search` with `get_last_auth_time_predicate`. Hypothesis: the outcome of
`find_auth_token` with the predicate for `sid` and `auth_type` is `o`; its failure is the
equation `get_last_auth_time_search_fails`.
Intent: the doc comment of `get_last_auth_time`, enforcements.rs:839. -/
@[step]
theorem get_last_auth_time_spec (self : Enforcements) (sid : utils.SecureUserId)
    (auth_type : AuthType) (o : Option database.AuthTokenEntry)
    (hfind : find_auth_token lastAuthPredicate (sid, auth_type) = ok o) :
    get_last_auth_time self sid auth_type ⦃ (result : Option database.BootTime) =>
      result = o.map (fun e => e.time_received) ⦄ := by
  unfold get_last_auth_time
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hfind as ⟨o', ho'⟩
  subst ho'
  cases o' with
  | none =>
    unfold core.option.Option.map
    step*
    rfl
  | some e =>
    unfold core.option.Option.map
    dsimp only
    unfold
      get_last_auth_time.closure_1.Insts.CoreOpsFunctionFnOnceTupleAuthTokenEntryBootTime.call_once
      database.AuthTokenEntry.impl.time_received
    step*
    rfl

end keystore2.enforcements.Enforcements
