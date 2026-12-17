/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.Database.AuthTokenEntry
import Keystore2Verify.Proofs.Database.BootTime
import Keystore2Verify.Proofs.Enforcements.FindAuthToken

/-!
# Spec theorems for `Enforcements::get_auth_tokens`

`get_auth_tokens` returns an auth token and a timestamp token for a challenge or for a
maximum age. It makes at most two searches of the per-boot token set, one by challenge and
one by age. The spec theorem takes the outcome of each search as a hypothesis. The statements
about a failure of a search or of the secure clock stay equations.

Source: "keystore2/src/enforcements.rs"
-/

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open enforcements.Enforcements.get_auth_tokens
open closure.Insts renaming CoreOpsFunctionFnTupleShared3AuthTokenEntryBool → byChallenge
open closure_1.Insts renaming CoreOpsFunctionFnTupleShared4AuthTokenEntryBool → byAge
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open HardwareAuthenticatorType.HardwareAuthenticatorType renaming ANY → authTypeAny
open android_security_authorization.aidl.android.security.authorization.ResponseCode.ResponseCode
  renaming NO_AUTH_TOKEN_FOUND → noAuthTokenFound

/-! `Enforcements::get_auth_tokens` makes at most two searches. The first looks for a token with the
given challenge and a matching `sid`: the call `find_auth_token` with the predicate `byChallenge`
on `(challenge, [sid], ANY)`. The second looks for a token younger than `auth_token_max_age_millis`
that matches `sid`: the predicate `byAge` on `(now, max_age, [sid], ANY)`, where `now` is
`BootTime::now()`. Every statement takes the outcome of each search as a hypothesis: one search is
one read of the per-boot token set (idealisation I3), and no statement relates the two reads. What
an outcome means is stated by `find_auth_token_with`, `find_auth_token_closure_search` and the
predicate statements `get_auth_tokens_by_challenge_predicate` and `get_auth_tokens_by_age_predicate`
(with the contract for `find_auth_token_entry`): `none` when no token of the set matches, `some e`
for the most recently received matching token. A failure of a search (the access to the
thread-local database, a borrowed database cell) is passed on.
When a search finds the entry `e`, the auth token returned is the one in `e`. The timestamp token
comes from the secure clock through `get_timestamp_token`, a keystore2 function that the translation
keeps opaque and that calls a Binder service: the statements that use its outcome are boundaries of
that call. The parameter `self` is not used. -/

/-- boundary(get_timestamp_token): if the search by challenge finds an entry and
`get_timestamp_token` panics because no secure clock service can be obtained (its `expect`,
enforcements.rs:235-238), `get_auth_tokens` panics; no timestamp token and no error is returned.
Hypotheses: the outcomes of the constant `ANY` (it returns `any`), of the search by challenge
(`some e`) and of `get_timestamp_token` (a panic).
Intent: the `expect` message at enforcements.rs:234-240 ("Secure Clock service must be present if
TimeStampTokens are required"): a missing secure clock is a fail-fast invariant of the device. -/
theorem enforcements_get_auth_tokens_by_challenge_clock_panics
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (e : database.AuthTokenEntry)
    (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok (some e))
    (hts : enforcements.get_timestamp_token challenge = fail Error.panic) :
    enforcements.Enforcements.get_auth_tokens self challenge sid max_age = fail Error.panic := by
  dsimp [sidVec] at hfind
  simp [enforcements.Enforcements.get_auth_tokens, hany, lift, hfind,
    database.AuthTokenEntry.take_auth_token, hts]

/-- boundary(get_timestamp_token): if the search by challenge finds nothing, the maximum age is not
0, the search by age finds an entry, and `get_timestamp_token` panics because no secure clock
service can be obtained (enforcements.rs:235-238), `get_auth_tokens` panics. Hypotheses: the
outcomes of the constant `ANY`, of the two searches (`none` by challenge, `some e` by age) and of
the clock read, as in `keystore2.enforcements.Enforcements.get_auth_tokens_spec`, with the outcome
of `get_timestamp_token` being a panic.
Intent: the `expect` message at enforcements.rs:234-240 ("Secure Clock service must be present if
TimeStampTokens are required"): a missing secure clock is a fail-fast invariant of the device. -/
theorem enforcements_get_auth_tokens_by_age_clock_panics
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (now : database.BootTime) (e : database.AuthTokenEntry)
    (hmax : max_age ≠ 0#i64) (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok none)
    (hnow : database.BootTime.now = ok now)
    (hfind1 : enforcements.Enforcements.find_auth_token byAge (now, max_age, sidVec sid, any)
      = ok (some e))
    (hts : enforcements.get_timestamp_token challenge = fail Error.panic) :
    enforcements.Enforcements.get_auth_tokens self challenge sid max_age = fail Error.panic := by
  dsimp [sidVec] at hfind hfind1
  simp [enforcements.Enforcements.get_auth_tokens, hany, lift, hfind, hmax, hnow, hfind1,
    database.AuthTokenEntry.take_auth_token, hts]

/-- conditional: if the search by challenge fails with `er` (a panic when the thread-local
database cannot be accessed, `find_auth_token_tls_panics`, or when its cell is mutably borrowed,
`find_auth_token_closure_borrow_panics`),
`get_auth_tokens` fails with `er`. Hypotheses: the outcomes of the constant `ANY` and of the search
by challenge.
Intent: enforcements.rs:799-801; the failure of the search is passed on. -/
theorem enforcements_get_auth_tokens_search_fails
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType) (er : Error)
    (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = fail er) :
    enforcements.Enforcements.get_auth_tokens self challenge sid max_age = fail er := by
  dsimp [sidVec] at hfind
  simp [enforcements.Enforcements.get_auth_tokens, hany, lift, hfind]

end Keystore2Verify.Enforcements

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Enforcements
open get_auth_tokens
open closure.Insts renaming CoreOpsFunctionFnTupleShared3AuthTokenEntryBool → byChallenge
open closure_1.Insts renaming CoreOpsFunctionFnTupleShared4AuthTokenEntryBool → byAge
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open HardwareAuthenticatorType.HardwareAuthenticatorType renaming ANY → authTypeAny

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::Enforcements}::get_auth_tokens`**

boundary(get_timestamp_token): when a search finds an entry, the timestamp token comes from the
secure clock through `get_timestamp_token`, and the statement pins its outcome.
conditional: by the outcome `o` of the search by challenge and, when it finds nothing, by the
maximum age and the outcome `o'` of the search by age.
- The search by challenge finds the entry `e`: if the timestamp token for `challenge` is `tst`,
  `get_auth_tokens` returns `Ok (e.auth_token, tst)`; if `get_timestamp_token` returns the error
  `te` (the secure clock answered with an error), it returns an error whose root cause is `te`.
  The maximum age is not used.
- The search by challenge finds nothing and the maximum age is 0: `get_auth_tokens` returns an
  error whose root cause is the `authorization::Error::Rc` of `NO_AUTH_TOKEN_FOUND`. `ErrRoot` has
  no constructor for that type, so the class is `other`; the finer observation `detail` gives
  `authorization::Error::Rc(NO_AUTH_TOKEN_FOUND)`, with `NO_AUTH_TOKEN_FOUND = 1`
  (`NoAuthTokenFoundSpec`), the code that the Binder conversion of `authorization.rs` returns. In
  the Rust source this path returns before the clock is read and before the second search.
- The search by challenge finds nothing, the maximum age is not 0, `BootTime::now()` returns
  `now` and the search by age gives `o'`: if `o'` is `none`, the same `NO_AUTH_TOKEN_FOUND` error
  (the timestamp token is not requested); if it is the entry `e`, the result for `e` as above.
Each search is one read of the per-boot token set (idealisation I3), and no statement relates the
two reads. What an outcome means is stated by `find_auth_token_with`,
`find_auth_token_closure_search` and the predicate statements
`get_auth_tokens_by_challenge_predicate` and `get_auth_tokens_by_age_predicate`: `none` when no
token of the set matches, `some e` for the most recently received matching token. The parameter
`self` is not used.
Hypotheses: the outcomes of the constant `HardwareAuthenticatorType::ANY` (it returns `any`) and
of the search by challenge (`o`); the shared assumptions about `from_str_nonconst` and `format`;
only when a search finds an entry: the `context` assumption at the call that adds the timestamp
message to a keystore2 error, and that `get_timestamp_token challenge` returns; only when no token
is found (`NO_AUTH_TOKEN_FOUND`): the `context` assumption at the call that adds the message to an
authorization error, the same call seen through `detail` (`AuthzDetailCtxAssumption`) and the
constant `NO_AUTH_TOKEN_FOUND`; only when the search by challenge finds nothing and the maximum
age is not 0: that `BootTime::now()` returns `now` and that the search by age returns. The
failures of a search and of `get_timestamp_token` are the equations
`enforcements_get_auth_tokens_search_fails`,
`enforcements_get_auth_tokens_by_challenge_clock_panics` and
`enforcements_get_auth_tokens_by_age_clock_panics`.
Intent: the doc comment enforcements.rs:780-788 (the most recent matching token with the
challenge; otherwise the most recent matching token younger than `auth_token_max_age_millis`);
the context message at enforcements.rs:835 ("Error in getting timestamp token");
IKeystoreAuthorization.aidl:169-180 (`getAuthTokensForCredStore` returns
`ResponseCode::NO_AUTH_TOKEN_FOUND` when no matching token is found) and the conversion at
authorization.rs:87-96. -/
@[step]
theorem get_auth_tokens_spec (root : anyhow.Error → ErrRoot)
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (self : Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (auth_token_max_age_millis : Std.I64)
    (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (o : Option database.AuthTokenEntry)
    (hany : authTypeAny = ok any)
    (hfind : find_auth_token byChallenge (challenge, sidVec sid, any) = ok o)
    (hfound : ∀ e, o = some e → AuthTokenTimestampContract root challenge)
    (hnone : o = none →
      (auth_token_max_age_millis = 0#i64 → NoAuthTokenErrorContract root detail) ∧
      (auth_token_max_age_millis ≠ 0#i64 →
        ∃ now o', database.BootTime.now = ok now ∧
          find_auth_token byAge (now, auth_token_max_age_millis, sidVec sid, any) = ok o' ∧
          (o' = none → NoAuthTokenErrorContract root detail) ∧
          (∀ e, o' = some e → AuthTokenTimestampContract root challenge))) :
    get_auth_tokens self challenge sid auth_token_max_age_millis
      ⦃ (result : core.result.Result (AuthToken × TimeStamp) anyhow.Error) =>
      (∀ e, o = some e → AuthTokenWithTimestamp root challenge e result) ∧
      (o = none → auth_token_max_age_millis = 0#i64 → NoMatchingAuthToken root detail result) ∧
      (∀ now o', o = none → auth_token_max_age_millis ≠ 0#i64 →
        database.BootTime.now = ok now →
        find_auth_token byAge (now, auth_token_max_age_millis, sidVec sid, any) = ok o' →
        (o' = none → NoMatchingAuthToken root detail result) ∧
        (∀ e, o' = some e → AuthTokenWithTimestamp root challenge e result)) ⦄ := by
  dsimp only [sidVec] at hfind
  unfold get_auth_tokens
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hany as ⟨any', hany'⟩
  subst hany'
  step*
  subst y_post
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hfind as ⟨o', ho'⟩
  subst ho'
  cases o' with
  | some e =>
    obtain ⟨hks, r, hr⟩ := hfound e rfl
    step*
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hr as ⟨r', hr'⟩
    subst hr'
    step*
    subst s1_post
    cases r' with
    | Ok tst =>
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hks.1 tst s1) as ⟨res, hres⟩
      subst hres
      step as ⟨cf, hcf⟩
      subst hcf
      step*
      refine ⟨fun e0 h => ?_, fun h => (by cases h), fun _ _ h => (by cases h)⟩
      cases h
      refine ⟨fun tst' h => ?_, fun _ h => ?_⟩
      · rw [hr] at h; cases Result.ok_injective h; rw [auth_token_post]
      · rw [hr] at h; cases Result.ok_injective h
    | Err te =>
      obtain ⟨e', hctx, hroot⟩ := hks.2 te s1
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hctx as ⟨res, hres⟩
      subst hres
      step as ⟨cf, hcf⟩
      subst hcf
      step*
      · exact e'
      · rfl
      · refine ⟨fun e0 h => ?_, fun h => (by cases h), fun _ _ h => (by cases h)⟩
        cases h
        refine ⟨fun _ h => ?_, fun te' h => ?_⟩
        · rw [hr] at h; cases Result.ok_injective h
        · rw [hr] at h; cases Result.ok_injective h
          exact ⟨e', result_post, hroot⟩
  | none =>
    obtain ⟨hzero, hnonzero⟩ := hnone rfl
    by_cases hmax : auth_token_max_age_millis = 0#i64
    · obtain ⟨hauthz, hdet, hrc⟩ := hzero hmax
      dsimp only [NoAuthTokenFoundSpec, ExternalsMore.AidlConstAssumption] at hrc
      simp only [hmax, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hrc as ⟨rc', hrc'⟩
      subst hrc'
      step*
      subst s1_post
      obtain ⟨e', hctx, hroot⟩ := hauthz.2 (authorization.Error.Rc 1#i32) s1
      obtain ⟨e'', hctx2, hdet_e⟩ := hdet.2 (authorization.Error.Rc 1#i32) s1
      have heq : core.result.Result.Err e' = core.result.Result.Err e'' :=
        Result.ok_injective (hctx.symm.trans hctx2)
      injection heq with heq
      subst heq
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hctx
      exact ⟨fun _ h => (by cases h), ⟨e', result_post, hroot, hdet_e⟩,
        fun _ _ h => (h rfl).elim⟩
    · obtain ⟨now, o', hnow, hfind1, ho'none, ho'some⟩ := hnonzero hmax
      dsimp only [sidVec] at hfind1
      have hne : (auth_token_max_age_millis != 0#i64) = true := bne_iff_ne.mpr hmax
      simp only [hne, ↓reduceIte]
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hnow as ⟨now', hnow'⟩
      subst hnow'
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hfind1 as ⟨o'', ho''⟩
      subst ho''
      cases o'' with
      | none =>
        obtain ⟨hauthz, hdet, hrc⟩ := ho'none rfl
        dsimp only [NoAuthTokenFoundSpec, ExternalsMore.AidlConstAssumption] at hrc
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hrc as ⟨rc', hrc'⟩
        subst hrc'
        step*
        subst s1_post
        obtain ⟨e', hctx, hroot⟩ := hauthz.2 (authorization.Error.Rc 1#i32) s1
        obtain ⟨e'', hctx2, hdet_e⟩ := hdet.2 (authorization.Error.Rc 1#i32) s1
        have heq : core.result.Result.Err e' = core.result.Result.Err e'' :=
          Result.ok_injective (hctx.symm.trans hctx2)
        injection heq with heq
        subst heq
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hctx
        refine ⟨fun _ h => (by cases h), fun h => (hmax h).elim, ?_⟩
        intro now' o'' _ hnow' hfind1'
        rw [hnow] at hnow'
        obtain rfl := Result.ok_injective hnow'
        dsimp only [sidVec] at hfind1'
        have ho'' := Result.ok_injective (hfind1.symm.trans hfind1')
        subst ho''
        exact ⟨fun _ => ⟨e', result_post, hroot, hdet_e⟩, fun _ h => (by cases h)⟩
      | some e =>
        obtain ⟨hks, r, hr⟩ := ho'some e rfl
        step*
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hr as ⟨r', hr'⟩
        subst hr'
        step*
        subst s1_post
        cases r' with
        | Ok tst =>
          step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hks.1 tst s1) as ⟨res, hres⟩
          subst hres
          step as ⟨cf, hcf⟩
          subst hcf
          step*
          refine ⟨fun _ h => (by cases h), fun h => (hmax h).elim, ?_⟩
          intro now' o'' _ hnow' hfind1'
          rw [hnow] at hnow'
          obtain rfl := Result.ok_injective hnow'
          dsimp only [sidVec] at hfind1'
          have ho'' := Result.ok_injective (hfind1.symm.trans hfind1')
          subst ho''
          refine ⟨fun h => (by cases h), fun e0 h => ?_⟩
          cases h
          refine ⟨fun tst' h => ?_, fun _ h => ?_⟩
          · rw [hr] at h; cases Result.ok_injective h; rw [auth_token_post]
          · rw [hr] at h; cases Result.ok_injective h
        | Err te =>
          obtain ⟨e', hctx, hroot⟩ := hks.2 te s1
          step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hctx as ⟨res, hres⟩
          subst hres
          step as ⟨cf, hcf⟩
          subst hcf
          step*
          · exact e'
          · rfl
          · refine ⟨fun _ h => (by cases h), fun h => (hmax h).elim, ?_⟩
            intro now' o'' _ hnow' hfind1'
            rw [hnow] at hnow'
            obtain rfl := Result.ok_injective hnow'
            dsimp only [sidVec] at hfind1'
            have ho'' := Result.ok_injective (hfind1.symm.trans hfind1')
            subst ho''
            refine ⟨fun h => (by cases h), fun e0 h => ?_⟩
            cases h
            refine ⟨fun _ h => ?_, fun te' h => ?_⟩
            · rw [hr] at h; cases Result.ok_injective h
            · rw [hr] at h; cases Result.ok_injective h
              exact ⟨e', result_post, hroot⟩

end keystore2.enforcements.Enforcements
