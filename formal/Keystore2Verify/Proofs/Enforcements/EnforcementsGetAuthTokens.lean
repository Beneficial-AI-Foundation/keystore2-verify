import Keystore2Verify.Specs.Defs.Enforcements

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
thread-local database, a borrowed database cell, a poisoned lock of the token set) is passed on.
When a search finds the entry `e`, the auth token returned is the one in `e`. The timestamp token
comes from the secure clock through `get_timestamp_token`, a keystore2 function that the translation
keeps opaque and that calls a Binder service: the statements that use its outcome are boundaries of
that call. The parameter `self` is not used. -/

/-- boundary(get_timestamp_token): if the search by challenge finds the entry `e`, and the timestamp
token for `challenge` is `tst`, `get_auth_tokens` returns `Ok (e.auth_token, tst)`. The maximum age
is not used. Hypotheses: the outcomes of the constant `HardwareAuthenticatorType::ANY` (it returns
`any`), of the search by challenge (`some e`) and of `get_timestamp_token` (`Ok tst`); the shared
assumptions about `from_str_nonconst` and `format`; and the `context` assumption at the call that
adds the message, which keeps an `Ok`.
Intent: the doc comment enforcements.rs:780-785. -/
theorem enforcements_get_auth_tokens_by_challenge (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxAssumption root TimeStamp)
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (e : database.AuthTokenEntry) (tst : TimeStamp)
    (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok (some e))
    (hts : enforcements.get_timestamp_token challenge = ok (.Ok tst)) :
    enforcements.Enforcements.get_auth_tokens self challenge sid max_age
      = ok (.Ok (e.auth_token, tst)) := by
  sorry

/-- boundary(get_timestamp_token): if the search by challenge finds an entry, and
`get_timestamp_token` returns the error `te` (the secure clock answered with an error),
`get_auth_tokens` returns an error whose root cause is `te`. Hypotheses: those of
`enforcements_get_auth_tokens_by_challenge`, with the outcome of `get_timestamp_token` being
`Err te`.
Intent: the context message at enforcements.rs:835 ("Error in getting timestamp token"). -/
theorem enforcements_get_auth_tokens_by_challenge_clock_err (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxAssumption root TimeStamp)
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (e : database.AuthTokenEntry) (te : error.Error)
    (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok (some e))
    (hts : enforcements.get_timestamp_token challenge = ok (.Err te)) :
    ∃ e', enforcements.Enforcements.get_auth_tokens self challenge sid max_age = ok (.Err e') ∧
      root e' = ErrRoot.ks te := by
  sorry

/-- conditional: if the search by challenge finds nothing and the maximum age is 0,
`get_auth_tokens` returns an error whose root cause is the `authorization::Error::Rc` of
`NO_AUTH_TOKEN_FOUND`. `ErrRoot` has no constructor for that type, so the class is `other`. In the
Rust source this path returns before the clock is read and before the second search. Hypotheses:
the outcomes of the constant `ANY` (it returns `any`), of the search by challenge (`none`) and of
the constant `NO_AUTH_TOKEN_FOUND`; the shared assumptions about `from_str_nonconst` and `format`;
and the `context` assumption at the call that adds the message to an authorization error.
The root cause is also stated through the finer observation `detail`: it is
`authorization::Error::Rc(NO_AUTH_TOKEN_FOUND)`, with `NO_AUTH_TOKEN_FOUND = 1`
(`NoAuthTokenFoundSpec`), the code that the Binder conversion of `authorization.rs` returns.
Intent: IKeystoreAuthorization.aidl:169-180 (`getAuthTokensForCredStore` returns
`ResponseCode::NO_AUTH_TOKEN_FOUND` when no matching token is found) and the conversion at
authorization.rs:87-96. That the search by challenge gives `none` exactly when no token of the
per-boot set matches is `find_auth_token_closure_search`. -/
theorem enforcements_get_auth_tokens_age_zero (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AuthzStringCtxAssumption root (AuthToken × TimeStamp))
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdet : AuthzDetailCtxAssumption detail (AuthToken × TimeStamp)) (hnat : NoAuthTokenFoundSpec)
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok none) :
    ∃ e, enforcements.Enforcements.get_auth_tokens self challenge sid 0#i64 = ok (.Err e) ∧
      root e = ErrRoot.other ∧
      detail e = .authz (authorization.Error.Rc 1#i32) := by
  sorry

/-- conditional: if the search by challenge finds nothing, the maximum age is not 0, and the search
by age finds nothing, `get_auth_tokens` returns an error whose root cause is the
`authorization::Error::Rc` of `NO_AUTH_TOKEN_FOUND` (class `other`, as in
`enforcements_get_auth_tokens_age_zero`). In the Rust source the timestamp token is not requested.
Hypotheses: those of `enforcements_get_auth_tokens_age_zero` for the first search, `max_age` is not
0, `BootTime::now()` returns `now`, and the search by age is `none`.
The root cause is also stated through the finer observation `detail`: it is
`authorization::Error::Rc(NO_AUTH_TOKEN_FOUND)`, with `NO_AUTH_TOKEN_FOUND = 1`
(`NoAuthTokenFoundSpec`), the code that the Binder conversion of `authorization.rs` returns.
Intent: IKeystoreAuthorization.aidl:169-180 (`getAuthTokensForCredStore` returns
`ResponseCode::NO_AUTH_TOKEN_FOUND` when no matching token is found) and the conversion at
authorization.rs:87-96. Each search is one read of the token set; what its `none` means is
`find_auth_token_closure_search`. -/
theorem enforcements_get_auth_tokens_not_found (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AuthzStringCtxAssumption root (AuthToken × TimeStamp))
    (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (hdet : AuthzDetailCtxAssumption detail (AuthToken × TimeStamp)) (hnat : NoAuthTokenFoundSpec)
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (now : database.BootTime)
    (hmax : max_age ≠ 0#i64) (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok none)
    (hnow : database.BootTime.now = ok now)
    (hfind1 : enforcements.Enforcements.find_auth_token byAge (now, max_age, sidVec sid, any)
      = ok none) :
    ∃ e, enforcements.Enforcements.get_auth_tokens self challenge sid max_age = ok (.Err e) ∧
      root e = ErrRoot.other ∧
      detail e = .authz (authorization.Error.Rc 1#i32) := by
  sorry

/-- boundary(get_timestamp_token): if the search by challenge finds nothing, the maximum age is not
0, and the search by age finds the entry `e`, `get_auth_tokens` returns `Ok (e.auth_token, tst)`,
where `tst` is the timestamp token for `challenge`. Hypotheses: those of
`enforcements_get_auth_tokens_not_found`, without the `NO_AUTH_TOKEN_FOUND` constant outcome, except
that the last search is `some e`; and the outcome of `get_timestamp_token` (`Ok tst`); the `context`
assumption of the timestamp message replaces the one of the authorization error.
Intent: the doc comment enforcements.rs:787-788. -/
theorem enforcements_get_auth_tokens_by_age (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxAssumption root TimeStamp)
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (now : database.BootTime) (e : database.AuthTokenEntry) (tst : TimeStamp)
    (hmax : max_age ≠ 0#i64) (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok none)
    (hnow : database.BootTime.now = ok now)
    (hfind1 : enforcements.Enforcements.find_auth_token byAge (now, max_age, sidVec sid, any)
      = ok (some e))
    (hts : enforcements.get_timestamp_token challenge = ok (.Ok tst)) :
    enforcements.Enforcements.get_auth_tokens self challenge sid max_age
      = ok (.Ok (e.auth_token, tst)) := by
  sorry

/-- boundary(get_timestamp_token): if the search by challenge finds nothing, the maximum age is not
0, the search by age finds an entry, and `get_timestamp_token` returns the error `te`,
`get_auth_tokens` returns an error whose root cause is `te`. Hypotheses: those of
`enforcements_get_auth_tokens_by_age`, with the outcome of `get_timestamp_token` being `Err te`.
Intent: the context message at enforcements.rs:835 ("Error in getting timestamp token"). -/
theorem enforcements_get_auth_tokens_by_age_clock_err (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxAssumption root TimeStamp)
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (now : database.BootTime) (e : database.AuthTokenEntry) (te : error.Error)
    (hmax : max_age ≠ 0#i64) (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok none)
    (hnow : database.BootTime.now = ok now)
    (hfind1 : enforcements.Enforcements.find_auth_token byAge (now, max_age, sidVec sid, any)
      = ok (some e))
    (hts : enforcements.get_timestamp_token challenge = ok (.Err te)) :
    ∃ e', enforcements.Enforcements.get_auth_tokens self challenge sid max_age = ok (.Err e') ∧
      root e' = ErrRoot.ks te := by
  sorry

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
  sorry

/-- boundary(get_timestamp_token): if the search by challenge finds nothing, the maximum age is not
0, the search by age finds an entry, and `get_timestamp_token` panics because no secure clock
service can be obtained (enforcements.rs:235-238), `get_auth_tokens` panics. Hypotheses: those of
`enforcements_get_auth_tokens_by_age` for the two searches and the clock read, with the outcome of
`get_timestamp_token` being a panic.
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
  sorry

/-- conditional: if the search by challenge fails with `er` (a panic when the thread-local
database cannot be accessed, `find_auth_token_tls_panics`, when its cell is mutably borrowed, or
when the lock of the token set is poisoned, `find_auth_token_closure_poisoned`),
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
  sorry

/-- conditional: if the search by challenge finds nothing, the maximum age is not 0, and the
search by age fails with `er` (as in `enforcements_get_auth_tokens_search_fails`),
`get_auth_tokens` fails with `er`. Hypotheses: the outcomes of the constant `ANY`, of the search
by challenge (`none`), of `BootTime::now()` and of the search by age.
Intent: enforcements.rs:809-816; the failure of the search is passed on. -/
theorem enforcements_get_auth_tokens_age_search_fails
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (now : database.BootTime) (er : Error)
    (hmax : max_age ≠ 0#i64) (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok none)
    (hnow : database.BootTime.now = ok now)
    (hfind1 : enforcements.Enforcements.find_auth_token byAge (now, max_age, sidVec sid, any)
      = fail er) :
    enforcements.Enforcements.get_auth_tokens self challenge sid max_age = fail er := by
  sorry

/-- conditional: if the search by challenge finds nothing, the maximum age is not 0, and
`BootTime::now()` fails with `er` (a panic: the read of the boot clock panics on an `i64` overflow
of its arithmetic, `boot_time_now_fails`), `get_auth_tokens` fails with `er`, before the search by
age. Hypotheses: the outcomes of the constant `ANY`, of the search by challenge (`none`) and of
`BootTime::now()`.
Intent: enforcements.rs:807-808; the failure of the clock read is passed on. -/
theorem enforcements_get_auth_tokens_now_fails
    (self : enforcements.Enforcements) (challenge : utils.Challenge) (sid : utils.SecureUserId)
    (max_age : Std.I64) (any : HardwareAuthenticatorType.HardwareAuthenticatorType) (er : Error)
    (hmax : max_age ≠ 0#i64) (hany : authTypeAny = ok any)
    (hfind : enforcements.Enforcements.find_auth_token byChallenge (challenge, sidVec sid, any)
      = ok none)
    (hnow : database.BootTime.now = fail er) :
    enforcements.Enforcements.get_auth_tokens self challenge sid max_age = fail er := by
  sorry
