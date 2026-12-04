import Keystore2Verify.Specs.Defs.Enforcements

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open enforcements.Enforcements.get_last_auth_time.closure.Insts renaming
  CoreOpsFunctionFnTupleShared2AuthTokenEntryBool → lastAuthPredicate

/-- conditional: if the search for a token that satisfies `(sid, auth_type)` finds nothing,
`get_last_auth_time` returns `None`. What the outcome `none` means (no token of the per-boot set
satisfies the predicate) is `find_auth_token_closure_search` with
`get_last_auth_time_predicate`. Hypothesis: the outcome of `find_auth_token` with the predicate for
`sid` and `auth_type` is `none`.
Intent: the doc comment of `get_last_auth_time`, enforcements.rs:839. -/
theorem get_last_auth_time_none (self : enforcements.Enforcements) (sid : utils.SecureUserId)
    (auth_type : AuthType)
    (hfind : enforcements.Enforcements.find_auth_token lastAuthPredicate (sid, auth_type)
      = ok none) :
    enforcements.Enforcements.get_last_auth_time self sid auth_type = ok none := by
  sorry

/-- conditional: if the search for a token that satisfies `(sid, auth_type)` finds the entry `e`
(the most recently received matching token, `find_auth_token_closure_search`),
`get_last_auth_time` returns `Some` of the time at which `e` was received. Hypothesis: the outcome
of `find_auth_token` with the predicate for `sid` and `auth_type` is `some e`.
Intent: the doc comment of `get_last_auth_time`, enforcements.rs:839. -/
theorem get_last_auth_time_some (self : enforcements.Enforcements) (sid : utils.SecureUserId)
    (auth_type : AuthType)
    (e : database.AuthTokenEntry)
    (hfind : enforcements.Enforcements.find_auth_token lastAuthPredicate (sid, auth_type)
      = ok (some e)) :
    enforcements.Enforcements.get_last_auth_time self sid auth_type
      = ok (some e.time_received) := by
  sorry

/-- conditional: if the search for a token that satisfies `(sid, auth_type)` fails with `er` (a
panic when the thread-local database cannot be accessed, when its cell is mutably borrowed, or when
the lock of the token set is poisoned), `get_last_auth_time` fails with `er`. Hypothesis: the
outcome of `find_auth_token` with the predicate for `sid` and `auth_type`.
Intent: enforcements.rs:846; the failure of the search is passed on. -/
theorem get_last_auth_time_search_fails (self : enforcements.Enforcements)
    (sid : utils.SecureUserId) (auth_type : AuthType) (er : Error)
    (hfind : enforcements.Enforcements.find_auth_token lastAuthPredicate (sid, auth_type)
      = fail er) :
    enforcements.Enforcements.get_last_auth_time self sid auth_type = fail er := by
  sorry
