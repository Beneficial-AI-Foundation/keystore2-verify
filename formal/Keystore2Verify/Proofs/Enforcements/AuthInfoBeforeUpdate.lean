import Keystore2Verify.Specs.Defs.Enforcements

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open enforcements.DeferredAuthState

/-- exact: `before_update` returns exactly what `AuthInfo::get_auth_tokens` returns for the same
auth info: the result and the new auth info. It adds nothing and fails in no other way. -/
theorem auth_info_before_update (self : enforcements.AuthInfo) :
    enforcements.AuthInfo.before_update self = enforcements.AuthInfo.get_auth_tokens self := by
  sorry

/-- conditional: if the auth info waits on the request `req` and getting the tokens of the request
fails with `er` (a panic on a poisoned lock of the request), `before_update` fails with `er`.
Hypotheses: as `auth_info_get_auth_tokens_waiting_fails`.
Intent: the doc comment enforcements.rs:281-282 (`before_update` gets the auth tokens of the
operation); enforcements.rs:339-343. -/
theorem auth_info_before_update_waiting_fails (self : enforcements.AuthInfo)
    (req : alloc.sync.Arc enforcements.AuthRequest) (ar : enforcements.AuthRequest) (er : Error)
    (h : self.state = Waiting req)
    (hderef : arcDeref alloc.alloc.Global req = ok ar)
    (hget : enforcements.AuthRequest.get_auth_tokens ar = fail er) :
    enforcements.AuthInfo.before_update self = fail er := by
  sorry
