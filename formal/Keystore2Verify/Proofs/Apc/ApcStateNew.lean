import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.Globals

namespace Keystore2Verify.Apc
open Aeneas Aeneas.Std Result keystore2
open keystore2.android_security_apc.aidl.android.security.apc
open keystore2.std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault
  renaming default → hashMapDefault
open keystore2.core.time.Duration
  renaming from_secs → durationFromSecs, checked_sub → durationCheckedSub,
    checked_mul → durationCheckedMul
open keystore2.std.time.Instant renaming elapsed → instantElapsed
open Aeneas.Std.core.option.Option renaming unwrap_or → optionUnwrapOr
open keystore2.std.sync.mpsc (Sender)
open keystore2.std.collections.hash.map (HashMap)
open keystore2.std.hash.random (RandomState)
open keystore2.std.hash.random.RandomState.Insts renaming CoreDefaultDefault → randomStateDefault

/-- conditional: `ApcState::new` returns a state with no session, an empty rate-limiting map, and
the given sender unchanged. `ents` observes the entries of the map. Hypotheses: the assumption
about `HashMap::default`, and that the hasher seed is available.
Intent: the body (apc.rs:166-168) and the rate limiting in `present_prompt` (apc.rs:257), which
finds no rate information for an app that has not been seen: a new state limits no app. -/
theorem apc_state_new_ok
    (sender : Sender (alloc.vec.Vec Std.U8))
    (ents : HashMap utils.AppUid apc.RateInfo RandomState alloc.alloc.Global →
      List (utils.AppUid × apc.RateInfo))
    (hdef : Globals.HashMapDefaultAssumption ents
      (hashMapDefault utils.AppUid apc.RateInfo randomStateDefault))
    (hseed : ExternalsMore.HasherSeeded) :
    ∃ hm, apc.ApcState.new sender =
      ok { session := none, rate_limiting := hm, confirmation_token_sender := sender } ∧
      ents hm = [] := by
  sorry

/-- conditional: if `HashMap::default` fails with `x`, `ApcState::new` fails with `x`. Hypothesis:
the outcome of `HashMap::default`. -/
theorem apc_state_new_fail
    (sender : Sender (alloc.vec.Vec Std.U8)) (x : Error)
    (h : hashMapDefault utils.AppUid apc.RateInfo
      randomStateDefault = fail x) :
    apc.ApcState.new sender = fail x := by
  sorry

end Keystore2Verify.Apc
