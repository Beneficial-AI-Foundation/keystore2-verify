import Keystore2Verify.Specs.Defs.Enforcements

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open std.sync.poison
open std.sync.poison.mutex

/-- boundary(add_receiver): if the lock of the map of `self.op_auth_map` is taken and its cleanup
counter is not zero, `register_op_auth_receiver` returns `()`. The receiver inserted at the
challenge, the counter decremented and the cleanup of obsolete receivers are writes through the
mutex guard that the model does not represent (idealisation I2): no statement claims them.
Hypotheses: the contract for `TokenReceiverMap::add_receiver` (`AddReceiverContract`, with the
observation `held` of the map and the counter, the observation `stored` of the receivers in the
map, the observation `strong` of the call, the largest strong count of each request during it, and
the observation `dropsReq` of the call); the outcome of the lock (a guard `g`); the counter is not
zero (in keystore2 it never is, see `AddReceiverAssumption`); the requests of `recv` and of the
receivers in the map have at most `isize::MAX` strong references at every time during the call
(`RequestCountsBounded`): above it,
the upgrade of a weak reference in the cleanup panics, also when another thread clones the `Arc`
while the upgrade runs, a resource limit that is not stated (idealisation I5); and the drops of
the requests whose last strong reference the cleanup releases return (`dropsReq`): such a drop
disconnects the channel of a timestamp request, which can panic (see `AddReceiverAssumption`).
Intent: the doc comment of `register_op_auth_receiver`, enforcements.rs:735-738; the doc comment
of the map, enforcements.rs:151-157. -/
theorem register_op_auth_receiver_ok
    (held : Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (stored : ChallengeMap → enforcements.TokenReceiver → Prop)
    (strong : enforcements.TokenReceiverMap → utils.Challenge → enforcements.TokenReceiver →
      alloc.sync.Weak enforcements.AuthRequest alloc.alloc.Global → Nat)
    (dropsReq : enforcements.TokenReceiverMap → utils.Challenge → enforcements.TokenReceiver →
      Prop)
    (hadd : AddReceiverContract held stored strong dropsReq)
    (self : enforcements.Enforcements) (challenge : utils.Challenge)
    (recv : enforcements.TokenReceiver) (g : MutexGuard (ChallengeMap × Std.U8))
    (hlock : Mutex.lock self.op_auth_map.map_and_cleanup_counter = ok (.Ok g))
    (hcnt : (held self.op_auth_map.map_and_cleanup_counter).2 ≠ 0#u8)
    (hreq : RequestCountsBounded stored (strong self.op_auth_map challenge recv)
      (held self.op_auth_map.map_and_cleanup_counter).1 recv)
    (hdrop : dropsReq self.op_auth_map challenge recv) :
    enforcements.Enforcements.register_op_auth_receiver self challenge recv = ok () := by
  sorry

/-- boundary(add_receiver): if the lock of the map of `self.op_auth_map` is poisoned,
`register_op_auth_receiver` panics (`unwrap`, enforcements.rs:190) and no receiver is registered.
Hypotheses: the contract for `TokenReceiverMap::add_receiver` and the outcome of the lock (a poison
error).
Intent: enforcements.rs:190 (`lock().unwrap()`). -/
theorem register_op_auth_receiver_poisoned
    (held : Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (stored : ChallengeMap → enforcements.TokenReceiver → Prop)
    (strong : enforcements.TokenReceiverMap → utils.Challenge → enforcements.TokenReceiver →
      alloc.sync.Weak enforcements.AuthRequest alloc.alloc.Global → Nat)
    (dropsReq : enforcements.TokenReceiverMap → utils.Challenge → enforcements.TokenReceiver →
      Prop)
    (hadd : AddReceiverContract held stored strong dropsReq)
    (self : enforcements.Enforcements) (challenge : utils.Challenge)
    (recv : enforcements.TokenReceiver) (pe : PoisonError (MutexGuard (ChallengeMap × Std.U8)))
    (hlock : Mutex.lock self.op_auth_map.map_and_cleanup_counter = ok (.Err pe)) :
    enforcements.Enforcements.register_op_auth_receiver self challenge recv = fail Error.panic := by
  sorry

/-- boundary(add_receiver): if locking the map of `self.op_auth_map` fails with `er` (a panic of
`Mutex::lock`), `register_op_auth_receiver` fails with `er` and no receiver is registered.
Hypotheses: the contract for `TokenReceiverMap::add_receiver` and the outcome of the lock.
Intent: enforcements.rs:189-190 (the lock is the first step of `add_receiver`, and neither
`add_receiver` nor `register_op_auth_receiver` catches a panic). -/
theorem register_op_auth_receiver_lock_fails
    (held : Mutex (ChallengeMap × Std.U8) → ChallengeMap × Std.U8)
    (stored : ChallengeMap → enforcements.TokenReceiver → Prop)
    (strong : enforcements.TokenReceiverMap → utils.Challenge → enforcements.TokenReceiver →
      alloc.sync.Weak enforcements.AuthRequest alloc.alloc.Global → Nat)
    (dropsReq : enforcements.TokenReceiverMap → utils.Challenge → enforcements.TokenReceiver →
      Prop)
    (hadd : AddReceiverContract held stored strong dropsReq)
    (self : enforcements.Enforcements) (challenge : utils.Challenge)
    (recv : enforcements.TokenReceiver) (er : Error)
    (hlock : Mutex.lock self.op_auth_map.map_and_cleanup_counter = fail er) :
    enforcements.Enforcements.register_op_auth_receiver self challenge recv = fail er := by
  sorry
