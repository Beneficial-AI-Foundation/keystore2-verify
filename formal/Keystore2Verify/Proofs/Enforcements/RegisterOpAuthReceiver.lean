import Keystore2Verify.Specs.Defs.Enforcements

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open std.sync.poison
open std.sync.poison.mutex

/-- boundary(add_receiver): if the lock of the map of `self.op_auth_map` is taken and its cleanup
counter is not zero, `register_op_auth_receiver` returns `()` and transitions the mutex-protected
map state according to `AddReceiverTransition`: inserting or replacing `challenge ↦ recv`,
decrementing the cleanup counter, and when the counter reaches zero (`counter = 1`) removing
obsolete entries, retaining every live entry (including `recv` when live), and resetting the
counter to `26`.
Hypotheses: the contract for `TokenReceiverMap::add_receiver` (`AddReceiverContract obs`); the
outcome of the lock (a guard `g`); the counter is not zero (in keystore2 it never is, see
`AddReceiverAssumption`); `RequestCountsBounded` for the stored receivers and `recv`; and
`obs.dropsReq` (the drops of any requests released by cleanup return).
Intent: the doc comment of `register_op_auth_receiver`, enforcements.rs:735-738; the doc comment
of the map, enforcements.rs:151-157, 189-200. -/
theorem register_op_auth_receiver_ok (obs : AddReceiverObs)
    (hadd : AddReceiverContract obs)
    (self : enforcements.Enforcements) (challenge : utils.Challenge)
    (recv : enforcements.TokenReceiver) (g : MutexGuard (ChallengeMap × Std.U8))
    (hlock : Mutex.lock self.op_auth_map.map_and_cleanup_counter = ok (.Ok g))
    (hcnt : (obs.before self.op_auth_map.map_and_cleanup_counter).counter ≠ 0#u8)
    (hreq : RequestCountsBounded (obs.before self.op_auth_map.map_and_cleanup_counter)
      (obs.strong self.op_auth_map challenge recv) recv)
    (hdrop : obs.dropsReq self.op_auth_map challenge recv) :
    enforcements.Enforcements.register_op_auth_receiver self challenge recv = ok () ∧
      AddReceiverTransition (obs.before self.op_auth_map.map_and_cleanup_counter)
        (obs.after self.op_auth_map challenge recv) challenge recv
        (obs.obsolete self.op_auth_map challenge recv) := by
  sorry

/-- boundary(add_receiver): if the lock of the map of `self.op_auth_map` is poisoned,
`register_op_auth_receiver` panics (`unwrap`, enforcements.rs:190) and no receiver is registered.
Hypotheses: the contract for `TokenReceiverMap::add_receiver` and the outcome of the lock (a poison
error).
Intent: enforcements.rs:190 (`lock().unwrap()`). -/
theorem register_op_auth_receiver_poisoned (obs : AddReceiverObs)
    (hadd : AddReceiverContract obs)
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
theorem register_op_auth_receiver_lock_fails (obs : AddReceiverObs)
    (hadd : AddReceiverContract obs)
    (self : enforcements.Enforcements) (challenge : utils.Challenge)
    (recv : enforcements.TokenReceiver) (er : Error)
    (hlock : Mutex.lock self.op_auth_map.map_and_cleanup_counter = fail er) :
    enforcements.Enforcements.register_op_auth_receiver self challenge recv = fail er := by
  sorry
