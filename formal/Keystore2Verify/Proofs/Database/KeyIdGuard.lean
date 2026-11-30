import Keystore2Verify.Specs.Defs.Database

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open std.sync.poison
open database.KeyIdGuard renaming id → keyIdGuardId
open database.KeyIdLockDb renaming try_get → keyIdLockDbTryGet

/-- exact: `id` never fails and returns the locked key id. -/
theorem key_id_guard_id (g : database.KeyIdGuard) : keyIdGuardId g = ok g := by
  sorry

/-- dropped write: `try_get` inserts `key_id` into the set of locked ids through the mutex guard;
the translation discards the new set (idealisation I2), so no statement says that the id is now
locked, that a second `try_get` for it returns `None`, or that dropping the guard releases it.
conditional: if locking the mutex gives a guard `g` and `key_id` is not in the set behind `g`,
`try_get` returns `Some(KeyIdGuard(key_id))`. One read of the set (idealisation I3). Hypotheses:
`KeySetDerefMutSpec held` (the guard gives the set `held g`), `KeySetInsertSpec elems`, `lock`
returns `ok (Ok g)`, and the set has fewer than `usize::MAX` ids (a set never holds more; the
insertion assumption is stated below that size).
Intent: doc comment database.rs:608-611 (if the id is not taken, `try_get` returns a guard for
it). -/
theorem key_id_lock_db_try_get_acquired (self : database.KeyIdLockDb) (key_id : Std.I64)
    (held : KeySetGuard → KeySet) (elems : KeySet → List Std.I64)
    (hdm : KeySetDerefMutSpec held) (hins : KeySetInsertSpec elems)
    (g : KeySetGuard) (hlock : keySetLock self.locked_keys = ok (.Ok g))
    (hfree : key_id ∉ elems (held g)) (hsize : (elems (held g)).length < Std.Usize.max) :
    keyIdLockDbTryGet self key_id = ok (some key_id) := by
  sorry

/-- dropped write: see `key_id_lock_db_try_get_acquired`.
conditional: if locking the mutex gives a guard `g` and `key_id` is in the set behind `g`, `try_get`
returns `None`. One read of the set (idealisation I3). Hypotheses: as for
`key_id_lock_db_try_get_acquired`.
Intent: doc comment database.rs:608-609 (if the id is already taken, `try_get` returns `None`
immediately). -/
theorem key_id_lock_db_try_get_taken (self : database.KeyIdLockDb) (key_id : Std.I64)
    (held : KeySetGuard → KeySet) (elems : KeySet → List Std.I64)
    (hdm : KeySetDerefMutSpec held) (hins : KeySetInsertSpec elems)
    (g : KeySetGuard) (hlock : keySetLock self.locked_keys = ok (.Ok g))
    (htaken : key_id ∈ elems (held g)) :
    keyIdLockDbTryGet self key_id = ok none := by
  sorry

/-- dropped write: see `key_id_lock_db_try_get_acquired`; on this path the insert is not reached.
conditional: `try_get` panics when the mutex is poisoned (`lock` returned an error, and
`unwrap` panics on it). Hypothesis: `lock` returned the error `e`. -/
theorem key_id_lock_db_try_get_poisoned (self : database.KeyIdLockDb) (key_id : Std.I64)
    (e : PoisonError KeySetGuard)
    (hlock : keySetLock self.locked_keys = ok (.Err e)) :
    keyIdLockDbTryGet self key_id = fail .panic := by
  sorry
