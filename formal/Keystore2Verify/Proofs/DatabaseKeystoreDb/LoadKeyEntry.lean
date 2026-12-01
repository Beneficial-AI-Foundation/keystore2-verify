import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open core.ops.function renaming Fn → FnTrait
open std.thread.functions renaming sleep → threadSleep
open Keystore2Verify.Permission (KeyDesc)

/-! `load_key_entry` calls `load_key_entry_internal` in a loop (`load_key_entry_loop`). In the Rust
source the permission callback `check_permission` is not called in this function: it is passed on
to `load_key_entry_internal`. Each theorem says what one pass of the loop does, with the outcome of
`load_key_entry_internal` as a hypothesis (one read of the database). The contract for
`load_key_entry_internal` (for the permission callbacks that keystore2 passes, `PermCheckCallback`)
ties a returned key to the permission check and to `load_key_components`, and an error to the step
it comes from; the contract for `is_locked_error` says which errors are retried. The key id lock
that `load_key_entry_internal` takes is not represented (idealisations I1, I2): no statement says
that the returned guard holds it, or that a failing call releases it. The loop has no bound on the
number of retries, so no theorem says that it ends; the step theorems about `load_key_entry_loop`
compose for any finite number of busy or locked attempts. -/

/-- boundary(KeystoreDB::load_key_entry_internal): the statement pins the outcome of the call; the
contract for it says where the guard and the entry come from. Left open: the key id lock that the
returned guard holds (released when it drops), and the SQLite rows that the loads read.
conditional: if `load_key_entry_internal` returns `Ok x` and the database `self1`, the result is
that same `Ok x` and `self1`, with no context added; and, by the contract for
`load_key_entry_internal` (`LoadedEntryOf`), the access tuple of the descriptor was resolved to
`acc`, the callback returned `Ok` on its descriptor and access vector, the guard and the entry both
have the key id of `acc`, and the entry is what `load_key_components` returned for that key id and
`load_bits` on the transaction where the run read it (on the connection of `self`), whose commit
succeeded (with `load_key_components_ok`, the load bits decide the blobs). In the Rust source this
branch returns without calling `sleep`.
Hypotheses: `watch` returns, and so does the drop of its watch point when the method returns
(`WatchDropReturns drops w`); the callback is one that keystore2 passes (`PermCheckCallback`); the
contract for `load_key_entry_internal` with the observations `access`, `post` and `commitTx`; the
call returns `(Ok x, self1)`.
Intent: doc comment database.rs:2339-2343 (the callback verifies the access tuple read by
`load_access_tuple`; the load bits select the blobs), the test
`test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508-528) and the test
`test_insert_and_load_full_keyentry_domain_app_concurrently` (database/tests.rs:1237), where the
guard protects the loaded key; the struct database.rs:823-827 (no method assigns `gc` or `perboot`).
-/
theorem load_key_entry_success (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : database.KeystoreDB → KeyDesc → database.KeyType → utils.AppUid →
      core.result.Result database.KeyAccessInfo anyhow.Error)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (w : Option watchdog_rs.WatchPoint)
    (x : database.KeyIdGuard × database.KeyEntry)
    (post : LoadEntryPost) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_entry") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Ok x, self1)) :
    database.KeystoreDB.load_key_entry inst self key key_type load_bits caller_uid
      check_permission = ok (.Ok x, self1) ∧
    LoadedEntryOf inst access post commitTx self key key_type load_bits caller_uid check_permission
      x ∧ DbFrame self self1 := by
  sorry

/-- boundary(KeystoreDB::load_key_entry_internal): the statement pins that the call returns; the
contract for it gives its result from the observed steps.
conditional: if the access tuple of the descriptor resolves to `acc`, the permission callback
returns `Ok` on its descriptor and access vector, the run reads the key components on the
transaction `tx` (`LoadEntryReadTx`: the first transaction, or the new one in which the key was
resolved again by its id), `load_key_components` returns `Ok ent` there and the commit of `tx`
succeeds (`commitTx`), then `load_key_entry` returns the guard of the key id of `acc` and the entry
`ent`, with the database `self1` that the call returned, which keeps the `gc` and `perboot` of
`self` (`DbFrame`). Hypotheses: `watch` returns, and so does the drop of its watch point when the
method returns (`WatchDropReturns drops w`); the callback is one that keystore2 passes
(`PermCheckCallback`); the contract for `load_key_entry_internal` with the observations `access`,
`post` and `commitTx`; the outcomes of those steps; the call of `load_key_entry_internal` returns
`(r, self1)` (the contract states only runs that return).
Intent: the code database.rs:2447-2452 (the entry is returned once `load_key_components` and the
commit succeed), the doc comment database.rs:2339-2343 and the test
`test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508-528), which loads a stored
key. -/
theorem load_key_entry_completed (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : database.KeystoreDB → KeyDesc → database.KeyType → utils.AppUid →
      core.result.Result database.KeyAccessInfo anyhow.Error)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (w : Option watchdog_rs.WatchPoint) (acc : database.KeyAccessInfo)
    (tx : rusqlite.transaction.Transaction) (ent : database.KeyEntry)
    (r : core.result.Result (database.KeyIdGuard × database.KeyEntry) anyhow.Error)
    (post : LoadEntryPost) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_entry") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hacc : access self key key_type caller_uid = .Ok acc)
    (hperm : inst.call check_permission (acc.descriptor, acc.vector) = ok (.Ok ()))
    (hread : LoadEntryReadTx post self key key_type caller_uid acc tx)
    (hcomp : database.KeystoreDB.load_key_components tx load_bits acc.key_id = ok (.Ok ent))
    (hcommit : commitTx tx = .Ok ())
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (r, self1)) :
    database.KeystoreDB.load_key_entry inst self key key_type load_bits caller_uid
      check_permission = ok (.Ok (acc.key_id, ent), self1) ∧ DbFrame self self1 := by
  sorry

/-- boundary(KeystoreDB::load_key_entry_internal): the statement pins the outcome of the call; the
contract for it says which step the error comes from. Left open: the SQLite rows that the steps
read.
dropped effect: a key id lock that the failing call took (for a `KEY_ID` descriptor, or after the
permission check) is released when its guard drops (database.rs:629-636); the model has no lock set
(idealisations I1, I2).
conditional: if `load_key_entry_internal` returns an error `e` whose root cause is not an SQLite
busy or locked error, the result is an `Err e'` with the same root cause as `e`, and the database
`self1` that the failing call returned; by the contract for `load_key_entry_internal`
(`LoadEntryErrorFrom`), the root cause of `e` is that of one observed failure: resolving the access
tuple, the permission callback, rolling back the first transaction or starting a new one (`post`),
resolving the key again by its id, `load_key_components`, or the commit of the transaction where the
run read the key (`commitTx`). In the Rust source this path returns at once, without waiting or
retrying. The database `self1` keeps the `gc` and `perboot` of `self` (`DbFrame`, by the contract).
Hypotheses: `watch` returns, and so does the drop of its watch point when the method returns
(`WatchDropReturns drops w`); the callback is one that keystore2 passes (`PermCheckCallback`); the
contract for `load_key_entry_internal` with the observations `access`, `post` and `commitTx`; the
call returns `(Err e, self1)`; the contract for `is_locked_error`, and `e` is a final error for it
(`FinalError`); `format` and `from_str_nonconst` do not panic; the `context` assumption for
`anyhow::Error`.
message text not specified (idealisation I6)
Intent: the code database.rs:2363-2369 (`return Err(e).context(ks_err!())`), the doc comment
database.rs:1576-1578 (only busy and locked errors are retried), and the test
`test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:531-534: loading an unbound key
gives `KEY_NOT_FOUND`, an error of `load_access_tuple`); the struct database.rs:823-827 (no method
assigns `gc` or `perboot`). -/
theorem load_key_entry_other_error (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : database.KeystoreDB → KeyDesc → database.KeyType → utils.AppUid →
      core.result.Result database.KeyAccessInfo anyhow.Error)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (w : Option watchdog_rs.WatchPoint) (e : anyhow.Error)
    (post : LoadEntryPost) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_entry") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Err e, self1))
    (hlk : IsLockedErrorContract walks code) (hfinal : FinalError walks code e)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : AnyCtxLaw root (database.KeyIdGuard × database.KeyEntry)) :
    (∃ e', database.KeystoreDB.load_key_entry inst self key key_type load_bits caller_uid
        check_permission = ok (.Err e', self1) ∧ root e' = root e) ∧
    LoadEntryErrorFrom inst access post commitTx root self key key_type load_bits caller_uid
      check_permission e ∧ DbFrame self self1 := by
  sorry

/-- boundary(KeystoreDB::load_key_entry_internal): the statement pins the outcome of the call; the
contract for it says which step an error comes from.
dropped effect: a key id lock that the failing call took is released when its guard drops
(database.rs:629-636); the model has no lock set (idealisations I1, I2).
conditional: if `load_key_entry_internal` returns an SQLite busy or locked error, the function
waits for the retry interval and goes on from the database `self1` that the failing call returned
(not from `self`): its result is the result of the loop continued from `self1`. In the Rust source
the watchdog is created once, before the loop, so the loop is continued and the public method is not
started again. The database `self1` keeps the `gc` and `perboot` of `self` (`DbFrame`, by the
contract). Hypotheses: `watch` returns, and so does the drop of its watch point when the method
returns (`WatchDropReturns drops w`); the callback is one that keystore2 passes
(`PermCheckCallback`); the contract for `load_key_entry_internal` with the observations `access`,
`post` and `commitTx`, as in the other statements of this method; the call returns `(Err e, self1)`;
the contract for `is_locked_error`, the cause chain of `e` can be walked and its root cause is a
busy or locked error; the retry interval `DB_BUSY_RETRY_INTERVAL` evaluates to `d`; `sleep d`
returns.
Intent: the code database.rs:2363-2366 (`sleep(DB_BUSY_RETRY_INTERVAL)`, then `continue`) and the
doc comment database.rs:1576-1578; the struct database.rs:823-827 (no method assigns `gc` or
`perboot`). -/
theorem load_key_entry_locked_retry (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : database.KeystoreDB → KeyDesc → database.KeyType → utils.AppUid →
      core.result.Result database.KeyAccessInfo anyhow.Error)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (w : Option watchdog_rs.WatchPoint) (e : anyhow.Error)
    (d : core.time.Duration)
    (post : LoadEntryPost) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_entry") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Err e, self1))
    (hlk : IsLockedErrorContract walks code) (hw : walks e)
    (hbl : (code e).isBusyOrLocked = true)
    (hd : database.DB_BUSY_RETRY_INTERVAL = ok d)
    (hsleep : threadSleep d = ok ()) :
    database.KeystoreDB.load_key_entry inst self key key_type load_bits caller_uid
      check_permission =
    database.KeystoreDB.load_key_entry_loop inst check_permission self1 key key_type load_bits
      caller_uid ∧ DbFrame self self1 := by
  sorry

/-- boundary(KeystoreDB::load_key_entry_internal): the statement pins the outcome of the call; the
contract for it gives the root cause of its error.
dropped effect: for a `KEY_ID` descriptor, the key id lock that the call took first is released when
its guard drops (database.rs:629-636); the model has no lock set (idealisations I1, I2).
conditional: if the access tuple of the descriptor resolves to `acc` and the permission callback
returns an error `e` on its descriptor and access vector, `load_key_entry` returns an error with the
root cause of `e`: no key is returned. The database `self1` keeps the `gc` and `perboot` of `self`
(`DbFrame`, by the contract). Hypotheses: `watch` returns, and so does the drop of its watch point
when the method returns (`WatchDropReturns drops w`); the callback is one that keystore2 passes
(`PermCheckCallback`); the contract for `load_key_entry_internal` with the observations `access`,
`post` and `commitTx`; `load_key_entry_internal` returns an error `e'` (the contract gives its root
cause) whose root cause is not an SQLite busy or locked error (`FinalError`, with the contract for
`is_locked_error`); the outcomes of the resolution and of the callback; `format` and
`from_str_nonconst` do not panic; the `context` assumption for `anyhow::Error`.
message text not specified (idealisation I6)
Intent: the comment database.rs:2399-2400 ("It is vital that we return here if the permission is
denied") and the integration test keystore2/tests/grant_key.rs:135-147 (a denied load returns
`PERMISSION_DENIED`); the struct database.rs:823-827 (no method assigns `gc` or `perboot`). -/
theorem load_key_entry_permission_denied (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : database.KeystoreDB → KeyDesc → database.KeyType → utils.AppUid →
      core.result.Result database.KeyAccessInfo anyhow.Error)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (w : Option watchdog_rs.WatchPoint) (acc : database.KeyAccessInfo) (e e' : anyhow.Error)
    (post : LoadEntryPost) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_entry") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Err e', self1))
    (hlk : IsLockedErrorContract walks code) (hfinal : FinalError walks code e')
    (hacc : access self key key_type caller_uid = .Ok acc)
    (hperm : inst.call check_permission (acc.descriptor, acc.vector) = ok (.Err e))
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : AnyCtxLaw root (database.KeyIdGuard × database.KeyEntry)) :
    ∃ e'', database.KeystoreDB.load_key_entry inst self key key_type load_bits caller_uid
        check_permission = ok (.Err e'', self1) ∧ root e'' = root e ∧ DbFrame self self1 := by
  sorry

/-- boundary(KeystoreDB::load_key_entry_internal): the statement pins the failure of the call.
dropped effect: the watch point is disarmed when it drops while the panic unwinds, and a key id
lock that the failing call took is released when its guard drops (database.rs:629-636); the model
represents neither (idealisations I1, I2).
conditional: if `load_key_entry_internal` fails with `err` (a panic: for example on a poisoned
mutex of the key id lock set, database.rs:599, 613, 631), `load_key_entry` fails with `err`: the
panic is passed on, without a wait or a retry. Hypotheses: the callback is one that keystore2
passes (`PermCheckCallback`: a closure that captures nothing, so dropping it while the panic unwinds
runs no code); `watch` returns `w`, and the drop of its watch point returns
(`WatchDropReturns drops w`: a drop that panics while the panic unwinds aborts the process); the
call fails with `err`.
Intent: the code database.rs:2355-2357 (`load_key_entry` does not catch a panic of
`load_key_entry_internal`); the caller `lookup_from_desc` (raw_device.rs:156-157) passes such a
panic on. -/
theorem load_key_entry_internal_fails {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (w : Option watchdog_rs.WatchPoint) (err : Error) (hcb : PermCheckCallback inst)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_entry") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = fail err) :
    database.KeystoreDB.load_key_entry inst self key key_type load_bits caller_uid
      check_permission = fail err := by
  sorry

/-! ### One pass of the retry loop

These three theorems state one step of `load_key_entry_loop` from any database `self`. Chained, they
give the result after a finite number of busy or locked attempts followed by a final one. -/

/-- boundary(KeystoreDB::load_key_entry_internal): the statement pins the outcome of the call; the
contract for it says where the guard and the entry come from. Left open: the key id lock that the
returned guard holds, and the SQLite rows that the loads read.
conditional: one pass of the loop: if `load_key_entry_internal` from `self` returns `Ok x` and
the database `self1`, the loop returns `(Ok x, self1)`, and `x` is what `LoadedEntryOf` says: the
callback accepted the resolved access tuple, and the guard and the entry are those of its key id,
the entry loaded by `load_key_components` with `load_bits`. The database `self1` keeps the `gc` and
`perboot` of `self` (`DbFrame`, by the contract). Hypotheses: the callback is one that keystore2
passes (`PermCheckCallback`); the contract for `load_key_entry_internal` with the observations
`access`, `post` and `commitTx`; the call returns `(Ok x, self1)`.
Intent: the code database.rs:2354-2362 (`Ok(result) => break Ok(result)`) and the doc comment
database.rs:2339-2343; the struct database.rs:823-827 (no method assigns `gc` or `perboot`). -/
theorem load_key_entry_loop_success (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : database.KeystoreDB → KeyDesc → database.KeyType → utils.AppUid →
      core.result.Result database.KeyAccessInfo anyhow.Error)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (x : database.KeyIdGuard × database.KeyEntry)
    (post : LoadEntryPost) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Ok x, self1)) :
    database.KeystoreDB.load_key_entry_loop inst check_permission self key key_type load_bits
      caller_uid = ok (.Ok x, self1) ∧
    LoadedEntryOf inst access post commitTx self key key_type load_bits caller_uid check_permission
      x ∧ DbFrame self self1 := by
  sorry

/-- boundary(KeystoreDB::load_key_entry_internal): the statement pins the outcome of the call; the
contract for it says which step the error comes from. Left open: the SQLite rows that the steps
read.
dropped effect: a key id lock that the failing call took is released when its guard drops
(database.rs:629-636); the model has no lock set (idealisations I1, I2).
conditional: one pass of the loop: if `load_key_entry_internal` from `self` returns an error `e`
whose root cause is not an SQLite busy or locked error, the loop returns an `Err e'` with the same
root cause as `e`, and the database `self1`; and `e` comes from one of the steps of
`load_key_entry_internal` (`LoadEntryErrorFrom`). The database `self1` keeps the `gc` and `perboot`
of `self` (`DbFrame`, by the contract). Hypotheses: the callback is one that keystore2 passes
(`PermCheckCallback`); the contract for `load_key_entry_internal` with the observations `access`,
`post` and `commitTx`; the call returns `(Err e, self1)`; the contract for `is_locked_error`, and
`e` is final (`FinalError`); `format` and `from_str_nonconst` do not panic; the `context` assumption
for `anyhow::Error`.
message text not specified (idealisation I6)
Intent: the code database.rs:2363-2369, the doc comment database.rs:1576-1578, and the test
`test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:531-534); the struct
database.rs:823-827 (no method assigns `gc` or `perboot`). -/
theorem load_key_entry_loop_other_error (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : database.KeystoreDB → KeyDesc → database.KeyType → utils.AppUid →
      core.result.Result database.KeyAccessInfo anyhow.Error)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0) (e : anyhow.Error)
    (post : LoadEntryPost) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Err e, self1))
    (hlk : IsLockedErrorContract walks code) (hfinal : FinalError walks code e)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : AnyCtxLaw root (database.KeyIdGuard × database.KeyEntry)) :
    (∃ e', database.KeystoreDB.load_key_entry_loop inst check_permission self key key_type
        load_bits caller_uid = ok (.Err e', self1) ∧ root e' = root e) ∧
    LoadEntryErrorFrom inst access post commitTx root self key key_type load_bits caller_uid
      check_permission e ∧ DbFrame self self1 := by
  sorry

/-- boundary(KeystoreDB::load_key_entry_internal): the statement pins the outcome of the call; the
contract for it says which step an error comes from.
dropped effect: a key id lock that the failing call took is released when its guard drops
(database.rs:629-636); the model has no lock set (idealisations I1, I2).
conditional: one pass of the loop: if `load_key_entry_internal` from `self` returns an SQLite busy
or locked error, the loop waits for the retry interval and continues from the database `self1` that
the failing call returned. The database `self1` keeps the `gc` and `perboot` of `self` (`DbFrame`,
by the contract). Hypotheses: the callback is one that keystore2 passes (`PermCheckCallback`); the
contract for `load_key_entry_internal` with the observations `access`, `post` and `commitTx`, as in
the other statements of this loop; the call returns `(Err e, self1)`; the contract for
`is_locked_error`, the cause chain of `e` can be walked and its root cause is a busy or locked
error; the retry interval evaluates to `d`; `sleep d` returns.
Intent: the code database.rs:2363-2366 and the doc comment database.rs:1576-1578; the struct
database.rs:823-827 (no method assigns `gc` or `perboot`). -/
theorem load_key_entry_loop_locked_step (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : database.KeystoreDB → KeyDesc → database.KeyType → utils.AppUid →
      core.result.Result database.KeyAccessInfo anyhow.Error)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0) (e : anyhow.Error)
    (d : core.time.Duration)
    (post : LoadEntryPost) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Err e, self1))
    (hlk : IsLockedErrorContract walks code) (hw : walks e)
    (hbl : (code e).isBusyOrLocked = true)
    (hd : database.DB_BUSY_RETRY_INTERVAL = ok d)
    (hsleep : threadSleep d = ok ()) :
    database.KeystoreDB.load_key_entry_loop inst check_permission self key key_type load_bits
      caller_uid =
    database.KeystoreDB.load_key_entry_loop inst check_permission self1 key key_type load_bits
      caller_uid ∧ DbFrame self self1 := by
  sorry

/-- boundary(KeystoreDB::load_key_entry_internal): the statement pins the failure of the call.
dropped effect: a key id lock that the failing call took is released when its guard drops
(database.rs:629-636); the model has no lock set (idealisations I1, I2).
conditional: one pass of the loop: if `load_key_entry_internal` from `self` fails with `err` (a
panic), the loop fails with `err`. Hypotheses: the callback is one that keystore2 passes
(`PermCheckCallback`: a closure that captures nothing, so dropping it while the panic unwinds runs
no code); the call fails with `err`.
Intent: the code database.rs:2355-2357 (the loop does not catch a panic of
`load_key_entry_internal`). -/
theorem load_key_entry_loop_internal_fails {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0) (err : Error)
    (hcb : PermCheckCallback inst)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = fail err) :
    database.KeystoreDB.load_key_entry_loop inst check_permission self key key_type load_bits
      caller_uid = fail err := by
  sorry
