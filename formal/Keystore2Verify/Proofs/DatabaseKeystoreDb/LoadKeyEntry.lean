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
`load_key_entry_internal` ties a returned key to the permission check, and the contract for
`is_locked_error` says which errors are retried. The loop has no bound on the number of retries, so
no theorem says that it ends; the step theorems about `load_key_entry_loop` compose for any finite
number of busy or locked attempts. -/

/-- conditional: if `load_key_entry_internal` returns `Ok x` and the database `self1`, the result is
that same `Ok x` and `self1`, with no context added; and, by the contract for
`load_key_entry_internal`, the access tuple of the descriptor was resolved to `acc`, the callback
returned `Ok` on its descriptor and access vector, and the guard and the entry both have the key id
of `acc`. In the Rust source this branch returns without calling `sleep`. Hypotheses: `watch`
returns; the contract for `load_key_entry_internal` with the observation `access`; the call returns
`(Ok x, self1)`.
Intent: doc comment database.rs:2339-2343 (the callback verifies the access tuple read by
`load_access_tuple`) and the test `test_insert_and_load_full_keyentry_domain_app_concurrently`
(database/tests.rs:1237), where the guard protects the loaded key. -/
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
    (hint_c : LoadKeyEntryInternalContract access root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_entry") = ok w)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Ok x, self1)) :
    database.KeystoreDB.load_key_entry inst self key key_type load_bits caller_uid
      check_permission = ok (.Ok x, self1) ∧
    ∃ acc, access self key key_type caller_uid = .Ok acc ∧
      inst.call check_permission (acc.descriptor, acc.vector) = ok (.Ok ()) ∧
      x.1 = acc.key_id ∧ x.2.id = acc.key_id := by
  sorry

/-- conditional: if `load_key_entry_internal` returns an error `e` whose root cause is not an SQLite
busy or locked error, the result is an `Err e'` with the same root cause as `e`, and the database
`self1` that the failing call returned. In the Rust source this path returns at once, without
waiting or retrying. Hypotheses: `watch` returns; the call returns `(Err e, self1)`; the contract
for `is_locked_error`, and `e` is a final error for it (`FinalError`); `format` and
`from_str_nonconst` do not panic; the `context` assumption for `anyhow::Error`.
Intent: the code database.rs:2363-2369 (`return Err(e).context(ks_err!())`) and the doc comment
database.rs:1576-1578 (only busy and locked errors are retried). -/
theorem load_key_entry_other_error (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (w : Option watchdog_rs.WatchPoint) (e : anyhow.Error)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_entry") = ok w)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Err e, self1))
    (hlk : IsLockedErrorContract walks code) (hfinal : FinalError walks code e)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : AnyCtxLaw root (database.KeyIdGuard × database.KeyEntry)) :
    ∃ e', database.KeystoreDB.load_key_entry inst self key key_type load_bits caller_uid
        check_permission = ok (.Err e', self1) ∧ root e' = root e := by
  sorry

/-- conditional: if `load_key_entry_internal` returns an SQLite busy or locked error, the function
waits for the retry interval and goes on from the database `self1` that the failing call returned
(not from `self`): its result is the result of the loop continued from `self1`. In the Rust source
the watchdog is created once, before the loop, so the loop is continued and the public method is not
started again. Hypotheses: `watch` returns; the call returns `(Err e, self1)`; the contract for
`is_locked_error`, the cause chain of `e` can be walked and its root cause is a busy or locked
error; the retry interval `DB_BUSY_RETRY_INTERVAL` evaluates to `d`; `sleep d` returns.
Intent: the code database.rs:2363-2366 (`sleep(DB_BUSY_RETRY_INTERVAL)`, then `continue`) and the
doc comment database.rs:1576-1578. -/
theorem load_key_entry_locked_retry {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (w : Option watchdog_rs.WatchPoint) (e : anyhow.Error)
    (d : core.time.Duration)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_entry") = ok w)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Err e, self1))
    (hlk : IsLockedErrorContract walks code) (hw : walks e)
    (hbl : (code e).isBusyOrLocked = true)
    (hd : database.DB_BUSY_RETRY_INTERVAL = ok d)
    (hsleep : threadSleep d = ok ()) :
    database.KeystoreDB.load_key_entry inst self key key_type load_bits caller_uid
      check_permission =
    database.KeystoreDB.load_key_entry_loop inst check_permission self1 key key_type load_bits
      caller_uid := by
  sorry

/-- conditional: if the access tuple of the descriptor resolves to `acc` and the permission callback
returns an error `e` on its descriptor and access vector, `load_key_entry` returns an error with the
root cause of `e`: no key is returned. Hypotheses: `watch` returns; the contract for
`load_key_entry_internal` with the observation `access`; `load_key_entry_internal` returns an error
`e'` (the contract gives its root cause) whose root cause is not an SQLite busy or locked error
(`FinalError`, with the contract for `is_locked_error`); the outcomes of the resolution and of the
callback; `format` and `from_str_nonconst` do not panic; the `context` assumption for
`anyhow::Error`.
Intent: the comment database.rs:2399-2400 ("It is vital that we return here if the permission is
denied") and the integration test keystore2/tests/grant_key.rs:135-147 (a denied load returns
`PERMISSION_DENIED`). -/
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
    (hint_c : LoadKeyEntryInternalContract access root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_entry") = ok w)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Err e', self1))
    (hlk : IsLockedErrorContract walks code) (hfinal : FinalError walks code e')
    (hacc : access self key key_type caller_uid = .Ok acc)
    (hperm : inst.call check_permission (acc.descriptor, acc.vector) = ok (.Err e))
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : AnyCtxLaw root (database.KeyIdGuard × database.KeyEntry)) :
    ∃ e'', database.KeystoreDB.load_key_entry inst self key key_type load_bits caller_uid
        check_permission = ok (.Err e'', self1) ∧ root e'' = root e := by
  sorry

/-! ### One pass of the retry loop

These three theorems state one step of `load_key_entry_loop` from any database `self`. Chained, they
give the result after a finite number of busy or locked attempts followed by a final one. -/

/-- conditional: one pass of the loop: if `load_key_entry_internal` from `self` returns `Ok x` and
the database `self1`, the loop returns `(Ok x, self1)`. Hypothesis: the call returns
`(Ok x, self1)`.
Intent: the code database.rs:2354-2362 (`Ok(result) => break Ok(result)`). -/
theorem load_key_entry_loop_success {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (x : database.KeyIdGuard × database.KeyEntry)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Ok x, self1)) :
    database.KeystoreDB.load_key_entry_loop inst check_permission self key key_type load_bits
      caller_uid = ok (.Ok x, self1) := by
  sorry

/-- conditional: one pass of the loop: if `load_key_entry_internal` from `self` returns an error `e`
whose root cause is not an SQLite busy or locked error, the loop returns an `Err e'` with the same
root cause as `e`, and the database `self1`. Hypotheses: the call returns `(Err e, self1)`; the
contract for `is_locked_error`, and `e` is final (`FinalError`); `format` and
`from_str_nonconst` do not panic; the `context` assumption for `anyhow::Error`.
Intent: the code database.rs:2363-2369 and the doc comment database.rs:1576-1578. -/
theorem load_key_entry_loop_other_error (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0) (e : anyhow.Error)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Err e, self1))
    (hlk : IsLockedErrorContract walks code) (hfinal : FinalError walks code e)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : AnyCtxLaw root (database.KeyIdGuard × database.KeyEntry)) :
    ∃ e', database.KeystoreDB.load_key_entry_loop inst check_permission self key key_type
        load_bits caller_uid = ok (.Err e', self1) ∧ root e' = root e := by
  sorry

/-- conditional: one pass of the loop: if `load_key_entry_internal` from `self` returns an SQLite busy
or locked error, the loop waits for the retry interval and continues from the database `self1` that
the failing call returned. Hypotheses: the call returns `(Err e, self1)`; the contract for
`is_locked_error`, the cause chain of `e` can be walked and its root cause is a busy or locked error;
the retry interval evaluates to `d`; `sleep d` returns.
Intent: the code database.rs:2363-2366 and the doc comment database.rs:1576-1578. -/
theorem load_key_entry_loop_locked_step {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0) (e : anyhow.Error)
    (d : core.time.Duration)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Err e, self1))
    (hlk : IsLockedErrorContract walks code) (hw : walks e)
    (hbl : (code e).isBusyOrLocked = true)
    (hd : database.DB_BUSY_RETRY_INTERVAL = ok d)
    (hsleep : threadSleep d = ok ()) :
    database.KeystoreDB.load_key_entry_loop inst check_permission self key key_type load_bits
      caller_uid =
    database.KeystoreDB.load_key_entry_loop inst check_permission self1 key key_type load_bits
      caller_uid := by
  sorry
