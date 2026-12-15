import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorems for `keystore2::database::KeystoreDB::load_key_entry`

`load_key_entry` loads a key entry and checks the permission of the caller. It calls
`load_key_entry_internal` in a loop and tries again when the database is busy or locked.

`load_key_entry` calls `load_key_entry_internal` in a loop (`load_key_entry_loop`). In the Rust
source the permission callback `check_permission` is not called in this function: it is passed on
to `load_key_entry_internal`. Each statement says what one pass of the loop does, with the outcome
of `load_key_entry_internal` (one read of the database). The contract for `load_key_entry_internal`
(for the permission callbacks that keystore2 passes, `PermCheckCallback`) ties a returned key to the
permission check and to `load_key_components`, and an error to the step it comes from; the contract
for `is_locked_error` says which errors are retried. The key id lock that `load_key_entry_internal`
takes is not represented (idealisations I1, I2): no statement says that the returned guard holds it,
or that a failing call releases it. The loop has no bound on the number of retries, so no theorem
says that it ends: the spec theorems state the pass whose error is final, and the step statements
about `load_key_entry_loop` compose for any finite number of busy or locked attempts.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open core.ops.function renaming Fn → FnTrait
open Keystore2Verify.Permission (KeyDesc)

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::load_key_entry`**

boundary(KeystoreDB::load_key_entry_internal): the statement pins the outcome of the call; the
contract for it says where the guard and the entry come from, and which step an error comes from.
Left open: the key id lock that the returned guard holds (released when it drops), and the SQLite
rows that the loads and the steps read.
dropped effect: a key id lock that the failing call took (for a `KEY_ID` descriptor, or after the
permission check) is released when its guard drops (database.rs:629-636); the model has no lock set
(idealisations I1, I2).
conditional: the run in which `load_key_entry_internal` returns `Ok x` or an error that is final
for `is_locked_error`. The database returned is the database `self1` that the call returned, which
keeps the `gc` and `perboot` of `self` (`DbFrame`, by the contract). If the call returns `Ok x`,
the result is that same `Ok x`, with no context added; and, by the contract for
`load_key_entry_internal` (`LoadedEntryOf`), the access tuple of the descriptor was resolved to
`acc`, the callback returned `Ok` on its descriptor and access vector, the guard and the entry both
have the key id of `acc`, and the entry is what `load_key_components` returned for that key id and
`load_bits` on the transaction where the run read it (on the connection of `self`), whose commit
succeeded. With the contract, if the access tuple resolves to `acc`, the callback accepts it, the
run reads the components `ent` on the transaction `tx` (`LoadEntryReadTx`) and the commit of `tx`
succeeds, then the result is the guard of the key id of `acc` and `ent`. In the Rust source this
branch returns without calling `sleep`. If the call returns an error `e0` whose root cause is not
an SQLite busy or locked error, the result is an `Err e` with the same root cause as `e0`; by the
contract (`LoadEntryErrorFrom`), the root cause of `e0` is that of one observed failure: resolving
the access tuple, the permission callback, rolling back the first transaction or starting a new one
(`post`), resolving the key again by its id, `load_key_components`, or the commit of the
transaction where the run read the key (`commitTx`). With the contract, if the access tuple
resolves to `acc` and the permission callback returns an error on it, the result has the root
cause of that error: no key is returned. In the Rust source this path returns at once, without
waiting or retrying.
Hypotheses: `watch` returns, and so does the drop of its watch point when the method returns
(`WatchDropReturns drops w`); the callback is one that keystore2 passes (`PermCheckCallback`); the
contract for `load_key_entry_internal` with the observations `access`, `post` and `commitTx`; the
call of `load_key_entry_internal` returns (it does not panic, see `load_key_entry_internal_fails`;
the contract states only runs that return). Only when it returns an error `e0`: the contract for
`is_locked_error`, and `e0` is a final error for it (`FinalError`: a busy or locked error is
retried, see `load_key_entry_locked_retry`); `format` and `from_str_nonconst` do not panic; the
`context` assumption for `anyhow::Error` (`FinalError` supplies the stable returning walk on `e0`
used by the String context).
message text not specified (idealisation I6)
Intent: the code database.rs:2447-2452 (the entry is returned once `load_key_components` and the
commit succeed), the doc comment database.rs:2339-2343 and the test
`test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508-528), which loads a stored
key.
Intent: the code database.rs:2363-2369 (`return Err(e).context(ks_err!())`), the doc comment
database.rs:1576-1578 (only busy and locked errors are retried), and the test
`test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:531-534: loading an unbound key
gives `KEY_NOT_FOUND`, an error of `load_access_tuple`); the struct database.rs:823-827 (no method
assigns `gc` or `perboot`).
Intent: the comment database.rs:2399-2400 ("It is vital that we return here if the permission is
denied") and the integration test keystore2/tests/grant_key.rs:135-147 (a denied load returns
`PERMISSION_DENIED`); the struct database.rs:823-827 (no method assigns `gc` or `perboot`). -/
@[step]
theorem load_key_entry_spec (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : LoadEntryAccess)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (w : Option watchdog_rs.WatchPoint)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_entry") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hint : load_key_entry_internal inst self key key_type load_bits caller_uid
      check_permission ⦃ fun _ => True ⦄)
    (herr : ∀ e self1, load_key_entry_internal inst self key key_type load_bits caller_uid
        check_permission = ok (.Err e, self1) →
      IsLockedErrorContract walks code ∧ FinalError walks code e ∧ AllocFmtFormatSpec ∧
      CoreFmtArgumentsFromStrNonconstSpec ∧
      ExternalsMore.AnyWalkedCtxSpec walks root (database.KeyIdGuard × database.KeyEntry)) :
    load_key_entry inst self key key_type load_bits caller_uid check_permission ⦃
        ((res : core.result.Result (database.KeyIdGuard × database.KeyEntry) anyhow.Error),
          (db1 : database.KeystoreDB)) =>
      DbFrame self db1 ∧
      match res with
      | .Ok x =>
          load_key_entry_internal inst self key key_type load_bits caller_uid check_permission =
            ok (.Ok x, db1) ∧
          LoadedEntryOf inst access post commitTx self key key_type load_bits caller_uid
            check_permission x
      | .Err e => ∃ e0,
          load_key_entry_internal inst self key key_type load_bits caller_uid check_permission =
            ok (.Err e0, db1) ∧
          root e = root e0 ∧
          LoadEntryErrorFrom inst access post commitTx root self key key_type load_bits caller_uid
            check_permission e0 ⦄ := by
  have _ := hwdrop
  unfold load_key_entry
  rw [hwatch, bind_ok]
  obtain ⟨⟨r, db⟩, hi, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hint
  have hc := hint_c T0 inst hcb self key key_type load_bits caller_uid check_permission r db hi
  unfold load_key_entry_loop
  rw [loop]
  unfold load_key_entry_loop.body
  cases r with
  | Ok x =>
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := (.Ok x, db)) ?_ ⟨hc.1, hi, hc.2.1 x rfl⟩
    simp [hi]
  | Err err =>
    obtain ⟨hl, hfinal, hf, ha, hctx⟩ := herr err db hi
    have hlk := hl err hfinal.1
    rw [hfinal.2] at hlk
    obtain ⟨fmt, hfmt⟩ := ha (toStr "keystore2/src/database.rs:2368")
    obtain ⟨msg, hmsg⟩ := hf fmt
    obtain ⟨e, he, hr⟩ := hctx.2 err msg hfinal.1
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := (.Err e, db)) ?_ ⟨hc.1, err, hi, hr, hc.2.2.1 err rfl⟩
    simp [hi, hlk, hfmt, hmsg, he, core.hint.must_use]

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::load_key_entry`**

boundary(KeystoreDB::load_key_entry_internal): the statement pins the outcome of the call; the
contract for it says where the guard and the entry come from, and which step an error comes from.
Left open: the key id lock that the returned guard holds, and the SQLite rows that the loads and the
steps read.
dropped effect: a key id lock that the failing call took is released when its guard drops
(database.rs:629-636); the model has no lock set (idealisations I1, I2).
conditional: one pass of the loop `load_key_entry_loop` from any database `self`, in which
`load_key_entry_internal` returns `Ok x` or an error that is final for `is_locked_error`. The
database returned is the database `self1` that the call returned, which keeps the `gc` and
`perboot` of `self` (`DbFrame`, by the contract). If the call returns `Ok x`, the loop returns
`(Ok x, self1)`, and `x` is what `LoadedEntryOf` says: the callback accepted the resolved access
tuple, and the guard and the entry are those of its key id, the entry loaded by
`load_key_components` with `load_bits`. If the call returns an error `e0` whose root cause is not
an SQLite busy or locked error, the loop returns an `Err e` with the same root cause as `e0`; and
`e0` comes from one of the steps of `load_key_entry_internal` (`LoadEntryErrorFrom`).
Hypotheses: the callback is one that keystore2 passes (`PermCheckCallback`); the contract for
`load_key_entry_internal` with the observations `access`, `post` and `commitTx`; the call returns
(see `load_key_entry_loop_internal_fails` for a panic). Only when it returns an error `e0`: the
contract for `is_locked_error`, and `e0` is final (`FinalError`; a busy or locked error is
`load_key_entry_loop_locked_step`); `format` and `from_str_nonconst` do not panic; the `context`
assumption for `anyhow::Error` (`FinalError` supplies the stable returning walk on `e0` used by the
String context).
message text not specified (idealisation I6)
Intent: the code database.rs:2354-2362 (`Ok(result) => break Ok(result)`) and the doc comment
database.rs:2339-2343; the struct database.rs:823-827 (no method assigns `gc` or `perboot`).
Intent: the code database.rs:2363-2369, the doc comment database.rs:1576-1578, and the test
`test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:531-534); the struct
database.rs:823-827 (no method assigns `gc` or `perboot`). -/
@[step]
theorem load_key_entry_loop_spec (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : LoadEntryAccess)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hint : load_key_entry_internal inst self key key_type load_bits caller_uid
      check_permission ⦃ fun _ => True ⦄)
    (herr : ∀ e self1, load_key_entry_internal inst self key key_type load_bits caller_uid
        check_permission = ok (.Err e, self1) →
      IsLockedErrorContract walks code ∧ FinalError walks code e ∧ AllocFmtFormatSpec ∧
      CoreFmtArgumentsFromStrNonconstSpec ∧
      ExternalsMore.AnyWalkedCtxSpec walks root (database.KeyIdGuard × database.KeyEntry)) :
    load_key_entry_loop inst check_permission self key key_type load_bits caller_uid
        ⦃ ((res : core.result.Result (database.KeyIdGuard × database.KeyEntry) anyhow.Error),
          (db1 : database.KeystoreDB)) =>
      DbFrame self db1 ∧
      match res with
      | .Ok x =>
          load_key_entry_internal inst self key key_type load_bits caller_uid check_permission =
            ok (.Ok x, db1) ∧
          LoadedEntryOf inst access post commitTx self key key_type load_bits caller_uid
            check_permission x
      | .Err e => ∃ e0,
          load_key_entry_internal inst self key key_type load_bits caller_uid check_permission =
            ok (.Err e0, db1) ∧
          root e = root e0 ∧
          LoadEntryErrorFrom inst access post commitTx root self key key_type load_bits caller_uid
            check_permission e0 ⦄ := by
  obtain ⟨⟨r, db⟩, hi, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hint
  have hc := hint_c T0 inst hcb self key key_type load_bits caller_uid check_permission r db hi
  unfold load_key_entry_loop
  rw [loop]
  unfold load_key_entry_loop.body
  cases r with
  | Ok x =>
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := (.Ok x, db)) ?_ ⟨hc.1, hi, hc.2.1 x rfl⟩
    simp [hi]
  | Err err =>
    obtain ⟨hl, hfinal, hf, ha, hctx⟩ := herr err db hi
    have hlk := hl err hfinal.1
    rw [hfinal.2] at hlk
    obtain ⟨fmt, hfmt⟩ := ha (toStr "keystore2/src/database.rs:2368")
    obtain ⟨msg, hmsg⟩ := hf fmt
    obtain ⟨e, he, hr⟩ := hctx.2 err msg hfinal.1
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := (.Err e, db)) ?_ ⟨hc.1, err, hi, hr, hc.2.2.1 err rfl⟩
    simp [hi, hlk, hfmt, hmsg, he, core.hint.must_use]

end keystore2.database.KeystoreDB

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open core.ops.function renaming Fn → FnTrait
open std.thread.functions renaming sleep → threadSleep
open Keystore2Verify.Permission (KeyDesc)

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::load_key_entry`**

boundary(KeystoreDB::load_key_entry_internal): the statement pins the outcome of the call; the
contract for it says where the guard and the entry come from. Left open: the key id lock that the
returned guard holds (released when it drops), and the SQLite rows that the loads read.
conditional: if `load_key_entry_internal` returns `Ok x` and the database `self1`, the result is
that same `Ok x` and `self1`, with no context added; and, by the contract for
`load_key_entry_internal` (`LoadedEntryOf`), the access tuple of the descriptor was resolved to
`acc`, the callback returned `Ok` on its descriptor and access vector, the guard and the entry both
have the key id of `acc`, and the entry is what `load_key_components` returned for that key id and
`load_bits` on the transaction where the run read it (on the connection of `self`), whose commit
succeeded (with the `Ok` case of `load_key_components_spec`, the load bits decide the blobs). In
the Rust source this branch returns without calling `sleep`.
Hypotheses: `watch` returns, and so does the drop of its watch point when the method returns
(`WatchDropReturns drops w`); the callback is one that keystore2 passes (`PermCheckCallback`); the
contract for `load_key_entry_internal` with the observations `access`, `post` and `commitTx`; the
call returns `(Ok x, self1)`.
Intent: doc comment database.rs:2339-2343 (the callback verifies the access tuple read by
`load_access_tuple`; the load bits select the blobs), the test
`test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508-528) and the test
`test_insert_and_load_full_keyentry_domain_app_concurrently` (database/tests.rs:1237), where the
guard protects the loaded key; the struct database.rs:823-827 (no method assigns `gc` or `perboot`).
The successful read requires authorization for the returned key on its reading transaction.
open: verification of this intended behaviour is incomplete
-/
theorem load_key_entry_success (root : anyhow.Error → ErrRoot) {T0 : Type}
    (inst : FnTrait T0
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (access : LoadEntryAccess)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (w : Option watchdog_rs.WatchPoint)
    (x : database.KeyIdGuard × database.KeyEntry)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
    (hint_c : LoadKeyEntryInternalContract access post commitTx root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_entry") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hint : database.KeystoreDB.load_key_entry_internal inst self key key_type load_bits
      caller_uid check_permission = ok (.Ok x, self1)) :
    database.KeystoreDB.load_key_entry inst self key key_type load_bits caller_uid check_permission
        ⦃ (result :
        core.result.Result (database.KeyIdGuard × database.KeyEntry) anyhow.Error ×
          database.KeystoreDB) =>
      result = (.Ok x, self1) ∧
      LoadedEntryOf inst access post commitTx self key key_type load_bits caller_uid
        check_permission x ∧ DbFrame self self1 ∧
      AuthorizedComponentRead inst access post self key key_type load_bits caller_uid
        check_permission x ⦄ := by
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
    (access : LoadEntryAccess)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0)
    (w : Option watchdog_rs.WatchPoint) (e : anyhow.Error)
    (d : core.time.Duration)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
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
  have _ := hwdrop
  refine ⟨?_, (hint_c T0 inst hcb self key key_type load_bits caller_uid check_permission (.Err e) self1 hint).1⟩
  have hlocked := hlk e hw
  rw [hbl] at hlocked
  unfold database.KeystoreDB.load_key_entry
  rw [hwatch, bind_ok]
  unfold database.KeystoreDB.load_key_entry_loop
  conv_lhs => rw [loop]
  unfold database.KeystoreDB.load_key_entry_loop.body
  simp [hint, hlocked, hd, hsleep]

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
  have _ := hcb
  have _ := hwdrop
  unfold database.KeystoreDB.load_key_entry
  rw [hwatch, bind_ok]
  unfold database.KeystoreDB.load_key_entry_loop
  rw [loop]
  simp [database.KeystoreDB.load_key_entry_loop.body, hint]

/-! ### One pass of the retry loop

These two statements, with `load_key_entry_loop_spec`, state one step of `load_key_entry_loop` from
any database `self`. Chained, they give the result after a finite number of busy or locked attempts
followed by a final one. -/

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
    (access : LoadEntryAccess)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (self self1 : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (load_bits : database.KeyEntryLoadBits)
    (caller_uid : utils.AppUid) (check_permission : T0) (e : anyhow.Error)
    (d : core.time.Duration)
    (post : LoadEntryPost access) (commitTx : LoadEntryCommit) (hcb : PermCheckCallback inst)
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
  refine ⟨?_, (hint_c T0 inst hcb self key key_type load_bits caller_uid check_permission (.Err e) self1 hint).1⟩
  have hlocked := hlk e hw
  rw [hbl] at hlocked
  unfold database.KeystoreDB.load_key_entry_loop
  conv_lhs => rw [loop]
  unfold database.KeystoreDB.load_key_entry_loop.body
  simp [hint, hlocked, hd, hsleep]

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
  have _ := hcb
  unfold database.KeystoreDB.load_key_entry_loop
  rw [loop]
  simp [database.KeystoreDB.load_key_entry_loop.body, hint]

end Keystore2Verify.DatabaseKeystoreDb
