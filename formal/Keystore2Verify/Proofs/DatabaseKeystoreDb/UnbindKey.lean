import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open core.ops.function renaming Fn → FnTrait
open Keystore2Verify.Permission (KeyDesc AnyhowStrCtxLaw)
open database.KeystoreDB.unbind_key.closure.Insts renaming
  CoreOpsFunctionFnTupleShared4TransactionResultPairBoolTupleError → unbindFn

/-! `unbind_key` runs an immediate transaction `TX_unbind_key`. Its closure resolves the access tuple
of the descriptor with `load_access_tuple`, calls the permission callback on the descriptor and the
access vector of that tuple, and only if the callback returns `Ok` removes the rows of the key with
`remove_key_rows`, whose flag asks for garbage collection. The helpers are not translated, and
their SQLite effects are not modelled. -/

/-- boundary(KeystoreDB::load_access_tuple, remove_key_rows): the statement pins the arguments and
the outcome of the two helper calls. The rows that `remove_key_rows` changes are SQLite state that
the model does not represent.
conditional: if the access tuple of the descriptor resolves to `acc`, the callback returns `Ok` on its
descriptor and access vector, and `remove_key_rows` on the key id of `acc` returns `Ok g`, the
transaction closure returns `Ok (g, ())`. Hypotheses: the outcomes of the three calls; the `context`
assumption for `anyhow::Error` at the three result types.
Intent: doc comment database.rs:2496-2497 (the key is marked unreferenced and its grants removed;
the flag is a hint for the garbage collector) and the tests that unbind keys
(database/tests.rs:529, 600, 823). -/
theorem unbind_key_closure_ok (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    {T0 : Type}
    (inst : FnTrait T0 (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (tx : rusqlite.transaction.Transaction) (key : KeyDesc) (key_type : database.KeyType)
    (caller_uid : utils.AppUid) (check_permission : T0) (acc : database.KeyAccessInfo)
    (g : Bool)
    (hacc : database.KeystoreDB.load_access_tuple tx key key_type caller_uid = ok (.Ok acc))
    (hperm : inst.call check_permission (acc.descriptor, acc.vector) = ok (.Ok ()))
    (deleted : rusqlite.transaction.Transaction → Std.I64 → Nat)
    (hflag : RemoveKeyRowsFlagContract deleted)
    (hrm : database.KeystoreDB.remove_key_rows tx acc.key_id = ok (.Ok g))
    (h1 : ExternalsMore.AnyWalkedStrCtxLaw walks root database.KeyAccessInfo) (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root Unit)
    (h3 : ExternalsMore.AnyWalkedStrCtxLaw walks root (Bool × Unit)) :
    (unbindFn inst).call (key, key_type, caller_uid, check_permission) tx = ok (.Ok (g, ())) ∧
      g = decide (0 < deleted tx acc.key_id) := by
  sorry

/-- boundary(KeystoreDB::load_access_tuple): the resolved tuple supplies the callback arguments.
conditional: if the callback fails after tuple resolution, the unbind closure propagates
the failure before removing any rows.
Intent: database.rs:2509-2520. -/
theorem unbind_key_closure_permission_fail (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    {T0 : Type}
    (inst : FnTrait T0 (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (tx : rusqlite.transaction.Transaction) (key : KeyDesc) (key_type : database.KeyType)
    (caller_uid : utils.AppUid) (check_permission : T0) (acc : database.KeyAccessInfo)
    (x : Error)
    (hacc : database.KeystoreDB.load_access_tuple tx key key_type caller_uid = ok (.Ok acc))
    (h1 : ExternalsMore.AnyWalkedStrCtxLaw walks root database.KeyAccessInfo)
    (hperm : inst.call check_permission (acc.descriptor, acc.vector) = fail x) :
    (unbindFn inst).call (key, key_type, caller_uid, check_permission) tx = fail x := by
  sorry

/-- boundary(KeystoreDB::load_access_tuple): the statement pins the arguments and the outcome of the
call. conditional: if the access tuple resolves to `acc` and the permission callback returns an error
`e` on its descriptor and access vector, the transaction closure returns an error with the root cause
of `e`. No hypothesis is made about `remove_key_rows`: it is not called, and no row is removed.
Hypotheses: the outcomes of the two calls; the `context` assumption for `anyhow::Error`.
message text not specified (idealisation I6)
Intent: the comment database.rs:2512-2515 ("It is vital that we return here if the permission is
denied"). -/
theorem unbind_key_closure_denied (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    {T0 : Type}
    (inst : FnTrait T0 (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (tx : rusqlite.transaction.Transaction) (key : KeyDesc) (key_type : database.KeyType)
    (caller_uid : utils.AppUid) (check_permission : T0) (acc : database.KeyAccessInfo)
    (e : anyhow.Error) (hw : walks e)
    (hacc : database.KeystoreDB.load_access_tuple tx key key_type caller_uid = ok (.Ok acc))
    (hperm : inst.call check_permission (acc.descriptor, acc.vector) = ok (.Err e))
    (h1 : ExternalsMore.AnyWalkedStrCtxLaw walks root database.KeyAccessInfo) (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root Unit) :
    ∃ e', (unbindFn inst).call (key, key_type, caller_uid, check_permission) tx = ok (.Err e') ∧
      root e' = root e := by
  sorry

/-- boundary(KeystoreDB::load_access_tuple): the statement pins the arguments and the outcome of the
call. conditional: if the access tuple of the descriptor cannot be resolved (error `e`, for example
no such key), the transaction closure returns an error with the root cause of `e`; the callback is
not called. Hypotheses: `load_access_tuple` returns `Err e`; the `context` assumption for
`anyhow::Error`.
message text not specified (idealisation I6)
Intent: the code database.rs:2509-2510 (`.context(..)?` returns at once). -/
theorem unbind_key_closure_access_error (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    {T0 : Type}
    (inst : FnTrait T0 (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (tx : rusqlite.transaction.Transaction) (key : KeyDesc) (key_type : database.KeyType)
    (caller_uid : utils.AppUid) (check_permission : T0) (e : anyhow.Error) (hw : walks e)
    (hacc : database.KeystoreDB.load_access_tuple tx key key_type caller_uid = ok (.Err e))
    (h1 : ExternalsMore.AnyWalkedStrCtxLaw walks root database.KeyAccessInfo) :
    ∃ e', (unbindFn inst).call (key, key_type, caller_uid, check_permission) tx = ok (.Err e') ∧
      root e' = root e := by
  sorry

/-- boundary(KeystoreDB::load_access_tuple, remove_key_rows): the statement pins the arguments and
the outcome of the two helper calls.
conditional: if the access tuple resolves to `acc`, the callback returns `Ok` on its descriptor and
access vector, and `remove_key_rows` on the key id of `acc` returns an error `e`, the transaction
closure returns an error with the root cause of `e`. Hypotheses: the outcomes of the three calls;
the `context` assumption for `anyhow::Error` at the three result types.
message text not specified (idealisation I6)
Intent: the code database.rs:2518-2520 (`remove_key_rows(..).map(..).context(..)` keeps the error),
so that `with_transaction` rolls the transaction back and the key stays bound (doc comment
database.rs:2496-2497). -/
theorem unbind_key_closure_remove_error (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    {T0 : Type}
    (inst : FnTrait T0 (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (tx : rusqlite.transaction.Transaction) (key : KeyDesc) (key_type : database.KeyType)
    (caller_uid : utils.AppUid) (check_permission : T0) (acc : database.KeyAccessInfo)
    (e : anyhow.Error) (hw : walks e)
    (hacc : database.KeystoreDB.load_access_tuple tx key key_type caller_uid = ok (.Ok acc))
    (hperm : inst.call check_permission (acc.descriptor, acc.vector) = ok (.Ok ()))
    (hrm : database.KeystoreDB.remove_key_rows tx acc.key_id = ok (.Err e))
    (h1 : ExternalsMore.AnyWalkedStrCtxLaw walks root database.KeyAccessInfo) (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root Unit)
    (h3 : ExternalsMore.AnyWalkedStrCtxLaw walks root (Bool × Unit)) :
    ∃ e', (unbindFn inst).call (key, key_type, caller_uid, check_permission) tx = ok (.Err e') ∧
      root e' = root e := by
  sorry

/-- dropped effect: the rollback of the transaction when it is dropped after a closure error or a
failed commit; the model does not represent the drop (idealisation I1).
conditional: when the first attempt of `with_transaction` returns and is final with the result `r0`
(`TxFirstAttempt`) and the method returns `r1`, `r1` is `r0` with context messages added to an error
(`ContextOutcome`). The database returned keeps the `gc` and `perboot` of `self` (`DbFrame`); its
connection is SQLite state that the model does not represent. The transaction is run in the
immediate mode `TX_unbind_key` on the tuple of the key descriptor, the key type, the caller uid and
the callback `check_permission`. Hypotheses: `watch` returns, and so does the drop of its watch
point when the method returns (`WatchDropReturns drops w`); the contract for `with_transaction`, and
the connection of `self` is one of keystore2 (`KeystoreConn stock`); the first attempt with that
closure and the observations `begin`, `commit` (after the closure) and `drops` (the drop of the
watch point returns); the method returns `r1` (the contract for `with_transaction` is stated on its
returning path); `format` and `from_str_nonconst` do not panic; the `context` assumption for
`anyhow::Error`. With the statements about the closure, `r0` is `Ok ()` only when the callback
accepted the resolved access tuple. The callback captures nothing (type `Unit`), as those that
keystore2 passes (service.rs:355): the contract for `with_transaction` covers the closure of
`unbind_key` only at this callback type.
Intent: doc comment database.rs:2496-2497, the comment database.rs:2512-2515 and the struct
database.rs:823-827 (no method assigns `gc` or `perboot`). -/
theorem unbind_key_transaction (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (inst : FnTrait Unit
      (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (caller_uid : utils.AppUid) (check_permission : Unit)
    (w : Option watchdog_rs.WatchPoint)
    (r0 : core.result.Result Unit anyhow.Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::unbind_key") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (hfirst : TxFirstAttempt walks code begin commit drops (unbindFn inst)
      (key, key_type, caller_uid, check_permission) self
      (database.TransactionBehavior.Immediate (toStr "TX_unbind_key")) r0)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxLaw walks root Unit)
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction (unbindFn inst) self
        (.Immediate (toStr "TX_unbind_key")) (key, key_type, caller_uid, check_permission) =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result Unit anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.unbind_key inst self key key_type caller_uid check_permission =
      ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1 := by
  sorry
