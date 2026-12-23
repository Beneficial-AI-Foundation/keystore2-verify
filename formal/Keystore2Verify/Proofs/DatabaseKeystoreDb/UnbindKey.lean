/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-! `unbind_key` runs an immediate transaction `TX_unbind_key`. Its closure resolves the access
tuple of the descriptor with `load_access_tuple`, calls the permission callback on the descriptor
and the access vector of that tuple, and only if the callback returns `Ok` removes the rows of the
key with `remove_key_rows`, whose flag asks for garbage collection. The helpers are not translated,
and their SQLite effects are not modelled. -/

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open core.ops.function renaming Fn → FnTrait
open Keystore2Verify.Permission (KeyDesc)
open database.KeystoreDB.unbind_key.closure.Insts renaming
  CoreOpsFunctionFnTupleShared4TransactionResultPairBoolTupleError → unbindFn

/-- boundary(KeystoreDB::load_access_tuple, KeystoreDB::remove_key_rows): the statement pins the
arguments and the outcome of the two opaque helper calls. The rows that `remove_key_rows` changes
are SQLite state that the model does not represent.
conditional: if the access tuple of the descriptor resolves to `acc`, the callback returns `Ok` on
its descriptor and access vector, and `remove_key_rows` on the key id of `acc` returns `Ok g`, the
transaction closure returns `Ok (g, ())` with `g = decide (0 < deleted tx acc.key_id)` (true
exactly when at least one row was deleted). Because `KeystoreDB::remove_key_rows` is left opaque by
extraction, the flag conjunct `g = decide (0 < deleted tx acc.key_id)` comes directly from its
contract (`RemoveKeyRowsFlagContract deleted`), while the extracted closure proves the
`load_access_tuple` → permission callback → `remove_key_rows` → `.map`/`.context` control flow.
Hypotheses: the outcomes of the three calls; the contract for opaque `KeystoreDB::remove_key_rows`
(`RemoveKeyRowsFlagContract deleted`); the `context` assumption for `anyhow::Error` at the three
result types.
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
    (h1 : ExternalsMore.AnyWalkedStrCtxSpec walks root database.KeyAccessInfo)
    (h2 : ExternalsMore.AnyWalkedStrCtxSpec walks root Unit)
    (h3 : ExternalsMore.AnyWalkedStrCtxSpec walks root (Bool × Unit)) :
    (unbindFn inst).call (key, key_type, caller_uid, check_permission) tx = ok (.Ok (g, ())) ∧
      g = decide (0 < deleted tx acc.key_id) := by
  have ha := h1.1 (Or.inr rfl) acc (toStr "Trying to get access tuple.")
  have hp := h2.1 (Or.inr rfl) () (toStr "While checking permission.")
  have hh := h3.1 (Or.inr rfl) (g, ()) (toStr "Trying to remove key DB rows")
  refine ⟨?_, hflag tx acc.key_id g hrm⟩
  unfold unbindFn
  open database.KeystoreDB.unbind_key.closure.Insts in
  unfold CoreOpsFunctionFnTupleShared4TransactionResultPairBoolTupleError.call
  open database.KeystoreDB.unbind_key.closure.closure.Insts in
  simp [hacc, ha, hperm, hp, hrm, hh, core.result.Result.map,
    CoreOpsFunctionFnOnceTupleBoolPairBoolTuple.call_once,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- boundary(KeystoreDB::load_access_tuple): the statement pins the arguments and the outcome of the
call. conditional: if the access tuple resolves to `acc` and the permission callback returns an
error `e` on its descriptor and access vector, the transaction closure returns an error with the
root cause of `e`. No hypothesis is made about `remove_key_rows`: it is not called, and no row is
removed.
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
    (h1 : ExternalsMore.AnyWalkedStrCtxSpec walks root database.KeyAccessInfo)
    (h2 : ExternalsMore.AnyWalkedStrCtxSpec walks root Unit) :
    ∃ e', (unbindFn inst).call (key, key_type, caller_uid, check_permission) tx = ok (.Err e') ∧
      root e' = root e := by
  have ha := h1.1 (Or.inr rfl) acc (toStr "Trying to get access tuple.")
  obtain ⟨e', he, hh⟩ := h2.2 e (toStr "While checking permission.") hw
  refine ⟨e', ?_, hh⟩
  unfold unbindFn
  open database.KeystoreDB.unbind_key.closure.Insts in
  unfold CoreOpsFunctionFnTupleShared4TransactionResultPairBoolTupleError.call
  simp [hacc, ha, hperm, he, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- boundary(KeystoreDB::load_access_tuple): the statement pins the arguments and the outcome of the
call. conditional: if the access tuple of the descriptor cannot be resolved (error `e`, for example
no such key), the transaction closure returns an error with the root cause of `e`; the callback is
not called. Hypotheses: `load_access_tuple` returns `Err e`; the `context` assumption for
`anyhow::Error`.
message text not specified (idealisation I6)
Intent: the code database.rs:2509-2510 (`.context(..)?` returns at once). -/
theorem unbind_key_closure_access_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    {T0 : Type}
    (inst : FnTrait T0 (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (tx : rusqlite.transaction.Transaction) (key : KeyDesc) (key_type : database.KeyType)
    (caller_uid : utils.AppUid) (check_permission : T0) (e : anyhow.Error) (hw : walks e)
    (hacc : database.KeystoreDB.load_access_tuple tx key key_type caller_uid = ok (.Err e))
    (h1 : ExternalsMore.AnyWalkedStrCtxSpec walks root database.KeyAccessInfo) :
    ∃ e', (unbindFn inst).call (key, key_type, caller_uid, check_permission) tx = ok (.Err e') ∧
      root e' = root e := by
  obtain ⟨e', he, hh⟩ := h1.2 e (toStr "Trying to get access tuple.") hw
  refine ⟨e', ?_, hh⟩
  unfold unbindFn
  open database.KeystoreDB.unbind_key.closure.Insts in
  unfold CoreOpsFunctionFnTupleShared4TransactionResultPairBoolTupleError.call
  simp [hacc, he, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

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
theorem unbind_key_closure_remove_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    {T0 : Type}
    (inst : FnTrait T0 (KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (tx : rusqlite.transaction.Transaction) (key : KeyDesc) (key_type : database.KeyType)
    (caller_uid : utils.AppUid) (check_permission : T0) (acc : database.KeyAccessInfo)
    (e : anyhow.Error) (hw : walks e)
    (hacc : database.KeystoreDB.load_access_tuple tx key key_type caller_uid = ok (.Ok acc))
    (hperm : inst.call check_permission (acc.descriptor, acc.vector) = ok (.Ok ()))
    (hrm : database.KeystoreDB.remove_key_rows tx acc.key_id = ok (.Err e))
    (h1 : ExternalsMore.AnyWalkedStrCtxSpec walks root database.KeyAccessInfo)
    (h2 : ExternalsMore.AnyWalkedStrCtxSpec walks root Unit)
    (h3 : ExternalsMore.AnyWalkedStrCtxSpec walks root (Bool × Unit)) :
    ∃ e', (unbindFn inst).call (key, key_type, caller_uid, check_permission) tx = ok (.Err e') ∧
      root e' = root e := by
  have ha := h1.1 (Or.inr rfl) acc (toStr "Trying to get access tuple.")
  have hp := h2.1 (Or.inr rfl) () (toStr "While checking permission.")
  obtain ⟨e', he, hh⟩ := h3.2 e (toStr "Trying to remove key DB rows") hw
  refine ⟨e', ?_, hh⟩
  unfold unbindFn
  open database.KeystoreDB.unbind_key.closure.Insts in
  unfold CoreOpsFunctionFnTupleShared4TransactionResultPairBoolTupleError.call
  simp [hacc, ha, hperm, hp, hrm, he, core.result.Result.map,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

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
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Unit)
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction (unbindFn inst) self
        (.Immediate (toStr "TX_unbind_key")) (key, key_type, caller_uid, check_permission) =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result Unit anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.unbind_key inst self key key_type caller_uid check_permission =
      ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1 := by
  have _ := hwdrop
  have hc := hwt.2.2.2.2 inst self (.Immediate (toStr "TX_unbind_key"))
    (key, key_type, caller_uid, check_permission) hconn
  obtain ⟨fmt, hf⟩ := hargs (toStr "keystore2/src/database.rs:2521")
  obtain ⟨message, hm⟩ := hfmt fmt
  unfold database.KeystoreDB.unbind_key at hret
  simp only [hwatch, bind_ok] at hret
  cases ht : database.KeystoreDB.with_transaction (unbindFn inst) self
      (.Immediate (toStr "TX_unbind_key")) (key, key_type, caller_uid, check_permission) with
  | vis i k => simp [ht] at hret
  | div => simp [ht] at hret
  | ret pair =>
    obtain ⟨r, db⟩ := pair
    change _ = ok (r, db) at ht
    have hh := hc.2.1 r0 hfirst r db ht
    have hd := hc.2.2.1 r db ht
    cases r with
    | Ok value =>
      have hx := hctx.1 (Or.inl rfl) value message
      simp only [ht, hf, hm, bind_ok, core.hint.must_use, uncurry_apply_pair] at hret
      rw [hx, bind_ok] at hret
      simp only [Result.ok.injEq, Prod.mk.injEq] at hret
      obtain ⟨hre, hdb⟩ := hret
      subst r1
      subst self1
      exact ⟨⟨fun x h => hh.1 x h, fun e h => (hh.2 e h).elim fun _ h' => by cases h'.1⟩, hd⟩
    | Err e =>
      obtain ⟨e', hx, he⟩ := hctx.2 e message (hwalk e db ht)
      simp only [ht, hf, hm, bind_ok, core.hint.must_use, uncurry_apply_pair] at hret
      rw [hx, bind_ok] at hret
      simp only [Result.ok.injEq, Prod.mk.injEq] at hret
      obtain ⟨hre, hdb⟩ := hret
      subst r1
      subst self1
      refine ⟨⟨(fun x h => by cases hh.1 x h), fun x h => ?_⟩, hd⟩
      obtain ⟨y, hy, hr⟩ := hh.2 x h
      cases hy
      exact ⟨e', rfl, he.trans hr⟩

end Keystore2Verify.DatabaseKeystoreDb

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open core.ops.function renaming Fn → FnTrait
open Keystore2Verify.Permission (KeyDesc)
open database.KeystoreDB.unbind_key.closure.Insts renaming
  CoreOpsFunctionFnTupleShared4TransactionResultPairBoolTupleError → unbindFn

/-- **Spec theorem for
`keystore2::database::{keystore2::database::KeystoreDB}::unbind_key`**

boundary(KeystoreDB::with_transaction): `with_transaction` is left opaque by extraction, so the
`ContextOutcome` against the first-attempt result `r0` and `DbFrame` come from its contract
(`WithTransactionContract`), while `unbind_key` proves the watchdog call, immediate transaction
`TX_unbind_key` wiring with `(key, key_type, caller_uid, check_permission)`, `ks_err!()`
formatting, and outer `anyhow::Context::context` root-cause preservation.
dropped effect: the rollback of the transaction when dropped after a closure error or failed
commit is not represented (idealisation I1).
message text not specified (idealisation I6).
conditional: for a captureless permission callback (`Unit`, as at service.rs:355), when `watch`
returns `w` (whose drop returns), `self.conn` is a keystore2 connection, the first attempt of
`with_transaction` is final with result `r0` (`TxFirstAttempt`), and `with_transaction` returns a
pair whose error (if any) has a walkable cause chain, `unbind_key` returns `(r1, self1)` where
`r1` is `r0` with context messages added on errors (`ContextOutcome root r0 r1`) and `self1`
preserves `self.gc` and `self.perboot` (`DbFrame`).
Intent: database.rs:2496-2522 (`unbind_key` marks a key unreferenced and removes grants in
immediate transaction `TX_unbind_key` after permission check and wraps errors with `ks_err!()`) and
database.rs:823-827 (`KeystoreDB` methods do not assign `gc` or `perboot`). -/
@[step]
theorem unbind_key_spec (root : anyhow.Error → ErrRoot)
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
    (htx : with_transaction (unbindFn inst) self
      (.Immediate (toStr "TX_unbind_key")) (key, key_type, caller_uid, check_permission)
      ⦃ ((r : core.result.Result Unit anyhow.Error), (_db1 : database.KeystoreDB)) =>
        ∀ e, r = .Err e → walks e ⦄)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Unit) :
    unbind_key inst self key key_type caller_uid check_permission ⦃
        ((r1 : core.result.Result Unit anyhow.Error), (self1 : database.KeystoreDB)) =>
      ContextOutcome root r0 r1 ∧ DbFrame self self1 ⦄ := by
  have _ := hwdrop
  unfold unbind_key
  have hw_spec : watchdog_helper.watchdog.watch (toStr "KeystoreDB::unbind_key")
      ⦃ fun _ => True ⦄ := Keystore2Verify.SpecStyle.spec_of_ok hwatch trivial
  step with hw_spec
  step with Keystore2Verify.StepAdapters.spec_with_eq htx as ⟨r, self1, hteq, hwalk⟩
  step*
  have hc := hwt.2.2.2.2 inst self (.Immediate (toStr "TX_unbind_key"))
    (key, key_type, caller_uid, check_permission) hconn
  have hh := hc.2.1 r0 hfirst r self1 hteq
  have hd := hc.2.2.1 r self1 hteq
  cases r with
  | Ok value =>
    have hx : core.result.Result.Insts.AnyhowContext.context
        anyhow.Error.Insts.AnyhowContextExtStdError alloc.string.String.Insts.CoreFmtDisplay
        (core.result.Result.Ok value) s1 ⦃ (res : core.result.Result Unit anyhow.Error) =>
          res = .Ok value ⦄ := by
      rw [hctx.1 (Or.inl rfl) value s1, WP.spec_ok]
    step with hx as ⟨r1, hr1⟩
    subst hr1
    exact ⟨⟨fun x h => hh.1 x h, fun e h => (hh.2 e h).elim fun _ h' => by cases h'.1⟩, hd⟩
  | Err e =>
    obtain ⟨e', hx, he⟩ := hctx.2 e s1 (hwalk e rfl)
    have hctx_spec : core.result.Result.Insts.AnyhowContext.context
        anyhow.Error.Insts.AnyhowContextExtStdError alloc.string.String.Insts.CoreFmtDisplay
        (core.result.Result.Err e) s1 ⦃ (res : core.result.Result Unit anyhow.Error) =>
          res = .Err e' ⦄ := by
      rw [hx, WP.spec_ok]
    step with hctx_spec as ⟨r1, hr1⟩
    subst hr1
    refine ⟨⟨(fun x h => by cases hh.1 x h), fun x h => ?_⟩, hd⟩
    obtain ⟨y, hy, hr⟩ := hh.2 x h
    cases hy
    exact ⟨e', rfl, he.trans hr⟩

end keystore2.database.KeystoreDB
