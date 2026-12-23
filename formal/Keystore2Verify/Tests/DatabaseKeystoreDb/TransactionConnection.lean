/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Externals.Satisfiable
import Keystore2Verify.Proofs.DatabaseKeystoreDb.SetDeletedBlob
import Keystore2Verify.Proofs.DatabaseKeystoreDb.StoreNewKey
import Keystore2Verify.Proofs.DatabaseKeystoreDb.StoreNewCertificate
import Keystore2Verify.Proofs.DatabaseKeystoreDb.LoadKeyDescriptor
import Keystore2Verify.Proofs.DatabaseKeystoreDb.UnbindKey

/-!
# Regression tests for the connection of a transaction of `with_transaction`

`KeystoreDB::with_transaction` starts its transaction on `self.conn`
(`self.conn.transaction_with_behavior`, database.rs:1584-1586). The earlier predicates
`TxFirstAttempt` and `WithTransactionAssumption` accepted any transaction returned by `begin`,
including one on another connection. These tests keep the earlier predicates as
`OldTxFirstAttempt` and `OldWithTransactionAssumption`, show that they admit such a transaction,
and show that the current predicates and `WithTransactionContract` exclude it, at the five
transaction closures. They also show that the witness of `transaction_assumptions_satisfiable`
exists for every `begin` whose transactions are on `self.conn`.
-/

namespace Keystore2Verify.Tests.DatabaseKeystoreDb.TransactionConnection
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb

/-- The first attempt of `with_transaction` before the connection of the transaction was tied to
`self.conn`: the same cases as `TxFirstAttempt`, without `deref tx = ok self.conn`. -/
def OldTxFirstAttempt {F T : Type} (walks : anyhow.Error → Prop)
    (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (inst : core.ops.function.Fn F rusqlite.transaction.Transaction
      (core.result.Result (Bool × T) anyhow.Error)) (f : F)
    (self : database.KeystoreDB) (b : database.TransactionBehavior)
    (r0 : core.result.Result T anyhow.Error) : Prop :=
  (∃ e, begin self b = .Err e ∧ FinalError walks code e ∧ r0 = .Err e) ∨
  (∃ tx, begin self b = .Ok tx ∧ TxWatchReturns drops b ∧
    ((∃ e, inst.call f tx = ok (.Err e) ∧ FinalError walks code e ∧ r0 = .Err e) ∨
     (∃ g v, inst.call f tx = ok (.Ok (g, v)) ∧
       ((∃ e, commit inst f tx = .Err e ∧ FinalError walks code e ∧ r0 = .Err e) ∨
        (commit inst f tx = .Ok () ∧ GcNotifyReturns self g ∧ r0 = .Ok v)))))

/-- The contract of `with_transaction` before the connection of the transaction was tied to
`self.conn`: `WithTransactionAssumption` with `OldTxFirstAttempt` and without the clause on the
connection of the transactions that `begin` returns. -/
def OldWithTransactionAssumption {T F : Type}
    (inst : core.ops.function.Fn F rusqlite.transaction.Transaction
      (core.result.Result (Bool × T) anyhow.Error))
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop)
    (stock : rusqlite.Connection → Prop)
    (root : anyhow.Error → ErrRoot)
    (wt : database.KeystoreDB → database.TransactionBehavior → F →
      Result ((core.result.Result T anyhow.Error) × database.KeystoreDB)) : Prop :=
  ∀ self b f, KeystoreConn stock self.conn →
    (∀ r0, OldTxFirstAttempt walks code begin commit drops inst f self b r0 →
      ∀ r self1, wt self b f = ok (r, self1) → ContextOutcome root r0 r) ∧
    (∀ r self1, wt self b f = ok (r, self1) → DbFrame self self1) ∧
    (∀ tx err, begin self b = .Ok tx → TxWatchReturns drops b → dropsTx tx →
      inst.call f tx = fail err → wt self b f = fail err)

/-- The connections of two successful dereferences are equal. -/
theorem conn_eq {a b : rusqlite.Connection} (h : (ok a : Result rusqlite.Connection) = ok b) :
    a = b := by
  simpa only [Result.ok.injEq] using h

/-- The earlier first attempt admits a transaction on another connection `connB ≠ self.conn`: the
attempt in which `begin` returns `txB` and the closure returns a final error holds, and the
current first attempt does not. -/
theorem old_first_attempt_admits_foreign_transaction {F T : Type}
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (inst : core.ops.function.Fn F rusqlite.transaction.Transaction
      (core.result.Result (Bool × T) anyhow.Error)) (f : F)
    (self : database.KeystoreDB) (b : database.TransactionBehavior)
    (txB : rusqlite.transaction.Transaction) (connB : rusqlite.Connection)
    (hderef : rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref txB =
      ok connB) (hne : connB ≠ self.conn)
    (hb : begin self b = .Ok txB) (hw : TxWatchReturns drops b) (e : anyhow.Error)
    (hc : inst.call f txB = ok (.Err e)) (hfe : FinalError walks code e) :
    OldTxFirstAttempt walks code begin commit drops inst f self b (.Err e) ∧
    ¬ TxFirstAttempt walks code begin commit drops inst f self b (.Err e) := by
  refine ⟨Or.inr ⟨txB, hb, hw, Or.inl ⟨e, hc, hfe, rfl⟩⟩, ?_⟩
  rintro (⟨e', hb', -⟩ | ⟨tx, hb', hd, -⟩)
  · simp [hb] at hb'
  · simp only [hb, core.result.Result.Ok.injEq] at hb'
    subst hb'
    exact hne (conn_eq (hderef.symm.trans hd))

/-- A contract of the current form excludes a `begin` that returns a transaction on another
connection: given `KeystoreConn stock self.conn`, `begin self b = .Ok txB` with `txB` on
`connB ≠ self.conn` contradicts `WithTransactionAssumption`, for any function `wt`. -/
theorem assumption_excludes_foreign_transaction {T F : Type}
    (inst : core.ops.function.Fn F rusqlite.transaction.Transaction
      (core.result.Result (Bool × T) anyhow.Error))
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop)
    (stock : rusqlite.Connection → Prop) (root : anyhow.Error → ErrRoot)
    (wt : database.KeystoreDB → database.TransactionBehavior → F →
      Result ((core.result.Result T anyhow.Error) × database.KeystoreDB))
    (self : database.KeystoreDB) (b : database.TransactionBehavior) (f : F)
    (txB : rusqlite.transaction.Transaction) (connB : rusqlite.Connection)
    (hderef : rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref txB =
      ok connB) (hne : connB ≠ self.conn) (hb : begin self b = .Ok txB) :
    KeystoreConn stock self.conn →
      ¬ WithTransactionAssumption inst walks code begin commit drops dropsTx stock root wt :=
  fun hconn h =>
    hne (conn_eq (hderef.symm.trans ((h self b f hconn).1 txB hb)))

/-- The earlier contract is satisfiable by a model whose `begin` returns a transaction on another
connection: a function `wt` that returns the error of `begin`, and fails for a transaction,
satisfies `OldWithTransactionAssumption` for every `begin`. -/
theorem old_assumption_admits_any_begin {T F : Type}
    (inst : core.ops.function.Fn F rusqlite.transaction.Transaction
      (core.result.Result (Bool × T) anyhow.Error))
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop)
    (stock : rusqlite.Connection → Prop) (root : anyhow.Error → ErrRoot) :
    ∃ wt,
      OldWithTransactionAssumption inst walks code begin commit drops dropsTx stock root wt := by
  refine ⟨fun self b f => match begin self b with
    | .Err e => ok (.Err e, self)
    | .Ok tx => do let _ ← inst.call f tx; fail .panic, fun self b f _ => ?_⟩
  refine ⟨fun r0 h r self1 hwt => ?_, fun r self1 hwt => ?_,
    fun tx err hb _ _ hc => by simp [hb, hc]⟩
  · rcases h with ⟨e, hb, _, rfl⟩ | ⟨tx, hb, _⟩
    · simp only [hb, Result.ok.injEq, Prod.mk.injEq] at hwt
      obtain ⟨rfl, -⟩ := hwt
      exact ⟨fun x h => h, fun e h => ⟨e, h, rfl⟩⟩
    · simp [hb] at hwt
      cases hc : inst.call f tx <;> simp [hc] at hwt
  · cases hb : begin self b with
    | Err e =>
      simp only [hb, Result.ok.injEq, Prod.mk.injEq] at hwt
      obtain ⟨-, rfl⟩ := hwt
      exact ⟨rfl, rfl⟩
    | Ok tx =>
      simp only [hb] at hwt
      cases hc : inst.call f tx <;> simp [hc] at hwt

/-- A toy model of the earlier and the current check on `Nat`: the connection of `self` is `0`,
`begin` returns the transaction `1`, which dereferences to the connection `1 ≠ 0`. The earlier
form holds; the form with the connection check does not. -/
theorem toy_foreign_connection :
    ∃ (selfConn : Nat) (deref : Nat → Nat) (begin : Nat → Option Nat),
      (∃ tx, begin selfConn = some tx) ∧
      ¬ ∃ tx, begin selfConn = some tx ∧ deref tx = selfConn :=
  ⟨0, fun n => n, fun _ => some 1, ⟨1, rfl⟩, by rintro ⟨tx, h, hd⟩; cases h; cases hd⟩

section Contract
variable (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
  (begin : database.KeystoreDB → database.TransactionBehavior →
    core.result.Result rusqlite.transaction.Transaction anyhow.Error)
  (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
  (dropsTx : rusqlite.transaction.Transaction → Prop)
  (stock : rusqlite.Connection → Prop) (root : anyhow.Error → ErrRoot)
  (self : database.KeystoreDB) (txB : rusqlite.transaction.Transaction)
  (connB : rusqlite.Connection)
  (hderef : rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref txB =
    ok connB) (hne : connB ≠ self.conn)

include hderef hne

/-- `WithTransactionContract` excludes a transaction of another connection returned at the
transaction of `set_deleted_blob`. -/
theorem contract_excludes_foreign_set_deleted_blob
    (f : database.KeystoreDB.set_deleted_blob.closure)
    (hb : begin self (.Immediate (toStr "TX_set_deleted_blob")) = .Ok txB) :
    KeystoreConn stock self.conn →
      ¬ WithTransactionContract walks code begin commit drops dropsTx stock root :=
  fun hconn hwt => assumption_excludes_foreign_transaction _ walks code begin commit drops
    dropsTx stock root _ self _ f txB connB hderef hne hb hconn hwt.1

/-- The same for the transaction of `store_new_key`. -/
theorem contract_excludes_foreign_store_new_key
    (f : database.KeystoreDB.store_new_key.closure)
    (hb : begin self (.Immediate (toStr "TX_store_new_key")) = .Ok txB) :
    KeystoreConn stock self.conn →
      ¬ WithTransactionContract walks code begin commit drops dropsTx stock root :=
  fun hconn hwt => assumption_excludes_foreign_transaction _ walks code begin commit drops
    dropsTx stock root _ self _ f txB connB hderef hne hb hconn hwt.2.1

/-- The same for the transaction of `store_new_certificate`. -/
theorem contract_excludes_foreign_store_new_certificate
    (f : database.KeystoreDB.store_new_certificate.closure)
    (hb : begin self (.Immediate (toStr "TX_store_new_certificate")) = .Ok txB) :
    KeystoreConn stock self.conn →
      ¬ WithTransactionContract walks code begin commit drops dropsTx stock root :=
  fun hconn hwt => assumption_excludes_foreign_transaction _ walks code begin commit drops
    dropsTx stock root _ self _ f txB connB hderef hne hb hconn hwt.2.2.1

/-- The same for the transaction of `load_key_descriptor`. -/
theorem contract_excludes_foreign_load_key_descriptor
    (f : database.KeystoreDB.load_key_descriptor.closure)
    (hb : begin self .Deferred = .Ok txB) :
    KeystoreConn stock self.conn →
      ¬ WithTransactionContract walks code begin commit drops dropsTx stock root :=
  fun hconn hwt => assumption_excludes_foreign_transaction _ walks code begin commit drops
    dropsTx stock root _ self _ f txB connB hderef hne hb hconn hwt.2.2.2.1

/-- The same for the transaction of `unbind_key`, for any permission callback that captures
nothing. -/
theorem contract_excludes_foreign_unbind_key
    (inst : core.ops.function.Fn Unit
      (Keystore2Verify.Permission.KeyDesc × Option permission.KeyPermSet)
      (core.result.Result Unit anyhow.Error))
    (f : database.KeystoreDB.unbind_key.closure Unit)
    (hb : begin self (.Immediate (toStr "TX_unbind_key")) = .Ok txB) :
    KeystoreConn stock self.conn →
      ¬ WithTransactionContract walks code begin commit drops dropsTx stock root :=
  fun hconn hwt => assumption_excludes_foreign_transaction _ walks code begin commit drops
    dropsTx stock root _ self _ f txB connB hderef hne hb hconn (hwt.2.2.2.2 inst)

end Contract

/-- When `begin` returns a transaction `tx` on `self.conn` and the closure returns, the witness of
`transaction_assumptions_satisfiable` is a function `wt` that satisfies
`WithTransactionAssumption` and returns. -/
theorem witness_returns_on_own_connection {T F : Type}
    (inst : core.ops.function.Fn F rusqlite.transaction.Transaction
      (core.result.Result (Bool × T) anyhow.Error))
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop)
    (stock : rusqlite.Connection → Prop) (root : anyhow.Error → ErrRoot)
    (hbegin : ∀ self b tx, KeystoreConn stock self.conn → begin self b = .Ok tx →
      rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx =
        ok self.conn)
    (self : database.KeystoreDB) (b : database.TransactionBehavior) (f : F)
    (tx : rusqlite.transaction.Transaction) (r' : core.result.Result (Bool × T) anyhow.Error)
    (hb : begin self b = .Ok tx)
    (hd : rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx =
      ok self.conn)
    (hc : inst.call f tx = ok r') :
    ∃ wt, WithTransactionAssumption inst walks code begin commit drops dropsTx stock root wt ∧
      ∃ r self1, wt self b f = ok (r, self1) := by
  obtain ⟨-, wt, hwt, hret⟩ := WitnessC2.transaction_assumptions_satisfiable T F inst walks code
    begin commit drops dropsTx stock root hbegin
  exact ⟨wt, hwt, hret self b f (Or.inr ⟨tx, r', hb, hd, hc⟩)⟩

end Keystore2Verify.Tests.DatabaseKeystoreDb.TransactionConnection
