/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Externals.Satisfiable

/-!
# Shared model of one transaction of `with_transaction`

The model of one first attempt of `KeystoreDB::with_transaction` that the satisfiability tests of
`store_new_key` and `store_new_certificate` share. It builds the observations `begin`, `commit`,
`drops` and the function `wt` over the predicates `WithTransactionAssumption`, `TxFirstAttempt`,
`KeystoreConn` and `DbFrame` themselves, from the witness `transaction_assumptions_satisfiable`.
`begin` starts the transaction `tx` only for the database `self` and the behaviour `b`, and
`tx` is on `self.conn`.
-/

namespace Keystore2Verify.Tests.DatabaseKeystoreDb.TransactionFixture
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)
open database.KeystoreDB.set_deleted_blob.closure.Insts renaming
  CoreOpsFunctionFnTupleShared2TransactionResultPairBoolTupleError → deletedBlobFn
open database.KeystoreDB.store_new_key.closure.Insts renaming
  CoreOpsFunctionFnTupleShared10TransactionResultPairBoolKeyIdGuardError → newKeyFn
open database.KeystoreDB.store_new_certificate.closure.Insts renaming
  CoreOpsFunctionFnTupleShared6TransactionResultPairBoolKeyIdGuardError → newCertFn
open database.KeystoreDB.unbind_key.closure.Insts renaming
  CoreOpsFunctionFnTupleShared4TransactionResultPairBoolTupleError → unbindFn
open database.KeystoreDB.load_key_descriptor.closure.Insts renaming
  CoreOpsFunctionFnTupleShared1TransactionResultPairBoolOptionKeyDescriptorError → descriptorFn

/-- Historical rejected-descriptor precondition of the store specifications. Independent of the
current production contracts. -/
def oldPre (key : KeyDesc) : Prop :=
  key.alias = none ∨ (key.domain ≠ 0#i32 ∧ key.domain ≠ 2#i32) ∨ key.blob ≠ none

/-- If the closure `f` returns `Ok (needGc, v)` on the transaction `tx` of `self.conn` and the
watch point and the notification of the collector return, then `WithTransactionAssumption` holds
at a function `wt` that returns `Ok v` and `self` on `(self, b, f)`, and `TxFirstAttempt` holds for
`Ok v`. The formatting and context assumptions hold too. `hnew` says that `self.conn` is a
connection that `KeystoreDB::new` opened (`KeystoreConn`). Every drop of a watch point returns
(`drops` holds of all). -/
theorem shared_tx_model_satisfiable {T F : Type}
    (inst : core.ops.function.Fn F rusqlite.transaction.Transaction
      (core.result.Result (Bool × T) anyhow.Error)) (f : F)
    (self : database.KeystoreDB) (b : database.TransactionBehavior)
    (tx : rusqlite.transaction.Transaction) (v : T) (needGc : Bool)
    (hnew : ∃ dir gc db, database.KeystoreDB.new dir gc = ok (.Ok db) ∧ db.conn = self.conn)
    (hderef : rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx =
      ok self.conn)
    (hwatch : TxWatchReturns (fun _ => True) b)
    (hgc : GcNotifyReturns self needGc)
    (hcall : inst.call f tx = ok (.Ok (needGc, v)))
    (e0 : anyhow.Error) (root : anyhow.Error → ErrRoot) :
    ∃ (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
      (begin : database.KeystoreDB → database.TransactionBehavior →
        core.result.Result rusqlite.transaction.Transaction anyhow.Error)
      (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
      (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
      (wt : database.KeystoreDB → database.TransactionBehavior → F →
        Result (core.result.Result T anyhow.Error × database.KeystoreDB))
      (fmtFn : core.fmt.Arguments → Result String)
      (fromStrFn : Str → Result core.fmt.Arguments)
      (ctxFn : core.result.Result T anyhow.Error → String →
        Result (core.result.Result T anyhow.Error)),
      WithTransactionAssumption inst walks code begin commit drops dropsTx stock root wt ∧
      KeystoreConn stock self.conn ∧
      TxFirstAttempt walks code begin commit drops inst f self b (.Ok v) ∧
      wt self b f = ok (.Ok v, self) ∧
      DbFrame self self ∧ (∀ w, WatchDropReturns drops w) ∧
      TotalAssumption fmtFn ∧ TotalAssumption fromStrFn ∧
      ExternalsMore.WalkedContextAssumption walks root root ctxFn := by
  classical
  let begin' : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error :=
    fun s b' => if s = self ∧ b' = b then .Ok tx else .Err e0
  let commit' : TxCommit := fun _ _ _ => .Ok ()
  have hbegin : ∀ s b' tx', KeystoreConn (fun _ => True) s.conn → begin' s b' = .Ok tx' →
      rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx' =
        ok s.conn := by
    intro s b' tx' _ hb
    by_cases h : s = self ∧ b' = b
    · obtain ⟨rfl, rfl⟩ := h
      simp only [begin', and_self, ↓reduceIte, core.result.Result.Ok.injEq] at hb
      subst hb; exact hderef
    · simp only [begin', h, ↓reduceIte, reduceCtorEq] at hb
  have hb : begin' self b = .Ok tx := by simp [begin']
  have hfirst : TxFirstAttempt (fun _ => True) (fun _ => .notSqlite) begin' commit'
      (fun _ => True) inst f self b (.Ok v) :=
    Or.inr ⟨tx, hb, hderef, hwatch, Or.inr ⟨needGc, v, hcall, Or.inr ⟨rfl, hgc, rfl⟩⟩⟩
  -- The first attempt that returns is `Ok v`, whatever result it is given.
  have huniq : ∀ r0, TxFirstAttempt (fun _ => True) (fun _ => .notSqlite) begin' commit'
      (fun _ => True) inst f self b r0 → r0 = .Ok v := by
    rintro r0 (⟨e, he, -⟩ | ⟨tx', hb', -, -, ⟨e, hc, -⟩ | ⟨g, v', hc, ⟨e, hcm, -⟩ | ⟨-, -, rfl⟩⟩⟩)
    · rw [hb] at he; cases he
    · rw [hb] at hb'; cases hb'; simp [hcall] at hc
    · rw [hb] at hb'; cases hb'; cases hcm
    · rw [hb] at hb'; cases hb'; simp only [hcall, Result.ok.injEq,
        core.result.Result.Ok.injEq, Prod.mk.injEq] at hc
      rw [← hc.2]
  obtain ⟨-, wt0, hwt0, -⟩ := WitnessC2.transaction_assumptions_satisfiable T F inst
    (fun _ => True) (fun _ => .notSqlite) begin' commit' (fun _ => True) (fun _ => True)
    (fun _ => True) root hbegin
  refine ⟨fun _ => True, fun _ => .notSqlite, begin', commit', fun _ => True, fun _ => True,
    fun _ => True,
    fun s b' g => if s = self ∧ b' = b ∧ g = f then ok (.Ok v, self) else wt0 s b' g,
    fun _ => ok "fmt", fun _ => ok (), fun r _ => ok r, ?_, ⟨trivial, hnew⟩, hfirst, by simp,
    ⟨rfl, rfl⟩, fun _ _ _ => trivial, fun _ => ⟨"fmt", rfl⟩, fun _ => ⟨(), rfl⟩,
    ⟨fun _ _ _ => rfl, fun e _ _ => ⟨e, rfl, rfl⟩⟩⟩
  intro s b' g hconn
  by_cases hs : s = self ∧ b' = b ∧ g = f
  · obtain ⟨rfl, rfl, rfl⟩ := hs
    simp only [and_self, ↓reduceIte]
    refine ⟨fun tx' hb' => hbegin _ _ tx' hconn hb', fun r0 h r self1 hwt => ?_,
      fun r self1 hwt => ?_, fun tx' err hb' _ _ hc => ?_⟩
    · obtain rfl := huniq r0 h
      simp only [Result.ok.injEq, Prod.mk.injEq] at hwt
      obtain ⟨rfl, -⟩ := hwt
      exact ⟨fun _ h => h, fun e h => by cases h⟩
    · simp only [Result.ok.injEq, Prod.mk.injEq] at hwt
      obtain ⟨-, rfl⟩ := hwt
      exact ⟨rfl, rfl⟩
    · rw [hb] at hb'; cases hb'; rw [hcall] at hc; exact absurd hc (by simp)
  · simp only [hs, ↓reduceIte]
    exact hwt0 s b' g hconn

/-- The permission callback of `unbind_key`, which captures nothing. -/
abbrev UnbindInst :=
  core.ops.function.Fn Unit (KeyDesc × Option permission.KeyPermSet)
    (core.result.Result Unit anyhow.Error)

/-- The functions that `WithTransactionContract` ranges over at `unbind_key`. -/
abbrev UnbindWt : Type :=
  UnbindInst → database.KeystoreDB → database.TransactionBehavior →
    database.KeystoreDB.unbind_key.closure Unit →
    Result (core.result.Result Unit anyhow.Error × database.KeystoreDB)

/-- `WithTransactionAssumption` is satisfiable at each of the five closure instances of
`WithTransactionContract` on one shared set of observations `walks`, `code`, `begin`, `commit`,
`drops`, `dropsTx`, `stock`, `root`, given the connection-identity clause `hbegin` of `begin`. -/
theorem five_instance_tx_assumptions_satisfiable
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (root : anyhow.Error → ErrRoot)
    (hbegin : ∀ self b tx, KeystoreConn stock self.conn → begin self b = .Ok tx →
      rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx =
        ok self.conn) :
    ∃ wtDel wtKey wtCert wtDesc, ∃ wtUnbind : UnbindWt,
      WithTransactionAssumption deletedBlobFn walks code begin commit drops dropsTx stock root
        wtDel ∧
      WithTransactionAssumption newKeyFn walks code begin commit drops dropsTx stock root wtKey ∧
      WithTransactionAssumption newCertFn walks code begin commit drops dropsTx stock root
        wtCert ∧
      WithTransactionAssumption descriptorFn walks code begin commit drops dropsTx stock root
        wtDesc ∧
      ∀ uinst, WithTransactionAssumption (unbindFn uinst) walks code begin commit drops dropsTx
        stock root (wtUnbind uinst) := by
  have h := fun {T F : Type} (inst : core.ops.function.Fn F rusqlite.transaction.Transaction
      (core.result.Result (Bool × T) anyhow.Error)) =>
    (WitnessC2.transaction_assumptions_satisfiable T F inst walks code begin commit drops dropsTx
      stock root hbegin).2.imp fun _ h => h.1
  have hU := fun uinst : UnbindInst => h (unbindFn uinst)
  choose wtUnbind hUnbind using hU
  obtain ⟨wtDel, hDel⟩ := h deletedBlobFn
  obtain ⟨wtKey, hKey⟩ := h newKeyFn
  obtain ⟨wtCert, hCert⟩ := h newCertFn
  obtain ⟨wtDesc, hDesc⟩ := h descriptorFn
  exact ⟨wtDel, wtKey, wtCert, wtDesc, wtUnbind, hDel, hKey, hCert, hDesc, hUnbind⟩

/-- If `with_transaction` equals the five functions at the five closure instances, then
`WithTransactionContract` holds, once `WithTransactionAssumption` holds at those functions. -/
theorem with_transaction_contract_of_eq
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (root : anyhow.Error → ErrRoot)
    (wtDel wtKey wtCert wtDesc) (wtUnbind : UnbindWt)
    (hDel : WithTransactionAssumption deletedBlobFn walks code begin commit drops dropsTx stock
      root wtDel)
    (hKey : WithTransactionAssumption newKeyFn walks code begin commit drops dropsTx stock root
      wtKey)
    (hCert : WithTransactionAssumption newCertFn walks code begin commit drops dropsTx stock root
      wtCert)
    (hDesc : WithTransactionAssumption descriptorFn walks code begin commit drops dropsTx stock
      root wtDesc)
    (hUnbind : ∀ uinst : UnbindInst,
      WithTransactionAssumption (unbindFn uinst) walks code begin commit drops dropsTx stock root
        (wtUnbind uinst))
    (eDel : database.KeystoreDB.with_transaction deletedBlobFn = wtDel)
    (eKey : database.KeystoreDB.with_transaction newKeyFn = wtKey)
    (eCert : database.KeystoreDB.with_transaction newCertFn = wtCert)
    (eDesc : database.KeystoreDB.with_transaction descriptorFn = wtDesc)
    (eUnbind : ∀ uinst : UnbindInst,
      database.KeystoreDB.with_transaction (unbindFn uinst) = wtUnbind uinst) :
    WithTransactionContract walks code begin commit drops dropsTx stock root := by
  refine ⟨?_, ?_, ?_, ?_, fun uinst => ?_⟩
  · rw [eDel]; exact hDel
  · rw [eKey]; exact hKey
  · rw [eCert]; exact hCert
  · rw [eDesc]; exact hDesc
  · rw [eUnbind]; exact hUnbind uinst

end Keystore2Verify.Tests.DatabaseKeystoreDb.TransactionFixture
