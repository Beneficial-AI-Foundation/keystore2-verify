/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.Database.DoGc

/-!
# Spec theorem for `keystore2::database::KeystoreDB::set_deleted_blob`

`set_deleted_blob` stores a blob and its metadata as a key blob of the key id `-1`, in an immediate
transaction, and asks for garbage collection so that the blob is deleted later.

`set_deleted_blob` runs an immediate transaction `TX_set_deleted_blob` whose closure stores the
blob and its metadata as a key blob of the key id `-1` (`UNASSIGNED_KEY_ID`) with
`set_blob_internal`, and asks for garbage collection. The spec theorem gives the outcome of the
closure; the outcome of the method is the separate statement `set_deleted_blob_transaction`.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeystoreDB.set_deleted_blob.closure.Insts
namespace CoreOpsFunctionFnTupleShared2TransactionResultPairBoolTupleError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb

/-- **Spec theorem for
`keystore2::database::{keystore2::database::KeystoreDB}::set_deleted_blob::{impl
core::ops::function::Fn<(&'_2 rusqlite::transaction::Transaction<'_3>,),
core::result::Result<(bool, ()), anyhow::Error>> for
keystore2::database::{keystore2::database::KeystoreDB}::set_deleted_blob::{closure}<'_0,
'_1>}::call`**

boundary(KeystoreDB::set_blob_internal): the statement pins the arguments of the call (the
transaction, the key id `UNASSIGNED_KEY_ID` (-1), the subcomponent `KEY_BLOB`, the blob and its
metadata) and its outcome. The stored row is SQLite state that the model does not represent.
conditional: if `set_blob_internal` returns `Ok ()`, the transaction closure returns
`Ok (true, ())`: the garbage collector is asked to run. If it returns an error `e`, the transaction
closure returns the same error. Hypotheses: `set_blob_internal` returns.
message text not specified (idealisation I6)
Intent: doc comment database.rs:1683-1686 (the blob is inserted so that the garbage collector
deletes it later) and the code database.rs:1690-1699 (`.need_gc()`).
Intent: the code database.rs:1690-1699 (`need_gc` keeps an error unchanged), so that
`with_transaction` rolls the transaction back. -/
@[step]
theorem call_spec (tx : rusqlite.transaction.Transaction)
    (blob : Slice Std.U8) (blob_metadata : database.BlobMetaData)
    (hset : database.KeystoreDB.set_blob_internal tx database.KeystoreDB.UNASSIGNED_KEY_ID
      database.SubComponentType.KEY_BLOB (some blob) (some blob_metadata) ⦃ fun _ => True ⦄) :
    call (blob, blob_metadata) tx ⦃ (result : core.result.Result (Bool × Unit) anyhow.Error) =>
      match result with
      | .Ok r =>
          database.KeystoreDB.set_blob_internal tx database.KeystoreDB.UNASSIGNED_KEY_ID
            database.SubComponentType.KEY_BLOB (some blob) (some blob_metadata) = ok (.Ok ()) ∧
          r = (true, ())
      | .Err e =>
          database.KeystoreDB.set_blob_internal tx database.KeystoreDB.UNASSIGNED_KEY_ID
            database.SubComponentType.KEY_BLOB (some blob) (some blob_metadata) =
            ok (.Err e) ⦄ := by
  unfold call
  step with Keystore2Verify.StepAdapters.spec_with_eq hset as ⟨r, hr⟩
  unfold core.result.ResultTError.Insts.Keystore2DatabaseDoGc.need_gc
    core.result.ResultTError.Insts.Keystore2DatabaseDoGc.do_gc
    core.result.Result.map
  cases r with
  | Ok u =>
    cases u
    dsimp only
    unfold
      database.DoGcResultTErrorT.do_gc.closure.Insts.CoreOpsFunctionFnOnceTupleTPairBoolT.call_once
    step*
  | Err e =>
    step*

end CoreOpsFunctionFnTupleShared2TransactionResultPairBoolTupleError
end keystore2.database.KeystoreDB.set_deleted_blob.closure.Insts

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.KeystoreDB.set_deleted_blob.closure.Insts renaming
  CoreOpsFunctionFnTupleShared2TransactionResultPairBoolTupleError → deletedBlobFn

/-- dropped effect: the rollback of the transaction when it is dropped after a closure error or a
failed commit; the model does not represent the drop (idealisation I1).
conditional: when the first attempt of `with_transaction` returns and is final with the result `r0`
(`TxFirstAttempt`) and the method returns `r1`, `r1` is `r0` with context messages added to an error
(`ContextOutcome`). The database returned keeps the `gc` and `perboot` of `self` (`DbFrame`); its
connection is SQLite state that the model does not represent. Hypotheses: `watch` returns, and so
does the drop of its watch point when the method returns (`WatchDropReturns drops w`); the contract
for `with_transaction`, and the connection of `self` is one of keystore2 (`KeystoreConn stock`); the
first attempt with the closure on (`blob`, `blob_metadata`), the immediate behaviour
`TX_set_deleted_blob` and the observations `begin`, `commit` (after the closure) and `drops` (the
drop of the watch point returns; `dropsTx`, the drop of the transaction, is not needed on this
path); the method returns `r1` (the contract for `with_transaction` is stated on its returning
path); `format` and `from_str_nonconst` do not panic. If this call to `with_transaction` returns
an error, its cause chain is stable and
terminates, and the outer String context preserves its root.
With the statements about the closure, `r0` is `Ok ()` exactly when the blob was stored and
committed.
Intent: doc comment database.rs:1683-1686; the struct database.rs:823-827 (no method assigns `gc`
or `perboot`). -/
theorem set_deleted_blob_transaction (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (blob : Slice Std.U8) (blob_metadata : database.BlobMetaData)
    (w : Option watchdog_rs.WatchPoint)
    (r0 : core.result.Result Unit anyhow.Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::set_deleted_blob") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (hfirst : TxFirstAttempt walks code begin commit drops deletedBlobFn
      (blob, blob_metadata) self
      (database.TransactionBehavior.Immediate (toStr "TX_set_deleted_blob")) r0)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Unit)
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction deletedBlobFn self
        (.Immediate (toStr "TX_set_deleted_blob")) (blob, blob_metadata) =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result Unit anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.set_deleted_blob self blob blob_metadata = ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1 := by
  have _ := hwdrop
  have hc := hwt.1 self (.Immediate (toStr "TX_set_deleted_blob")) (blob, blob_metadata) hconn
  obtain ⟨fmt, hf⟩ := hargs (toStr "keystore2/src/database.rs:1700")
  obtain ⟨message, hm⟩ := hfmt fmt
  unfold database.KeystoreDB.set_deleted_blob at hret
  simp only [hwatch, bind_ok] at hret
  cases ht : database.KeystoreDB.with_transaction deletedBlobFn self
      (.Immediate (toStr "TX_set_deleted_blob")) (blob, blob_metadata) with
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
open database.KeystoreDB.set_deleted_blob.closure.Insts renaming
  CoreOpsFunctionFnTupleShared2TransactionResultPairBoolTupleError → deletedBlobFn

/-- **Spec theorem for
`keystore2::database::{keystore2::database::KeystoreDB}::set_deleted_blob`**

boundary(KeystoreDB::with_transaction): `with_transaction` is left opaque by extraction, so the
`ContextOutcome` against the first-attempt result `r0` and `DbFrame` come from its contract
(`WithTransactionContract`), while `set_deleted_blob` proves the watchdog call, immediate
transaction `TX_set_deleted_blob` wiring with `(blob, blob_metadata)`, `ks_err!()` formatting, and
outer `anyhow::Context::context` root-cause preservation.
dropped effect: the rollback of the transaction when dropped after a closure error or failed
commit is not represented (idealisation I1).
message text not specified (idealisation I6).
conditional: when `watch` returns `w` (whose drop returns), `self.conn` is a keystore2 connection,
the first attempt of `with_transaction` is final with result `r0` (`TxFirstAttempt`), and
`with_transaction` returns a pair whose error (if any) has a walkable cause chain,
`set_deleted_blob` returns `(r1, self1)` where `r1` is `r0` with context messages added on errors
(`ContextOutcome root r0 r1`) and `self1` preserves `self.gc` and `self.perboot` (`DbFrame`).
Intent: database.rs:1683-1701 (inserts a deleted blob in immediate transaction
`TX_set_deleted_blob` for lazy GC and wraps errors with `ks_err!()` context) and
database.rs:823-827 (`KeystoreDB` methods do not assign `gc` or `perboot`). -/
@[step]
theorem set_deleted_blob_spec (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (blob : Slice Std.U8) (blob_metadata : database.BlobMetaData)
    (w : Option watchdog_rs.WatchPoint)
    (r0 : core.result.Result Unit anyhow.Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::set_deleted_blob") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (hfirst : TxFirstAttempt walks code begin commit drops deletedBlobFn
      (blob, blob_metadata) self
      (database.TransactionBehavior.Immediate (toStr "TX_set_deleted_blob")) r0)
    (htx : with_transaction deletedBlobFn self
      (.Immediate (toStr "TX_set_deleted_blob")) (blob, blob_metadata)
      ⦃ ((r : core.result.Result Unit anyhow.Error), (_db1 : database.KeystoreDB)) =>
        ∀ e, r = .Err e → walks e ⦄)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root Unit) :
    set_deleted_blob self blob blob_metadata ⦃
        ((r1 : core.result.Result Unit anyhow.Error), (self1 : database.KeystoreDB)) =>
      ContextOutcome root r0 r1 ∧ DbFrame self self1 ⦄ := by
  have _ := hwdrop
  unfold set_deleted_blob
  have hw_spec : watchdog_helper.watchdog.watch (toStr "KeystoreDB::set_deleted_blob")
      ⦃ fun _ => True ⦄ := Keystore2Verify.SpecStyle.spec_of_ok hwatch trivial
  step with hw_spec
  step with Keystore2Verify.StepAdapters.spec_with_eq htx as ⟨r, self1, hteq, hwalk⟩
  step*
  have hc := hwt.1 self (.Immediate (toStr "TX_set_deleted_blob")) (blob, blob_metadata) hconn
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
