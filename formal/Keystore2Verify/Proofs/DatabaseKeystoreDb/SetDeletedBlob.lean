import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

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

namespace keystore2.database.KeystoreDB.set_deleted_blob.closure.Insts.CoreOpsFunctionFnTupleShared2TransactionResultPairBoolTupleError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::set_deleted_blob::{impl core::ops::function::Fn<(&'_2 rusqlite::transaction::Transaction<'_3>,), core::result::Result<(bool, ()), anyhow::Error>> for keystore2::database::{keystore2::database::KeystoreDB}::set_deleted_blob::{closure}<'_0, '_1>}::call`**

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
  sorry

end keystore2.database.KeystoreDB.set_deleted_blob.closure.Insts.CoreOpsFunctionFnTupleShared2TransactionResultPairBoolTupleError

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
  sorry

end Keystore2Verify.DatabaseKeystoreDb
