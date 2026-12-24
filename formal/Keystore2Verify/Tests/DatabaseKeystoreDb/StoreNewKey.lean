/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.DatabaseKeystoreDb.StoreNewKey
import Keystore2Verify.Tests.DatabaseKeystoreDb.TransactionFixture

/-!
# Regression tests for `KeystoreDB::store_new_key_spec`

Tests directly exercising the exported `store_new_key_spec` on an accepted `APP` key
descriptor (`alias = some "demo"`, `domain = 0#i32`, `blob = none`) that the previous
specification excluded through its rejected-descriptor guard, together with a witness of the
context, formatting, transaction, and frame predicates on the closure of `store_new_key`.
-/

namespace Keystore2Verify.Tests.DatabaseKeystoreDb.StoreNewKey
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
  renaming INVALID_ARGUMENT → invalidArgument
open database.KeystoreDB.store_new_key.closure.Insts renaming
  CoreOpsFunctionFnTupleShared10TransactionResultPairBoolKeyIdGuardError → newKeyFn
open database.KeystoreDB.store_new_certificate.closure.Insts renaming
  CoreOpsFunctionFnTupleShared6TransactionResultPairBoolKeyIdGuardError → newCertFn
open database.KeystoreDB.set_deleted_blob.closure.Insts renaming
  CoreOpsFunctionFnTupleShared2TransactionResultPairBoolTupleError → deletedBlobFn
open database.KeystoreDB.unbind_key.closure.Insts renaming
  CoreOpsFunctionFnTupleShared4TransactionResultPairBoolTupleError → unbindFn
open database.KeystoreDB.load_key_descriptor.closure.Insts renaming
  CoreOpsFunctionFnTupleShared1TransactionResultPairBoolOptionKeyDescriptorError → descriptorFn

/-- Accepted `APP` descriptor with an alias and no raw blob. -/
private def acceptedAppDescriptor : KeyDesc :=
  { domain := 0#i32, nspace := 42#i64, «alias» := some "demo", blob := none }

/-- Against the old specification: an accepted `APP` descriptor violates the
rejected-descriptor precondition `oldPre`. -/
theorem store_new_key_accepted_descriptor_old_gap :
    ¬ TransactionFixture.oldPre acceptedAppDescriptor := by
  rintro (h | h | h)
  · cases h
  · exact h.1 rfl
  · exact h rfl

/-- Direct application of `store_new_key_spec` on `acceptedAppDescriptor`: under the
transaction contract and first-attempt premises, `store_new_key` returns a result
obeying `ContextOutcome root r0 res ∧ DbFrame self db1`. -/
theorem store_new_key_accepted_descriptor_from_spec
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop)
    (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB)
    (keyType : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blobInfo : database.BlobInfo) (certInfo : database.CertificateInfo)
    (metadata : database.KeyMetaData) (kmUuid : database.Uuid)
    (hdistinct : StoreNewKeyDistinctSupersededBlob blobInfo)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (hwdrop : WatchDropReturns drops w)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (r0 : core.result.Result database.KeyIdGuard anyhow.Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hconn : KeystoreConn stock self.conn)
    (hfirst : TxFirstAttempt walks code begin commit drops newKeyFn
      (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
        blobInfo, certInfo, params, metadata, "demo")
      self (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")) r0)
    (hwalk : database.KeystoreDB.with_transaction newKeyFn self
      (.Immediate (toStr "TX_store_new_key"))
      (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
        blobInfo, certInfo, params, metadata, "demo")
      ⦃ ((r : core.result.Result database.KeyIdGuard anyhow.Error),
        (_db1 : database.KeystoreDB)) => ∀ e, r = .Err e → walks e ⦄)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard) :
    database.KeystoreDB.store_new_key self acceptedAppDescriptor keyType params blobInfo certInfo
      metadata kmUuid ⦃ fun (res, db1) => ContextOutcome root r0 res ∧ DbFrame self db1 ⦄ := by
  have hspec := database.KeystoreDB.store_new_key_spec root self acceptedAppDescriptor
    keyType params blobInfo certInfo metadata kmUuid w hwatch drops hwdrop hfmt hargs
    (fun h => (store_new_key_accepted_descriptor_old_gap h).elim)
    (fun _ _ _ _ => hdistinct)
    (fun a ha _ _ _ => by
      cases ha
      exact ⟨walks, code, begin, commit, dropsTx, stock, r0, hwt, hconn, hfirst, hwalk, hctx⟩)
  refine WP.spec_mono hspec ?_
  rintro ⟨res, db1⟩ hpost
  exact hpost.2 "demo" rfl (Or.inl rfl) rfl walks code begin commit dropsTx stock r0
    hwt hconn hfirst
    (fun e db' heq => by
      obtain ⟨y, hy, hwy⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hwalk
      rw [heq] at hy
      cases Result.ok_injective hy
      exact hwy e rfl)
    hctx

/-- Against the old specification: a constant-reject stub returning
`Err INVALID_ARGUMENT` satisfies the old postcondition on every input meeting
`oldPre`, while never returning `Ok` on an accepted descriptor. -/
theorem store_new_key_caller_ok_old_weak :
    (∀ (self : Unit) (key : KeyDesc), TransactionFixture.oldPre key →
      (ok (.Err (ErrRoot.ks (error.Error.Rc invalidArgument)), self) :
        Result (core.result.Result database.KeyIdGuard ErrRoot × Unit)) ⦃
          fun (res, db1) => db1 = self ∧
            match res with
            | .Ok _ => False
            | .Err e => e = ErrRoot.ks (error.Error.Rc invalidArgument) ⦄) ∧
    (∀ (g : database.KeyIdGuard),
      (ok (.Err (ErrRoot.ks (error.Error.Rc invalidArgument)), ()) :
        Result (core.result.Result database.KeyIdGuard ErrRoot × Unit)) ≠ ok (.Ok g, ())) := by
  refine ⟨fun _ _ _ => (WP.spec_ok _).2 ⟨rfl, rfl⟩, fun g h => ?_⟩
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  cases h.1

/-- Direct application of `store_new_key_spec`: when the first transaction attempt on an
accepted descriptor succeeds with `Ok g`, `store_new_key` returns `Ok g` and preserves
`DbFrame`. -/
theorem store_new_key_caller_ok_from_spec
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop)
    (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key : KeyDesc) (a : String)
    (keyType : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blobInfo : database.BlobInfo) (certInfo : database.CertificateInfo)
    (metadata : database.KeyMetaData) (kmUuid : database.Uuid)
    (hdistinct : StoreNewKeyDistinctSupersededBlob blobInfo)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (hwdrop : WatchDropReturns drops w)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (g : database.KeyIdGuard)
    (ha : key.alias = some a) (hd : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hb : key.blob = none)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hconn : KeystoreConn stock self.conn)
    (hfirst : TxFirstAttempt walks code begin commit drops newKeyFn
      (key.domain, key.nspace, keyType, kmUuid, blobInfo, certInfo, params, metadata, a)
      self (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")) (.Ok g))
    (hwalk : database.KeystoreDB.with_transaction newKeyFn self
      (.Immediate (toStr "TX_store_new_key"))
      (key.domain, key.nspace, keyType, kmUuid, blobInfo, certInfo, params, metadata, a)
      ⦃ ((r : core.result.Result database.KeyIdGuard anyhow.Error),
        (_db1 : database.KeystoreDB)) => ∀ e, r = .Err e → walks e ⦄)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard) :
    database.KeystoreDB.store_new_key self key keyType params blobInfo certInfo metadata kmUuid ⦃
      fun (res, db1) => res = .Ok g ∧ DbFrame self db1 ⦄ := by
  have hnotRej : ¬ TransactionFixture.oldPre key := by
    rintro (h | h | h)
    · rw [ha] at h; cases h
    · rcases hd with h0 | h2
      · exact h.1 h0
      · exact h.2 h2
    · exact h hb
  have hspec := database.KeystoreDB.store_new_key_spec root self key keyType params blobInfo
    certInfo metadata kmUuid w hwatch drops hwdrop hfmt hargs (fun h => (hnotRej h).elim)
    (fun _ _ _ _ => hdistinct)
    (fun a' ha' _ _ _ => by
      rw [ha] at ha'; cases ha'
      exact ⟨walks, code, begin, commit, dropsTx, stock, .Ok g, hwt, hconn, hfirst, hwalk, hctx⟩)
  refine WP.spec_mono hspec ?_
  rintro ⟨res, db1⟩ hpost
  have ⟨hco, hdb⟩ := hpost.2 a ha hd hb walks code begin commit dropsTx stock (.Ok g)
    hwt hconn hfirst
    (fun e db' heq => by
      obtain ⟨y, hy, hwy⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hwalk
      rw [heq] at hy
      cases Result.ok_injective hy
      exact hwy e rfl)
    hctx
  exact ⟨hco.1 g rfl, hdb⟩

/-- The transaction, frame, context and formatting premises of `store_new_key_spec` are jointly
satisfiable on an accepted descriptor. The witness is built on the closure `newKeyFn` itself: its
helper calls return `Ok` (`StoreNewKeyClosureOkGuard`), so `newKeyFn.call_spec` gives the call
`Ok (b || superseded, g)`, and the shared model of `with_transaction` then gives
`WithTransactionAssumption`, `KeystoreConn`, `TxFirstAttempt` and the returned `Ok g` on that
same input, with the collector absent (`self.gc = none`). -/
theorem store_new_key_premises_satisfiable
    (root : anyhow.Error → ErrRoot) (e0 : anyhow.Error) (self : database.KeystoreDB)
    (hnew : ∃ dir gc db, database.KeystoreDB.new dir gc = ok (.Ok db) ∧ db.conn = self.conn)
    (hgc : self.gc = none) (tx : rusqlite.transaction.Transaction)
    (hderef : rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx =
      ok self.conn)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (wTx : Option watchdog_rs.WatchPoint)
    (hwatchTx : watchdog_helper.watchdog.watch (toStr "TX_store_new_key") = ok wTx)
    (keyType : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blobInfo : database.BlobInfo) (certInfo : database.CertificateInfo)
    (metadata : database.KeyMetaData) (kmUuid : database.Uuid)
    (g : database.KeyIdGuard) (sa : Str) (b : Bool)
    (updated : rusqlite.transaction.Transaction → database.KeyIdGuard → Str → Std.I32 →
      Std.I64 → database.KeyType → Nat)
    (hok : StoreNewKeyClosureOkGuard tx acceptedAppDescriptor.domain acceptedAppDescriptor.nspace
      keyType kmUuid blobInfo certInfo params metadata "demo" g sa b updated) :
    ∃ (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
      (begin : database.KeystoreDB → database.TransactionBehavior →
        core.result.Result rusqlite.transaction.Transaction anyhow.Error)
      (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
      (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
      (wt : database.KeystoreDB → database.TransactionBehavior →
        database.KeystoreDB.store_new_key.closure →
        Result (core.result.Result database.KeyIdGuard anyhow.Error × database.KeystoreDB))
      (fmtFn : core.fmt.Arguments → Result String)
      (fromStrFn : Str → Result core.fmt.Arguments)
      (ctxFn : core.result.Result database.KeyIdGuard anyhow.Error → String →
        Result (core.result.Result database.KeyIdGuard anyhow.Error)),
      WithTransactionAssumption newKeyFn walks code begin commit drops dropsTx stock root wt ∧
      KeystoreConn stock self.conn ∧
      TxFirstAttempt walks code begin commit drops newKeyFn
        (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid, blobInfo,
          certInfo, params, metadata, "demo")
        self (.Immediate (toStr "TX_store_new_key")) (.Ok g) ∧
      wt self (.Immediate (toStr "TX_store_new_key"))
        (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid, blobInfo,
          certInfo, params, metadata, "demo") = ok (.Ok g, self) ∧
      DbFrame self self ∧
      watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w ∧
      WatchDropReturns drops w ∧
      TotalAssumption fmtFn ∧ TotalAssumption fromStrFn ∧
      ExternalsMore.WalkedContextAssumption walks root root ctxFn := by
  have hcall : newKeyFn.call (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace,
      keyType, kmUuid, blobInfo, certInfo, params, metadata, "demo") tx =
      ok (.Ok (b || blobInfo.superseded_blob.isSome, g)) := by
    obtain ⟨r, hr, hpost⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (newKeyFn.call_spec tx acceptedAppDescriptor.domain acceptedAppDescriptor.nspace keyType
        kmUuid blobInfo certInfo params metadata "demo"
        (Or.inl ⟨g, sa, b, updated, hok⟩))
    rw [(hpost.1 g sa b updated hok).1] at hr
    exact hr
  obtain ⟨walks, code, begin, commit, drops, dropsTx, stock, wt, fmtFn, fromStrFn, ctxFn,
    hwt, hconn, hfirst, hret, hframe, hdrop, hfmt, hfrom, hctx⟩ :=
    TransactionFixture.shared_tx_model_satisfiable newKeyFn
      (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid, blobInfo,
        certInfo, params, metadata, "demo")
      self (.Immediate (toStr "TX_store_new_key")) tx g (b || blobInfo.superseded_blob.isSome)
      hnew hderef (fun _ hn => by cases hn; exact ⟨wTx, hwatchTx, fun _ _ => trivial⟩)
      (fun _ a ha => by rw [hgc] at ha; cases ha) hcall e0 root
  exact ⟨walks, code, begin, commit, drops, dropsTx, stock, wt, fmtFn, fromStrFn, ctxFn,
    hwt, hconn, hfirst, hret, hframe, hwatch, hdrop w, hfmt, hfrom, hctx⟩

/-- Blob information whose superseded blob is the key blob with its metadata: the case that
`store_new_key_spec` excludes (`StoreNewKeyDistinctSupersededBlob`). -/
private def identicalSupersededBlobInfo (b : Slice Std.U8) (md : database.BlobMetaData) :
    database.BlobInfo :=
  { blob := b, metadata := md, superseded_blob := some (b, md) }

/-- The accepted descriptor with identical superseded blob information is outside the proved
accepted branch of `store_new_key_spec`: its premise `hdistinct` fails there. -/
theorem store_new_key_identical_superseded_outside_domain (b : Slice Std.U8)
    (md : database.BlobMetaData) :
    ¬ (∀ a, acceptedAppDescriptor.alias = some a →
      (acceptedAppDescriptor.domain = 0#i32 ∨ acceptedAppDescriptor.domain = 2#i32) →
      acceptedAppDescriptor.blob = none →
      StoreNewKeyDistinctSupersededBlob (identicalSupersededBlobInfo b md)) := by
  intro h
  exact h "demo" rfl (Or.inl rfl) rfl rfl

/-- With identical superseded blob information the closure case "the first write succeeds and the
second fails" is empty in every model of the translation: both writes are one Lean term, whose
outcome cannot be `Ok ()` and `Err e` at once. -/
theorem store_new_key_identical_superseded_key_blob_err_guard_false
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (b : Slice Std.U8) (md : database.BlobMetaData)
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop) (g : database.KeyIdGuard)
    (e : anyhow.Error) (dropsGuard : database.KeyIdGuard → Prop) :
    ¬ StoreNewKeyClosureKeyBlobErrGuard tx d ns kt u (identicalSupersededBlobInfo b md)
      root walks g e dropsGuard := by
  rintro ⟨-, -, hsup, herr, -⟩
  have h1 := hsup b md rfl
  have herr' : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
      (some b) (some md) = ok (.Err e) := herr
  rw [h1] at herr'
  simp only [Result.ok.injEq, reduceCtorEq] at herr'

/-- The immediate transaction that `store_new_key` runs. -/
private abbrev txNewKey : database.TransactionBehavior :=
  database.TransactionBehavior.Immediate (toStr "TX_store_new_key")

/-- The premises of `store_new_key_same_superseded_blob` (its error arm) are jointly satisfiable on
the accepted descriptor with identical superseded blob information, conditional on the outcomes of
the opaque callees (the connection and the begin of the transaction, the two watch points, the
key entry creation and the one write term returning `Err e`). The closure `newKeyFn` gives the
error: `newKeyFn.call_spec`, applied to `StoreNewKeyClosureSupersededErrGuard`, gives an `Err e1`
with the root cause of `e`, and the model of `with_transaction` built from
`WitnessC2.transaction_assumptions_satisfiable` returns it on that input as its first attempt. -/
theorem store_new_key_same_superseded_blob_premises_satisfiable
    (root : anyhow.Error → ErrRoot) (e0 : anyhow.Error) (self : database.KeystoreDB)
    (hnew : ∃ dir gc db, database.KeystoreDB.new dir gc = ok (.Ok db) ∧ db.conn = self.conn)
    (tx : rusqlite.transaction.Transaction)
    (hderef : rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx =
      ok self.conn)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (wTx : Option watchdog_rs.WatchPoint)
    (hwatchTx : watchdog_helper.watchdog.watch (toStr "TX_store_new_key") = ok wTx)
    (keyType : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (certInfo : database.CertificateInfo) (metadata : database.KeyMetaData)
    (kmUuid : database.Uuid) (b : Slice Std.U8) (md : database.BlobMetaData)
    (g : database.KeyIdGuard) (e : anyhow.Error) (dropsGuard : database.KeyIdGuard → Prop)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx acceptedAppDescriptor.domain
      acceptedAppDescriptor.nspace keyType kmUuid = ok (.Ok g))
    (hdg : dropsGuard g)
    (hwrite : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
      (some b) (some md) = ok (.Err e))
    (hctxG : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (hctxU : ExternalsMore.AnyWalkedStrCtxSpec (fun _ => True) root Unit) :
    ∃ (e1 : anyhow.Error)
      (begin : database.KeystoreDB → database.TransactionBehavior →
        core.result.Result rusqlite.transaction.Transaction anyhow.Error)
      (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
      (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
      (wt : database.KeystoreDB → database.TransactionBehavior →
        database.KeystoreDB.store_new_key.closure →
        Result (core.result.Result database.KeyIdGuard anyhow.Error × database.KeystoreDB))
      (fmtFn : core.fmt.Arguments → Result String)
      (fromStrFn : Str → Result core.fmt.Arguments)
      (ctxFn : core.result.Result database.KeyIdGuard anyhow.Error → String →
        Result (core.result.Result database.KeyIdGuard anyhow.Error)),
      newKeyFn.call (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
        identicalSupersededBlobInfo b md, certInfo, params, metadata, "demo") tx =
        ok (.Err e1) ∧ root e1 = root e ∧
      WithTransactionAssumption newKeyFn (fun _ => True) (fun _ => .notSqlite) begin commit
        drops dropsTx stock root wt ∧
      KeystoreConn stock self.conn ∧
      begin self (.Immediate (toStr "TX_store_new_key")) = .Ok tx ∧
      TxWatchReturns drops (.Immediate (toStr "TX_store_new_key")) ∧
      TxFirstAttempt (fun _ => True) (fun _ => .notSqlite) begin commit drops newKeyFn
        (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
          identicalSupersededBlobInfo b md, certInfo, params, metadata, "demo")
        self (.Immediate (toStr "TX_store_new_key")) (.Err e1) ∧
      wt self (.Immediate (toStr "TX_store_new_key"))
        (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
          identicalSupersededBlobInfo b md, certInfo, params, metadata, "demo") =
        ok (.Err e1, self) ∧
      DbFrame self self ∧
      FinalError (fun _ => True) (fun _ => .notSqlite) e ∧
      (∀ e1', newKeyFn.call (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType,
        kmUuid, identicalSupersededBlobInfo b md, certInfo, params, metadata, "demo") tx =
        ok (.Err e1') → FinalError (fun _ => True) (fun _ => .notSqlite) e1') ∧
      watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w ∧
      WatchDropReturns drops w ∧
      TotalAssumption fmtFn ∧ TotalAssumption fromStrFn ∧
      ExternalsMore.WalkedContextAssumption (fun _ => True) root root ctxFn := by
  classical
  have hguard : StoreNewKeyClosureSupersededErrGuard tx acceptedAppDescriptor.domain
      acceptedAppDescriptor.nspace keyType kmUuid (identicalSupersededBlobInfo b md) root
      (fun _ => True) g b md e dropsGuard := ⟨hcreate, hdg, rfl, hwrite, hctxG, hctxU, trivial⟩
  obtain ⟨r, hr, hpost⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
    (newKeyFn.call_spec tx acceptedAppDescriptor.domain acceptedAppDescriptor.nspace keyType
      kmUuid (identicalSupersededBlobInfo b md) certInfo params metadata "demo"
      (Or.inr (Or.inr (Or.inl ⟨root, fun _ => True, g, b, md, e, dropsGuard, hguard⟩))))
  obtain ⟨e1, rfl, hroot⟩ := hpost.2.2.1 root (fun _ => True) g b md e dropsGuard hguard
  let begin' : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error :=
    fun s b' => if s = self ∧ b' = txNewKey then .Ok tx else .Err e0
  let commit' : TxCommit := fun _ _ _ => .Ok ()
  have hbegin : ∀ s b' tx', KeystoreConn (fun _ => True) s.conn → begin' s b' = .Ok tx' →
      rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx' =
        ok s.conn := by
    intro s b' tx' _ hb
    by_cases h : s = self ∧ b' = txNewKey
    · obtain ⟨rfl, rfl⟩ := h
      simp only [begin', and_self, ↓reduceIte, core.result.Result.Ok.injEq] at hb
      subst hb; exact hderef
    · simp only [begin', h, ↓reduceIte, reduceCtorEq] at hb
  have hb : begin' self txNewKey = .Ok tx := by simp [begin']
  have hwTx : TxWatchReturns (fun _ => True) txNewKey :=
    fun _ hn => by cases hn; exact ⟨wTx, hwatchTx, fun _ _ => trivial⟩
  have hfinal : FinalError (fun _ => True) (fun _ => .notSqlite) e :=
    ⟨trivial, rfl⟩
  have hfirst : TxFirstAttempt (fun _ => True) (fun _ => .notSqlite) begin' commit'
      (fun _ => True) newKeyFn
      (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
        identicalSupersededBlobInfo b md, certInfo, params, metadata, "demo")
      self txNewKey (.Err e1) :=
    Or.inr ⟨tx, hb, hderef, hwTx, Or.inl ⟨e1, hr, ⟨trivial, rfl⟩, rfl⟩⟩
  -- The first attempt that returns is `Err e1`, whatever result it is given.
  have huniq : ∀ r0, TxFirstAttempt (fun _ => True) (fun _ => .notSqlite) begin' commit'
      (fun _ => True) newKeyFn
      (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
        identicalSupersededBlobInfo b md, certInfo, params, metadata, "demo")
      self txNewKey r0 → r0 = .Err e1 := by
    rintro r0 (⟨e', he, -⟩ | ⟨tx', hb', -, -, ⟨e', hc, -, rfl⟩ | ⟨g', v', hc, -⟩⟩)
    · rw [hb] at he; cases he
    · rw [hb] at hb'; cases hb'
      simp only [hr, Result.ok.injEq, core.result.Result.Err.injEq] at hc
      rw [hc]
    · rw [hb] at hb'; cases hb'
      simp only [hr, Result.ok.injEq, reduceCtorEq] at hc
  obtain ⟨-, wt0, hwt0, -⟩ := WitnessC2.transaction_assumptions_satisfiable
    database.KeyIdGuard database.KeystoreDB.store_new_key.closure newKeyFn
    (fun _ => True) (fun _ => .notSqlite) begin' commit' (fun _ => True) (fun _ => True)
    (fun _ => True) root hbegin
  refine ⟨e1, begin', commit', fun _ => True, fun _ => True, fun _ => True,
    fun s b' g' => if s = self ∧ b' = txNewKey ∧
      g' = (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
        identicalSupersededBlobInfo b md, certInfo, params, metadata, "demo")
      then ok (.Err e1, self) else wt0 s b' g',
    fun _ => ok "fmt", fun _ => ok (), fun r _ => ok r, hr, hroot, ?_, ⟨trivial, hnew⟩, hb,
    hwTx, hfirst, by beta_reduce; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl⟩),
    ⟨rfl, rfl⟩, hfinal, ?_, hwatch, fun _ _ => trivial,
    fun _ => ⟨"fmt", rfl⟩, fun _ => ⟨(), rfl⟩,
    ⟨fun _ _ _ => rfl, fun e _ _ => ⟨e, rfl, rfl⟩⟩⟩
  · intro s b' g' hconn
    by_cases hs : s = self ∧ b' = txNewKey ∧
      g' = (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
        identicalSupersededBlobInfo b md, certInfo, params, metadata, "demo")
    · beta_reduce
      rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
      obtain ⟨rfl, rfl, rfl⟩ := hs
      refine ⟨fun tx' hb' => hbegin _ _ tx' hconn hb', fun r0 h r self1 hwt => ?_,
        fun r self1 hwt => ?_, fun tx' err hb' _ _ hc => ?_⟩
      · obtain rfl := huniq r0 h
        simp only [Result.ok.injEq, Prod.mk.injEq] at hwt
        obtain ⟨rfl, -⟩ := hwt
        exact ⟨(fun _ h => by cases h), fun e' h => by cases h; exact ⟨e1, rfl, rfl⟩⟩
      · simp only [Result.ok.injEq, Prod.mk.injEq] at hwt
        obtain ⟨-, rfl⟩ := hwt
        exact ⟨rfl, rfl⟩
      · rw [hb] at hb'; cases hb'; exact absurd (hr.symm.trans hc) (by simp)
    · simp only [hs, ↓reduceIte]
      exact hwt0 s b' g' hconn
  · intro e1' h1
    rw [hr] at h1
    simp only [Result.ok.injEq, core.result.Result.Err.injEq] at h1
    subst h1
    exact ⟨trivial, rfl⟩

/-- On the accepted descriptor with identical superseded blob information, the statement does not
exclude an `Ok` return when the one write term returns `Ok ()` and the other steps succeed: the
premise of the error arm that the write term returns `Err e` cannot hold with the `Ok` guard
(`StoreNewKeyClosureOkGuard`), and the `Ok` arm of `store_new_key_same_superseded_blob` gives the
return `Ok g` with the frame of the database. -/
theorem store_new_key_same_superseded_blob_ok_not_excluded
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (keyType : database.KeyType)
    (params : Slice key_parameter.KeyParameter) (b : Slice Std.U8) (md : database.BlobMetaData)
    (certInfo : database.CertificateInfo) (metadata : database.KeyMetaData)
    (kmUuid : database.Uuid) (w : Option watchdog_rs.WatchPoint)
    (tx : rusqlite.transaction.Transaction)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (hbegin : begin self (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")) =
      .Ok tx)
    (htw : TxWatchReturns drops
      (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")))
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard)
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction newKeyFn self
        (.Immediate (toStr "TX_store_new_key"))
        (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
          identicalSupersededBlobInfo b md, certInfo, params, metadata, "demo") =
        ok (.Err e, db1) → walks e)
    (g : database.KeyIdGuard) (sa : Str) (bflag : Bool)
    (updated : rusqlite.transaction.Transaction → database.KeyIdGuard → Str → Std.I32 →
      Std.I64 → database.KeyType → Nat)
    (hok : StoreNewKeyClosureOkGuard tx acceptedAppDescriptor.domain acceptedAppDescriptor.nspace
      keyType kmUuid (identicalSupersededBlobInfo b md) certInfo params metadata "demo" g sa
      bflag updated)
    (hcommit : commit newKeyFn (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace,
      keyType, kmUuid, identicalSupersededBlobInfo b md, certInfo, params, metadata, "demo")
      tx = .Ok ())
    (hgc : GcNotifyReturns self true)
    (r1 : core.result.Result database.KeyIdGuard anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.store_new_key self acceptedAppDescriptor keyType params
      (identicalSupersededBlobInfo b md) certInfo metadata kmUuid = ok (r1, self1)) :
    (∀ e, database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
      (some b) (some md) ≠ ok (.Err e)) ∧ r1 = .Ok g ∧ DbFrame self self1 := by
  obtain ⟨hframe, -, hokarm⟩ := store_new_key_same_superseded_blob root walks code begin commit
    drops dropsTx stock self acceptedAppDescriptor keyType params
    (identicalSupersededBlobInfo b md) certInfo metadata kmUuid "demo" w tx hwt hwatch hwdrop
    hconn rfl (Or.inl rfl) rfl rfl hbegin htw hfmt hargs hctx hwalk r1 self1 hret
  refine ⟨fun e hw => ?_, hokarm g sa bflag updated hok hcommit hgc, hframe⟩
  have h : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
      (some b) (some md) = ok (.Ok ()) := hok.2.2.1
  rw [hw] at h
  simp only [Result.ok.injEq, reduceCtorEq] at h

/-- The premises of the `Ok` arm of `store_new_key_same_superseded_blob` are jointly satisfiable on
the accepted descriptor with identical superseded blob information (whose superseded blob is the
key blob with its metadata): the closure `newKeyFn` returns `Ok (true, g)` via `newKeyFn.call_spec`,
and the transaction model gives `WithTransactionAssumption`, `KeystoreConn`, `begin = .Ok tx`,
`TxWatchReturns`, `commit = .Ok ()`, `GcNotifyReturns self true`, `TxFirstAttempt` and the return
`wt ... = ok (.Ok g, self)`. -/
theorem store_new_key_same_superseded_blob_ok_premises_satisfiable
    (root : anyhow.Error → ErrRoot) (e0 : anyhow.Error) (self : database.KeystoreDB)
    (hnew : ∃ dir gc db, database.KeystoreDB.new dir gc = ok (.Ok db) ∧ db.conn = self.conn)
    (hgc : self.gc = none) (tx : rusqlite.transaction.Transaction)
    (hderef : rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx =
      ok self.conn)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (wTx : Option watchdog_rs.WatchPoint)
    (hwatchTx : watchdog_helper.watchdog.watch (toStr "TX_store_new_key") = ok wTx)
    (keyType : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (b : Slice Std.U8) (md : database.BlobMetaData)
    (certInfo : database.CertificateInfo) (metadata : database.KeyMetaData)
    (kmUuid : database.Uuid)
    (g : database.KeyIdGuard) (sa : Str) (bflag : Bool)
    (updated : rusqlite.transaction.Transaction → database.KeyIdGuard → Str → Std.I32 →
      Std.I64 → database.KeyType → Nat)
    (hok : StoreNewKeyClosureOkGuard tx acceptedAppDescriptor.domain acceptedAppDescriptor.nspace
      keyType kmUuid (identicalSupersededBlobInfo b md) certInfo params metadata "demo" g sa
      bflag updated) :
    (identicalSupersededBlobInfo b md).superseded_blob = some (b, md) ∧
    ∃ (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
      (begin : database.KeystoreDB → database.TransactionBehavior →
        core.result.Result rusqlite.transaction.Transaction anyhow.Error)
      (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
      (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
      (wt : database.KeystoreDB → database.TransactionBehavior →
        database.KeystoreDB.store_new_key.closure →
        Result (core.result.Result database.KeyIdGuard anyhow.Error × database.KeystoreDB))
      (fmtFn : core.fmt.Arguments → Result String)
      (fromStrFn : Str → Result core.fmt.Arguments)
      (ctxFn : core.result.Result database.KeyIdGuard anyhow.Error → String →
        Result (core.result.Result database.KeyIdGuard anyhow.Error)),
      WithTransactionAssumption newKeyFn walks code begin commit drops dropsTx stock root wt ∧
      KeystoreConn stock self.conn ∧
      begin self (.Immediate (toStr "TX_store_new_key")) = .Ok tx ∧
      TxWatchReturns drops (.Immediate (toStr "TX_store_new_key")) ∧
      commit newKeyFn (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
        identicalSupersededBlobInfo b md, certInfo, params, metadata, "demo") tx = .Ok () ∧
      GcNotifyReturns self true ∧
      TxFirstAttempt walks code begin commit drops newKeyFn
        (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
          identicalSupersededBlobInfo b md, certInfo, params, metadata, "demo")
        self (.Immediate (toStr "TX_store_new_key")) (.Ok g) ∧
      wt self (.Immediate (toStr "TX_store_new_key"))
        (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
          identicalSupersededBlobInfo b md, certInfo, params, metadata, "demo") =
        ok (.Ok g, self) ∧
      DbFrame self self ∧
      watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w ∧
      WatchDropReturns drops w ∧
      TotalAssumption fmtFn ∧ TotalAssumption fromStrFn ∧
      ExternalsMore.WalkedContextAssumption walks root root ctxFn := by
  classical
  have hcall : newKeyFn.call (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType,
      kmUuid, identicalSupersededBlobInfo b md, certInfo, params, metadata, "demo") tx =
      ok (.Ok (true, g)) := by
    obtain ⟨r, hr, hpost⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (newKeyFn.call_spec tx acceptedAppDescriptor.domain acceptedAppDescriptor.nspace keyType
        kmUuid (identicalSupersededBlobInfo b md) certInfo params metadata "demo"
        (Or.inl ⟨g, sa, bflag, updated, hok⟩))
    have hok' := (hpost.1 g sa bflag updated hok).1
    simp only [identicalSupersededBlobInfo, Option.isSome_some, Bool.or_true] at hok'
    rw [hok'] at hr
    exact hr
  let begin' : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error :=
    fun s b' => if s = self ∧ b' = txNewKey then .Ok tx else .Err e0
  let commit' : TxCommit := fun _ _ _ => .Ok ()
  have hbegin : ∀ s b' tx', KeystoreConn (fun _ => True) s.conn → begin' s b' = .Ok tx' →
      rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx' =
        ok s.conn := by
    intro s b' tx' _ hb
    by_cases h : s = self ∧ b' = txNewKey
    · obtain ⟨rfl, rfl⟩ := h
      simp only [begin', and_self, ↓reduceIte, core.result.Result.Ok.injEq] at hb
      subst hb; exact hderef
    · simp only [begin', h, ↓reduceIte, reduceCtorEq] at hb
  have hb : begin' self txNewKey = .Ok tx := by simp [begin']
  have hwTx : TxWatchReturns (fun _ => True) txNewKey :=
    fun _ hn => by cases hn; exact ⟨wTx, hwatchTx, fun _ _ => trivial⟩
  have hgcTrue : GcNotifyReturns self true := fun _ a ha => by rw [hgc] at ha; cases ha
  have hfirst : TxFirstAttempt (fun _ => True) (fun _ => .notSqlite) begin' commit'
      (fun _ => True) newKeyFn
      (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
        identicalSupersededBlobInfo b md, certInfo, params, metadata, "demo")
      self txNewKey (.Ok g) :=
    Or.inr ⟨tx, hb, hderef, hwTx, Or.inr ⟨true, g, hcall, Or.inr ⟨rfl, hgcTrue, rfl⟩⟩⟩
  have huniq : ∀ r0, TxFirstAttempt (fun _ => True) (fun _ => .notSqlite) begin' commit'
      (fun _ => True) newKeyFn
      (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
        identicalSupersededBlobInfo b md, certInfo, params, metadata, "demo")
      self txNewKey r0 → r0 = .Ok g := by
    rintro r0 (⟨e', he, -⟩ |
      ⟨tx', hb', -, -, ⟨e', hc, -⟩ | ⟨g', v', hc, ⟨e', hcm, -⟩ | ⟨-, -, rfl⟩⟩⟩)
    · rw [hb] at he; cases he
    · rw [hb] at hb'; cases hb'; simp [hcall] at hc
    · rw [hb] at hb'; cases hb'; cases hcm
    · rw [hb] at hb'; cases hb'
      simp only [hcall, Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at hc
      rw [← hc.2]
  obtain ⟨-, wt0, hwt0, -⟩ := WitnessC2.transaction_assumptions_satisfiable
    database.KeyIdGuard database.KeystoreDB.store_new_key.closure newKeyFn
    (fun _ => True) (fun _ => .notSqlite) begin' commit' (fun _ => True) (fun _ => True)
    (fun _ => True) root hbegin
  refine ⟨rfl, fun _ => True, fun _ => .notSqlite, begin', commit', fun _ => True, fun _ => True,
    fun _ => True,
    fun s b' g' => if s = self ∧ b' = txNewKey ∧
      g' = (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
        identicalSupersededBlobInfo b md, certInfo, params, metadata, "demo")
      then ok (.Ok g, self) else wt0 s b' g',
    fun _ => ok "fmt", fun _ => ok (), fun r _ => ok r, ?_, ⟨trivial, hnew⟩, hb, hwTx, rfl,
    hgcTrue, hfirst, by beta_reduce; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl⟩),
    ⟨rfl, rfl⟩, hwatch, fun _ _ => trivial,
    fun _ => ⟨"fmt", rfl⟩, fun _ => ⟨(), rfl⟩,
    ⟨fun _ _ _ => rfl, fun e _ _ => ⟨e, rfl, rfl⟩⟩⟩
  intro s b' g' hconn
  by_cases hs : s = self ∧ b' = txNewKey ∧
    g' = (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
      identicalSupersededBlobInfo b md, certInfo, params, metadata, "demo")
  · beta_reduce
    rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    obtain ⟨rfl, rfl, rfl⟩ := hs
    refine ⟨fun tx' hb' => hbegin _ _ tx' hconn hb', fun r0 h r self1 hwt => ?_,
      fun r self1 hwt => ?_, fun tx' err hb' _ _ hc => ?_⟩
    · obtain rfl := huniq r0 h
      simp only [Result.ok.injEq, Prod.mk.injEq] at hwt
      obtain ⟨rfl, -⟩ := hwt
      exact ⟨fun _ h => h, fun e' h => by cases h⟩
    · simp only [Result.ok.injEq, Prod.mk.injEq] at hwt
      obtain ⟨-, rfl⟩ := hwt
      exact ⟨rfl, rfl⟩
    · rw [hb] at hb'; cases hb'; exact absurd (hcall.symm.trans hc) (by simp)
  · simp only [hs, ↓reduceIte]
    exact hwt0 s b' g' hconn

/-- Blob information without a superseded blob is distinct, so it is in the domain of
`store_new_key_spec`. -/
theorem store_new_key_no_superseded_distinct (bi : database.BlobInfo)
    (h : bi.superseded_blob = none) : StoreNewKeyDistinctSupersededBlob bi := by
  unfold StoreNewKeyDistinctSupersededBlob
  rw [h]
  exact fun h => by cases h

/-- On the accepted descriptor, blob information without a superseded blob meets the premise
`hdistinct` of `store_new_key_spec`. -/
theorem store_new_key_no_superseded_in_domain (bi : database.BlobInfo)
    (h : bi.superseded_blob = none) :
    ∀ a, acceptedAppDescriptor.alias = some a →
      (acceptedAppDescriptor.domain = 0#i32 ∨ acceptedAppDescriptor.domain = 2#i32) →
      acceptedAppDescriptor.blob = none → StoreNewKeyDistinctSupersededBlob bi :=
  fun _ _ _ _ => store_new_key_no_superseded_distinct bi h

/-- One witness meets both the premise `hdistinct` of `store_new_key_spec` (the accepted
descriptor with blob information that has no superseded blob) and the transaction premises: all
five instances of `WithTransactionAssumption`, and `WithTransactionContract` once
`with_transaction` equals the five functions, with `wtKey` returning `Ok g` unchanged. -/
theorem store_new_key_joint_premises_satisfiable
    (root : anyhow.Error → ErrRoot) (e0 : anyhow.Error) (self : database.KeystoreDB)
    (hnew : ∃ dir gc db, database.KeystoreDB.new dir gc = ok (.Ok db) ∧ db.conn = self.conn)
    (hgc : self.gc = none) (tx : rusqlite.transaction.Transaction)
    (hderef : rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx =
      ok self.conn)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (wTx : Option watchdog_rs.WatchPoint)
    (hwatchTx : watchdog_helper.watchdog.watch (toStr "TX_store_new_key") = ok wTx)
    (keyType : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blobInfo : database.BlobInfo) (certInfo : database.CertificateInfo)
    (metadata : database.KeyMetaData) (kmUuid : database.Uuid)
    (g : database.KeyIdGuard) (sa : Str) (b : Bool)
    (updated : rusqlite.transaction.Transaction → database.KeyIdGuard → Str → Std.I32 →
      Std.I64 → database.KeyType → Nat)
    (hok : StoreNewKeyClosureOkGuard tx acceptedAppDescriptor.domain acceptedAppDescriptor.nspace
      keyType kmUuid blobInfo certInfo params metadata "demo" g sa b updated)
    (hnoSup : blobInfo.superseded_blob = none) :
    ∃ (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
      (begin : database.KeystoreDB → database.TransactionBehavior →
        core.result.Result rusqlite.transaction.Transaction anyhow.Error)
      (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
      (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop),
    ∃ wtDel wtKey wtCert wtDesc, ∃ (wtUnbind : TransactionFixture.UnbindWt)
      (fmtFn : core.fmt.Arguments → Result String)
      (fromStrFn : Str → Result core.fmt.Arguments)
      (ctxFn : core.result.Result database.KeyIdGuard anyhow.Error → String →
        Result (core.result.Result database.KeyIdGuard anyhow.Error)),
      (∀ a, acceptedAppDescriptor.alias = some a →
        (acceptedAppDescriptor.domain = 0#i32 ∨ acceptedAppDescriptor.domain = 2#i32) →
        acceptedAppDescriptor.blob = none → StoreNewKeyDistinctSupersededBlob blobInfo) ∧
      WithTransactionAssumption deletedBlobFn walks code begin commit drops dropsTx stock root
        wtDel ∧
      WithTransactionAssumption newKeyFn walks code begin commit drops dropsTx stock root wtKey ∧
      WithTransactionAssumption newCertFn walks code begin commit drops dropsTx stock root
        wtCert ∧
      WithTransactionAssumption descriptorFn walks code begin commit drops dropsTx stock root
        wtDesc ∧
      (∀ uinst, WithTransactionAssumption (unbindFn uinst) walks code begin commit drops dropsTx
        stock root (wtUnbind uinst)) ∧
      (database.KeystoreDB.with_transaction deletedBlobFn = wtDel →
        database.KeystoreDB.with_transaction newKeyFn = wtKey →
        database.KeystoreDB.with_transaction newCertFn = wtCert →
        database.KeystoreDB.with_transaction descriptorFn = wtDesc →
        (∀ uinst, database.KeystoreDB.with_transaction (unbindFn uinst) = wtUnbind uinst) →
        WithTransactionContract walks code begin commit drops dropsTx stock root) ∧
      KeystoreConn stock self.conn ∧
      TxFirstAttempt walks code begin commit drops newKeyFn
        (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid, blobInfo,
          certInfo, params, metadata, "demo")
        self (.Immediate (toStr "TX_store_new_key")) (.Ok g) ∧
      wtKey self (.Immediate (toStr "TX_store_new_key"))
        (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid, blobInfo,
          certInfo, params, metadata, "demo") = ok (.Ok g, self) ∧
      DbFrame self self ∧
      watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w ∧
      WatchDropReturns drops w ∧
      TotalAssumption fmtFn ∧ TotalAssumption fromStrFn ∧
      ExternalsMore.WalkedContextAssumption walks root root ctxFn := by
  obtain ⟨walks, code, begin, commit, drops, dropsTx, stock, wtKey, fmtFn, fromStrFn, ctxFn,
    hwtKey, hconn, hfirst, hret, hframe, hw, hdrop, hfmt, hfrom, hctx⟩ :=
    store_new_key_premises_satisfiable root e0 self hnew hgc tx hderef w hwatch wTx hwatchTx
      keyType params blobInfo certInfo metadata kmUuid g sa b updated hok
  obtain ⟨wtDel, -, wtCert, wtDesc, wtUnbind, hDel, -, hCert, hDesc, hUnbind⟩ :=
    TransactionFixture.five_instance_tx_assumptions_satisfiable walks code begin commit drops
      dropsTx stock root fun s b' tx' hc hb =>
        (hwtKey s b' (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
          blobInfo, certInfo, params, metadata, "demo") hc).1 tx' hb
  exact ⟨walks, code, begin, commit, drops, dropsTx, stock, wtDel, wtKey, wtCert, wtDesc,
    wtUnbind, fmtFn, fromStrFn, ctxFn, store_new_key_no_superseded_in_domain blobInfo hnoSup,
    hDel, hwtKey, hCert, hDesc, hUnbind,
    fun eDel eKey eCert eDesc eUnbind =>
      TransactionFixture.with_transaction_contract_of_eq walks code begin commit drops dropsTx
        stock root wtDel wtKey wtCert wtDesc wtUnbind hDel hwtKey hCert hDesc hUnbind eDel eKey
        eCert eDesc eUnbind,
    hconn, hfirst, hret, hframe, hw, hdrop, hfmt, hfrom, hctx⟩

end Keystore2Verify.Tests.DatabaseKeystoreDb.StoreNewKey
