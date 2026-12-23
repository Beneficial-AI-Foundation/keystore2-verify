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

/-- Accepted `APP` descriptor with an alias and no raw blob. -/
private def acceptedAppDescriptor : KeyDesc :=
  { domain := 0#i32, nspace := 42#i64, «alias» := some "demo", blob := none }

/-- Previous rejected-descriptor precondition of `store_new_key_spec`. -/
private def oldPre (key : KeyDesc) : Prop :=
  key.alias = none ∨ (key.domain ≠ 0#i32 ∧ key.domain ≠ 2#i32) ∨ key.blob ≠ none

/-- Against the old specification: an accepted `APP` descriptor violates the
rejected-descriptor precondition `oldPre`. -/
theorem store_new_key_accepted_descriptor_old_gap :
    ¬ oldPre acceptedAppDescriptor := by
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
    (∀ (self : Unit) (key : KeyDesc), oldPre key →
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
  have hnotRej : ¬ oldPre key := by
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

end Keystore2Verify.Tests.DatabaseKeystoreDb.StoreNewKey
