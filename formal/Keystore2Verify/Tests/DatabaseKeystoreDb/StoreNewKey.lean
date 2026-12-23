/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.DatabaseKeystoreDb.StoreNewKey

/-!
# Regression tests for `KeystoreDB::store_new_key_spec`

Tests covering an accepted `APP` key descriptor (`alias = some "demo"`,
`domain = 0#i32`, `blob = none`) that the previous specification excluded
through its rejected-descriptor guard, together with a concrete parametric
witness showing that the accepted-descriptor transaction premises are jointly
satisfiable.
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

/-- Strengthened postcondition of `store_new_key_spec` on `(res, db1)`. -/
private def newPost (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (keyType : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blobInfo : database.BlobInfo) (certInfo : database.CertificateInfo)
    (metadata : database.KeyMetaData) (kmUuid : database.Uuid)
    (drops : watchdog_rs.WatchPoint → Prop)
    (res : core.result.Result database.KeyIdGuard anyhow.Error)
    (db1 : database.KeystoreDB) : Prop :=
  (oldPre key →
    db1 = self ∧
    match res with
    | .Ok _ => False
    | .Err e => root e = ErrRoot.ks (error.Error.Rc invalidArgument)) ∧
  (∀ a, key.alias = some a → (key.domain = 0#i32 ∨ key.domain = 2#i32) →
    key.blob = none →
    ∀ (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
      (begin : database.KeystoreDB → database.TransactionBehavior →
        core.result.Result rusqlite.transaction.Transaction anyhow.Error)
      (commit : TxCommit) (dropsTx : rusqlite.transaction.Transaction → Prop)
      (stock : rusqlite.Connection → Prop)
      (r0 : core.result.Result database.KeyIdGuard anyhow.Error),
      WithTransactionContract walks code begin commit drops dropsTx stock root →
      KeystoreConn stock self.conn →
      TxFirstAttempt walks code begin commit drops newKeyFn
        (key.domain, key.nspace, keyType, kmUuid, blobInfo, certInfo, params, metadata, a)
        self (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")) r0 →
      (∀ (e : anyhow.Error) (db' : database.KeystoreDB),
        database.KeystoreDB.with_transaction newKeyFn self
          (.Immediate (toStr "TX_store_new_key"))
          (key.domain, key.nspace, keyType, kmUuid, blobInfo, certInfo, params, metadata, a) =
          ok (.Err e, db') → walks e) →
      ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard →
      ContextOutcome root r0 res ∧ DbFrame self db1)

/-- Against the old specification: an accepted `APP` descriptor violates the
rejected-descriptor precondition `oldPre`. -/
theorem store_new_key_accepted_descriptor_old_gap :
    ¬ oldPre acceptedAppDescriptor := by
  rintro (h | h | h)
  · cases h
  · exact h.1 rfl
  · exact h rfl

/-- Against the new specification: under the transaction contract and first-attempt
premises on `acceptedAppDescriptor`, the new precondition is satisfied and any
result satisfying `newPost` obeys `ContextOutcome root r0 res ∧ DbFrame self db1`. -/
theorem store_new_key_accepted_descriptor_new_covered
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop)
    (stock : rusqlite.Connection → Prop)
    (self db1 : database.KeystoreDB)
    (keyType : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blobInfo : database.BlobInfo) (certInfo : database.CertificateInfo)
    (metadata : database.KeyMetaData) (kmUuid : database.Uuid)
    (r0 res : core.result.Result database.KeyIdGuard anyhow.Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hconn : KeystoreConn stock self.conn)
    (hfirst : TxFirstAttempt walks code begin commit drops newKeyFn
      (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
        blobInfo, certInfo, params, metadata, "demo")
      self (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")) r0)
    (hwalk : ∀ (e : anyhow.Error) (db' : database.KeystoreDB),
      database.KeystoreDB.with_transaction newKeyFn self
        (.Immediate (toStr "TX_store_new_key"))
        (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid,
          blobInfo, certInfo, params, metadata, "demo") = ok (.Err e, db') → walks e)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard)
    (hpost : newPost root self acceptedAppDescriptor keyType params blobInfo certInfo
      metadata kmUuid drops res db1) :
    ContextOutcome root r0 res ∧ DbFrame self db1 :=
  hpost.2 "demo" rfl (Or.inl rfl) rfl walks code begin commit dropsTx stock r0
    hwt hconn hfirst hwalk hctx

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

/-- Against the new specification: from `newPost` alone, when the first transaction
attempt on an accepted descriptor succeeds with `Ok g`, the call returns `Ok g`
and preserves `self.gc` and `self.perboot`. -/
theorem store_new_key_caller_ok_new_proved
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop)
    (stock : rusqlite.Connection → Prop)
    (self db1 : database.KeystoreDB) (key : KeyDesc) (a : String)
    (keyType : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blobInfo : database.BlobInfo) (certInfo : database.CertificateInfo)
    (metadata : database.KeyMetaData) (kmUuid : database.Uuid)
    (g : database.KeyIdGuard)
    (res : core.result.Result database.KeyIdGuard anyhow.Error)
    (ha : key.alias = some a) (hd : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hb : key.blob = none)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hconn : KeystoreConn stock self.conn)
    (hfirst : TxFirstAttempt walks code begin commit drops newKeyFn
      (key.domain, key.nspace, keyType, kmUuid, blobInfo, certInfo, params, metadata, a)
      self (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")) (.Ok g))
    (hwalk : ∀ (e : anyhow.Error) (db' : database.KeystoreDB),
      database.KeystoreDB.with_transaction newKeyFn self
        (.Immediate (toStr "TX_store_new_key"))
        (key.domain, key.nspace, keyType, kmUuid, blobInfo, certInfo, params, metadata, a) =
        ok (.Err e, db') → walks e)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard)
    (hpost : newPost root self key keyType params blobInfo certInfo metadata kmUuid
      drops res db1) :
    res = .Ok g ∧ DbFrame self db1 := by
  have ⟨hco, hdb⟩ := hpost.2 a ha hd hb walks code begin commit dropsTx stock (.Ok g)
    hwt hconn hfirst hwalk hctx
  exact ⟨hco.1 g rfl, hdb⟩

/-- Parametric witness showing that the accepted-descriptor transaction premises
(`TxFirstAttempt`, `ContextOutcome`, `DbFrame`, and context/format totality) are
jointly satisfiable on `acceptedAppDescriptor` with `r0 = .Ok 1#i64`. -/
theorem store_new_key_premises_satisfiable :
    ∃ (watchFn : Str → Result (Option Unit))
      (beginFn : Unit → database.TransactionBehavior → core.result.Result Unit ErrRoot)
      (commitFn : Unit → core.result.Result Unit ErrRoot)
      (closureFn : Unit → Result (core.result.Result (Bool × database.KeyIdGuard) ErrRoot))
      (fmtFn : core.fmt.Arguments → Result String)
      (fromStrFn : Str → Result core.fmt.Arguments)
      (ctxFn : core.result.Result database.KeyIdGuard ErrRoot → String →
        Result (core.result.Result database.KeyIdGuard ErrRoot)),
      watchFn (toStr "KeystoreDB::store_new_key") = ok (some ()) ∧
      beginFn () (.Immediate (toStr "TX_store_new_key")) = .Ok () ∧
      closureFn () = ok (.Ok (false, 1#i64)) ∧
      commitFn () = .Ok () ∧
      (∀ a, ∃ s, fmtFn a = ok s) ∧
      (∀ s, ∃ a, fromStrFn s = ok a) ∧
      (∀ v s, ctxFn (.Ok v) s = ok (.Ok v)) ∧
      (∀ e s, ∃ e', ctxFn (.Err e) s = ok (.Err e') ∧ e' = e) :=
  ⟨fun _ => ok (some ()), fun _ _ => .Ok (), fun _ => .Ok (),
   fun _ => ok (.Ok (false, 1#i64)), fun _ => ok "ctx", fun _ => ok (),
   fun r _ => ok r, rfl, rfl, rfl, rfl, fun _ => ⟨"ctx", rfl⟩,
   fun _ => ⟨(), rfl⟩, fun _ _ => rfl, fun e _ => ⟨e, rfl, rfl⟩⟩

end Keystore2Verify.Tests.DatabaseKeystoreDb.StoreNewKey
