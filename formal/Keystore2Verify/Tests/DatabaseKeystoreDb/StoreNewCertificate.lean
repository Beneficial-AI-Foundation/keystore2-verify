/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.DatabaseKeystoreDb.StoreNewCertificate
import Keystore2Verify.Tests.DatabaseKeystoreDb.TransactionFixture

/-!
# Regression tests for `KeystoreDB::store_new_certificate_spec`

Tests directly exercising the exported `store_new_certificate_spec` on an accepted `APP` key
descriptor (`alias = some "demo"`, `domain = 0#i32`, `blob = none`) that the previous
specification excluded through its rejected-descriptor guard, together with a witness of the
context, formatting, transaction, and frame predicates on the closure of `store_new_certificate`.
-/

namespace Keystore2Verify.Tests.DatabaseKeystoreDb.StoreNewCertificate
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
  renaming INVALID_ARGUMENT → invalidArgument
open database.KeystoreDB.store_new_certificate.closure.Insts renaming
  CoreOpsFunctionFnTupleShared6TransactionResultPairBoolKeyIdGuardError → newCertFn

/-- Accepted `APP` descriptor with an alias and no raw blob. -/
private def acceptedAppDescriptor : KeyDesc :=
  { domain := 0#i32, nspace := 42#i64, «alias» := some "demo", blob := none }

/-- Previous rejected-descriptor precondition of `store_new_certificate_spec`. -/
private def oldPre (key : KeyDesc) : Prop :=
  key.alias = none ∨ (key.domain ≠ 0#i32 ∧ key.domain ≠ 2#i32) ∨ key.blob ≠ none

/-- Against the old specification: an accepted `APP` descriptor violates the
rejected-descriptor precondition `oldPre`. -/
theorem store_new_certificate_accepted_descriptor_old_gap :
    ¬ oldPre acceptedAppDescriptor := by
  rintro (h | h | h)
  · cases h
  · exact h.1 rfl
  · exact h rfl

/-- Direct application of `store_new_certificate_spec` on `acceptedAppDescriptor`: under the
transaction contract and first-attempt premises, `store_new_certificate` returns a result
obeying `ContextOutcome root r0 res ∧ DbFrame self db1`. -/
theorem store_new_certificate_accepted_descriptor_from_spec
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop)
    (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB)
    (keyType : database.KeyType) (cert : Slice Std.U8) (kmUuid : database.Uuid)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (hwdrop : WatchDropReturns drops w)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (r0 : core.result.Result database.KeyIdGuard anyhow.Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hconn : KeystoreConn stock self.conn)
    (hfirst : TxFirstAttempt walks code begin commit drops newCertFn
      (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid, cert, "demo")
      self (database.TransactionBehavior.Immediate (toStr "TX_store_new_certificate")) r0)
    (hwalk : database.KeystoreDB.with_transaction newCertFn self
      (.Immediate (toStr "TX_store_new_certificate"))
      (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid, cert, "demo")
      ⦃ ((r : core.result.Result database.KeyIdGuard anyhow.Error),
        (_db1 : database.KeystoreDB)) => ∀ e, r = .Err e → walks e ⦄)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard) :
    database.KeystoreDB.store_new_certificate self acceptedAppDescriptor keyType cert kmUuid ⦃
      fun (res, db1) => ContextOutcome root r0 res ∧ DbFrame self db1 ⦄ := by
  have hspec := database.KeystoreDB.store_new_certificate_spec root self acceptedAppDescriptor
    keyType cert kmUuid w hwatch drops hwdrop hfmt hargs
    (fun h => (store_new_certificate_accepted_descriptor_old_gap h).elim)
    (fun a ha _ _ => by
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
theorem store_new_certificate_caller_ok_old_weak :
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

/-- Direct application of `store_new_certificate_spec`: when the first transaction attempt on an
accepted descriptor succeeds with `Ok g`, `store_new_certificate` returns `Ok g` and preserves
`DbFrame`. -/
theorem store_new_certificate_caller_ok_from_spec
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop)
    (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key : KeyDesc) (a : String)
    (keyType : database.KeyType) (cert : Slice Std.U8) (kmUuid : database.Uuid)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (hwdrop : WatchDropReturns drops w)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (g : database.KeyIdGuard)
    (ha : key.alias = some a) (hd : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hb : key.blob = none)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hconn : KeystoreConn stock self.conn)
    (hfirst : TxFirstAttempt walks code begin commit drops newCertFn
      (key.domain, key.nspace, keyType, kmUuid, cert, a)
      self (database.TransactionBehavior.Immediate (toStr "TX_store_new_certificate")) (.Ok g))
    (hwalk : database.KeystoreDB.with_transaction newCertFn self
      (.Immediate (toStr "TX_store_new_certificate"))
      (key.domain, key.nspace, keyType, kmUuid, cert, a)
      ⦃ ((r : core.result.Result database.KeyIdGuard anyhow.Error),
        (_db1 : database.KeystoreDB)) => ∀ e, r = .Err e → walks e ⦄)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard) :
    database.KeystoreDB.store_new_certificate self key keyType cert kmUuid ⦃
      fun (res, db1) => res = .Ok g ∧ DbFrame self db1 ⦄ := by
  have hnotRej : ¬ oldPre key := by
    rintro (h | h | h)
    · rw [ha] at h; cases h
    · rcases hd with h0 | h2
      · exact h.1 h0
      · exact h.2 h2
    · exact h hb
  have hspec := database.KeystoreDB.store_new_certificate_spec root self key keyType cert kmUuid
    w hwatch drops hwdrop hfmt hargs (fun h => (hnotRej h).elim)
    (fun a' ha' _ _ => by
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

/-- The transaction, frame, context and formatting premises of `store_new_certificate_spec` are
jointly satisfiable on an accepted descriptor. The witness is built on the closure `newCertFn`
itself: every helper call returns `Ok`, so `newCertFn.call_spec` leaves only the result
`Ok (b, g)`, and the shared model of `with_transaction` then gives `WithTransactionAssumption`,
`KeystoreConn`, `TxFirstAttempt` and the returned `Ok g` on that same input, with the collector
absent (`self.gc = none`). -/
theorem store_new_certificate_premises_satisfiable
    (root : anyhow.Error → ErrRoot) (rootDt : database.DateTimeError → ErrRoot)
    (e0 : anyhow.Error) (self : database.KeystoreDB)
    (hnew : ∃ dir gc db, database.KeystoreDB.new dir gc = ok (.Ok db) ∧ db.conn = self.conn)
    (hgc : self.gc = none) (tx : rusqlite.transaction.Transaction)
    (hderef : rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx =
      ok self.conn)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (wTx : Option watchdog_rs.WatchPoint)
    (hwatchTx : watchdog_helper.watchdog.watch (toStr "TX_store_new_certificate") = ok wTx)
    (keyType : database.KeyType) (cert : Slice Std.U8) (kmUuid : database.Uuid)
    (g : database.KeyIdGuard) (m0 : database.KeyMetaData) (t : database.DateTime)
    (m1 : database.KeyMetaData) (sa : Str) (b : Bool)
    (updated : rusqlite.transaction.Transaction → database.KeyIdGuard → Str → Std.I32 →
      Std.I64 → database.KeyType → Nat)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx acceptedAppDescriptor.domain
      acceptedAppDescriptor.nspace keyType kmUuid = ok (.Ok g))
    (hset : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some cert) none = ok (.Ok ()))
    (hm0 : database.KeyMetaData.new = ok m0) (hnow : database.DateTime.now = ok (.Ok t))
    (hadd : database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) = ok m1)
    (hstore : database.KeyMetaData.store_in_db m1 g tx = ok (.Ok ()))
    (hsd : ExternalsMore.StringDerefSpec) (hsa : sa.val = ExternalsMore.utf8Bytes "demo")
    (hreb : database.KeystoreDB.rebind_alias tx g sa acceptedAppDescriptor.domain
      acceptedAppDescriptor.nspace keyType = ok (.Ok b))
    (hflag : RebindAliasFlagContract updated)
    (hctxG : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (hctxU : ExternalsMore.AnyStrCtxPreservesOkSpec Unit)
    (hctxB : ExternalsMore.AnyStrCtxPreservesOkSpec Bool)
    (hdt : DateTimeStrCtxSpec rootDt root) :
    ∃ (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
      (begin : database.KeystoreDB → database.TransactionBehavior →
        core.result.Result rusqlite.transaction.Transaction anyhow.Error)
      (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
      (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
      (wt : database.KeystoreDB → database.TransactionBehavior →
        database.KeystoreDB.store_new_certificate.closure →
        Result (core.result.Result database.KeyIdGuard anyhow.Error × database.KeystoreDB))
      (fmtFn : core.fmt.Arguments → Result String)
      (fromStrFn : Str → Result core.fmt.Arguments)
      (ctxFn : core.result.Result database.KeyIdGuard anyhow.Error → String →
        Result (core.result.Result database.KeyIdGuard anyhow.Error)),
      WithTransactionAssumption newCertFn walks code begin commit drops dropsTx stock root wt ∧
      KeystoreConn stock self.conn ∧
      TxFirstAttempt walks code begin commit drops newCertFn
        (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid, cert, "demo")
        self (.Immediate (toStr "TX_store_new_certificate")) (.Ok g) ∧
      wt self (.Immediate (toStr "TX_store_new_certificate"))
        (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid, cert,
          "demo") = ok (.Ok g, self) ∧
      DbFrame self self ∧
      watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w ∧
      WatchDropReturns drops w ∧
      TotalAssumption fmtFn ∧ TotalAssumption fromStrFn ∧
      ExternalsMore.WalkedContextAssumption walks root root ctxFn := by
  have hcall : newCertFn.call (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace,
      keyType, kmUuid, cert, "demo") tx = ok (.Ok (b, g)) := by
    have hnoneg : ∀ g', database.KeystoreDB.create_key_entry_internal tx
        acceptedAppDescriptor.domain acceptedAppDescriptor.nspace keyType kmUuid = ok (.Ok g') →
        g' = g := fun g' h => by
      rw [hcreate] at h; simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
      exact h.symm
    have hsaeq : ∀ sa' : Str, sa'.val = ExternalsMore.utf8Bytes "demo" → sa' = sa :=
      fun sa' h => (Slice.eq_iff _ _).mpr (h.trans hsa.symm)
    have hprep : ∀ g' m0' t' m1', CertificateMetadataPrepared tx acceptedAppDescriptor.domain
        acceptedAppDescriptor.nspace keyType kmUuid cert g' m0' t' m1' →
        g' = g ∧ m0' = m0 ∧ t' = t ∧ m1' = m1 := by
      rintro g' m0' t' m1' ⟨⟨hc, -⟩, hn, hw, ha⟩
      obtain rfl := hnoneg g' hc
      rw [hm0] at hn; rw [hnow] at hw
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hn hw
      subst hn hw
      rw [hadd] at ha; simp only [Result.ok.injEq] at ha
      exact ⟨rfl, rfl, rfl, ha.symm⟩
    obtain ⟨r, hr, hpost⟩ := SpecStyle.spec_iff_ok.mp
      (newCertFn.call_spec root rootDt tx acceptedAppDescriptor.domain acceptedAppDescriptor.nspace
        keyType kmUuid cert "demo" (hsa ▸ Slice.length_ineq sa) (fun _ => True)
        (SpecStyle.spec_of_ok hcreate (SpecStyle.StrCtxKeeps.of_ok hctxG))
        (fun _ _ _ => trivial)
        (fun g' hc => by
          obtain rfl := hnoneg g' hc
          exact SpecStyle.spec_of_ok hset (SpecStyle.StrCtxKeeps.of_ok hctxU))
        (fun _ _ => ⟨SpecStyle.spec_of_ok hm0 trivial,
          SpecStyle.spec_of_ok hnow trivial, hdt⟩)
        (fun g' m0' t' hblob hn hw => by
          rw [hm0] at hn; rw [hnow] at hw
          simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hn hw
          subst hn hw
          exact SpecStyle.spec_of_ok hadd trivial)
        (fun g' m0' t' m1' hp => by
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hprep g' m0' t' m1' hp
          exact SpecStyle.spec_of_ok hstore (SpecStyle.StrCtxKeeps.of_ok hctxU))
        (fun g' m0' t' m1' hs => by
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hprep g' m0' t' m1' hs.1
          exact ⟨hsd, fun sa' h => by
            obtain rfl := hsaeq sa' h
            exact SpecStyle.spec_of_ok hreb (SpecStyle.StrCtxKeeps.of_ok hctxB)⟩)
        updated
        (fun _ _ _ _ _ _ _ _ _ => hflag))
    rw [hr]
    revert hpost
    cases r with
    | Ok p =>
      obtain ⟨b', g'⟩ := p
      rintro ⟨m0', t', m1', sa', hs, hsa', hreb', -⟩
      obtain ⟨rfl, -, -, -⟩ := hprep g' m0' t' m1' hs.1
      obtain rfl := hsaeq sa' hsa'
      rw [hreb] at hreb'
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hreb'
      subst hreb'
      rfl
    | Err e =>
      rintro (⟨x, hc, -⟩ | ⟨g', x, hc, hs, -⟩ | ⟨g', m0', x, hbl, hn, hw, -⟩ |
        ⟨g', m0', t', m1', x, hp, hst, -⟩ | ⟨g', m0', t', m1', sa', x, hs, hsa', hreb', -⟩)
      · rw [hcreate] at hc; simp at hc
      · obtain rfl := hnoneg g' hc
        rw [hset] at hs; simp at hs
      · rw [hnow] at hw; simp at hw
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hprep g' m0' t' m1' hp
        rw [hstore] at hst; simp at hst
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hprep g' m0' t' m1' hs.1
        obtain rfl := hsaeq sa' hsa'
        rw [hreb] at hreb'; simp at hreb'
  obtain ⟨walks, code, begin, commit, drops, dropsTx, stock, wt, fmtFn, fromStrFn, ctxFn,
    hwt, hconn, hfirst, hret, hframe, hdrop, hfmt, hfrom, hctx⟩ :=
    TransactionFixture.shared_tx_model_satisfiable newCertFn
      (acceptedAppDescriptor.domain, acceptedAppDescriptor.nspace, keyType, kmUuid, cert, "demo")
      self (.Immediate (toStr "TX_store_new_certificate")) tx g b
      hnew hderef (fun _ hn => by cases hn; exact ⟨wTx, hwatchTx, fun _ _ => trivial⟩)
      (fun _ a ha => by rw [hgc] at ha; cases ha) hcall e0 root
  exact ⟨walks, code, begin, commit, drops, dropsTx, stock, wt, fmtFn, fromStrFn, ctxFn,
    hwt, hconn, hfirst, hret, hframe, hwatch, hdrop w, hfmt, hfrom, hctx⟩

end Keystore2Verify.Tests.DatabaseKeystoreDb.StoreNewCertificate
