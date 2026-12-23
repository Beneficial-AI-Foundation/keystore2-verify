/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.Database.DateTime
import Keystore2Verify.Proofs.Database.DoGc
import Keystore2Verify.Proofs.Database.KeyIdGuard
import Keystore2Verify.Proofs.Database.KeyMetaData

/-!
# Spec theorems for `keystore2::database::KeystoreDB::store_new_certificate`

`store_new_certificate` stores a certificate as a new key entry with an alias. It rejects a
descriptor that is not valid before the transaction starts. The closure of the transaction creates
the entry, stores the certificate and its metadata, and binds the alias.

The check of the descriptor is the one of `store_new_key`: an alias, the domain `APP` (0) or
`SELINUX` (2), and no blob. Every other descriptor returns the same error before the transaction
starts (the spec theorem of the method). An accepted descriptor goes to an immediate transaction
`TX_store_new_certificate` (`store_new_certificate_transaction`). Its closure creates the key entry,
stores the certificate as the certificate chain (`CERT_CHAIN`), stores metadata with the creation
date read from the clock, and binds the alias to the new entry; it asks for garbage collection when
the alias displaced a key. The helpers it calls are not translated, and their SQLite effects are
not modelled.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
  renaming INVALID_ARGUMENT → invalidArgument

/-- **Spec theorem for
`keystore2::database::{keystore2::database::KeystoreDB}::store_new_certificate`**

conditional: a descriptor without an alias, with an alias and a domain that is neither `APP` (0)
nor `SELINUX` (2), or with an alias, the domain `APP` or `SELINUX` and a blob, is rejected. The
result is an `Err` whose root cause is the keystore2 error `Rc INVALID_ARGUMENT`, and the database
is returned unchanged. In the Rust source this path returns before `with_transaction` is called;
an accepted descriptor is `store_new_certificate_transaction`. Hypotheses: `watch` returns, and so
does the drop of its watch point when the method returns (`WatchDropReturns drops w`); `format` and
`from_str_nonconst` do not panic; the `context` assumption for a keystore2 error; the descriptor is
rejected.
message text not specified (idealisation I6)
Intent: the context message database.rs:2028 ("Need alias and domain must be APP or SELINUX.") of
the check database.rs:2021-2030, and the doc comment database.rs:2009-2011 (the new entry is
bound to the given alias).
Intent: the context message database.rs:2028 ("Need alias and domain must be APP or SELINUX.").
Intent: the check database.rs:2021-2030, whose accepted patterns require `blob: None` (a new entry
is addressed by its alias, not by a blob). -/
private theorem store_new_certificate_spec_rejected (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (cert : Slice Std.U8) (km_uuid : database.Uuid)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hkey : key.alias = none ∨ (key.domain ≠ 0#i32 ∧ key.domain ≠ 2#i32) ∨
      key.blob ≠ none)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : KsErrCtxSpec root database.KeyIdGuard) :
    store_new_certificate self key key_type cert km_uuid ⦃
        ((res : core.result.Result database.KeyIdGuard anyhow.Error),
          (db1 : database.KeystoreDB)) =>
      db1 = self ∧
      match res with
      | .Ok _ => False
      | .Err e => root e = ErrRoot.ks (error.Error.Rc invalidArgument) ⦄ := by
  have _ := hwdrop
  have hctx_spec : ∀ s, core.result.Result.Insts.AnyhowContext.context
      (anyhow.context.ext.StdError.Blanket error.Error.Insts.CoreErrorError)
      alloc.string.String.Insts.CoreFmtDisplay
      (core.result.Result.Err (error.Error.Rc invalidArgument) :
        core.result.Result database.KeyIdGuard error.Error) s
      ⦃ (res : core.result.Result database.KeyIdGuard anyhow.Error) =>
        ∃ e, res = .Err e ∧ root e = ErrRoot.ks (error.Error.Rc invalidArgument) ⦄ :=
    fun s => (hctx.2 (error.Error.Rc invalidArgument) s).elim fun e h =>
      Keystore2Verify.SpecStyle.spec_of_ok h.1 ⟨e, rfl, h.2⟩
  unfold store_new_certificate
  step with Keystore2Verify.SpecStyle.spec_of_ok (p := fun _ => True) hwatch trivial
  cases ha : key.alias with
  | none =>
    step*
  | some a =>
    dsimp only
    split
    · rename_i hd
      have hd' : key.domain = 0#i32 := hd
      have hb : key.blob ≠ none := by
        rcases hkey with h | h | h
        · rw [ha] at h; cases h
        · exact False.elim (h.1 hd')
        · exact h
      cases hb' : key.blob with
      | none => exact False.elim (hb hb')
      | some b =>
        step*
    · rename_i hd
      have hd' : key.domain = 2#i32 := hd
      have hb : key.blob ≠ none := by
        rcases hkey with h | h | h
        · rw [ha] at h; cases h
        · exact False.elim (h.2 hd')
        · exact h
      cases hb' : key.blob with
      | none => exact False.elim (hb hb')
      | some b =>
        step*
    · step*

end keystore2.database.KeystoreDB

namespace keystore2.database.KeystoreDB.store_new_certificate.closure.Insts
namespace CoreOpsFunctionFnTupleShared6TransactionResultPairBoolKeyIdGuardError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.SpecStyle

/-- **Spec theorem for
`keystore2::database::{keystore2::database::KeystoreDB}::store_new_certificate::{impl
core::ops::function::Fn<(&'_6 rusqlite::transaction::Transaction<'_7>,),
core::result::Result<(bool, keystore2::database::KeyIdGuard), anyhow::Error>> for
keystore2::database::{keystore2::database::KeystoreDB}::store_new_certificate::{closure}<'_0,
'_1, '_2, '_3, '_4, '_5>}::call`**

boundary(KeystoreDB::create_key_entry_internal, set_blob_internal, KeyMetaData::store_in_db,
rebind_alias): the statement pins the arguments and the outcome of each helper call of the
closure. The rows they write are SQLite state that the model does not represent.
conditional: the transaction closure of `store_new_certificate`, on the domain `d`, the namespace
`ns`, the key type `kt`, the uuid `u`, the certificate `cert` and the alias `a`, runs its steps in
order: create the key entry, store the certificate with the new key id `g` as `CERT_CHAIN` with no
metadata, make the empty metadata `m0` (`KeyMetaData::new`), read the creation date `t` once from
the clock (`DateTime::now`, which fails before the epoch or when the milliseconds overflow `i64`),
add it (`m1`), store `m1`, and bind the alias (the bytes `sa` of `a`) to the new entry. It returns
`Ok (b, g)` when every step returns: `g` is the guard of the new key entry and `b` is what
`rebind_alias` returned (a key was displaced); with the contract for `rebind_alias`
(`RebindAliasFlagContract`, with the observation `updated` of the count of rows that its first
`UPDATE` changes), `b` is true exactly when that count is positive. If a step returns an error
`x`, the closure returns an error `e` with the root cause of `x` (for the store steps, `x` with a
context added, `WithStrContext`), and no later step runs.
Hypotheses: each step that the path reaches returns, and the `context` call after a store step
keeps its result (`StrCtxKeeps root`: an `Ok` stays the same, an `Err x` gets the root cause of
`x`): creating the entry always; storing the certificate when the entry was created; when the
certificate was stored, `KeyMetaData::new` and `DateTime::now` return and the `context`
assumption for a `DateTimeError` (`DateTimeStrCtxSpec`); `KeyMetaData::add` when the clock was
read; storing the metadata when it was made; when it was stored, `deref` of the alias
(`StringDerefSpec`) and the rebind for the bytes `sa` of `a`; when the rebind returns `Ok b`, the
contract for `rebind_alias` (`RebindAliasFlagContract`). Only when the key entry was created
and a later step returns an error (storing the certificate, `DateTime::now`, storing the metadata
or the rebind): `dropsGuard g`. On such a path the closure returns its error after the key entry
was created, so the guard `g` is dropped; its drop locks the mutex of the key id lock and panics
when that lock is poisoned (database.rs:629-636), which the translation does not represent
(idealisation I1): the premise `dropsGuard g` says that the drop returns, and the run in which it
panics is not stated. On a successful return the closure moves `g` into its result
(database.rs:2053) and does not drop it, so no premise about the drop is needed there.
Walked errors: `StrCtxKeeps root` on an error follows from `AnyWalkedStrCtxSpec` when the error
has a cause chain that can be walked (`walks e`), and on an `Ok` from `AnyStrCtxPreservesOkSpec`.
Domain: aliases of at most `usize::MAX` bytes (every Rust `String`).
message text not specified (idealisation I6)
Intent: doc comment database.rs:2009-2011 (the function creates a new key entry, populates the
blob field and metadata, and rebinds the alias) and the test
`test_insert_and_load_certificate_entry_domain_app` (database/tests.rs:565-598), which loads a pure
certificate entry with the chain set to the certificate.
Intent: the code database.rs:2032-2033 (`.context(..)?` returns at once), so that
`with_transaction` rolls the transaction back.
Intent: the code database.rs:2034-2042 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new entry stays (doc comment database.rs:2009-2011).
Intent: the code database.rs:2044-2046 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new entry stays (doc comment database.rs:2009-2011).
Intent: the code database.rs:2047-2049 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new entry stays (doc comment database.rs:2009-2011).
Intent: the code database.rs:2051-2052 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new entry stays (doc comment database.rs:2009-2011).
-/
@[step]
theorem call_spec (root : anyhow.Error → ErrRoot)
    (rootDt : database.DateTimeError → ErrRoot)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8) (a : String)
    (ha : (ExternalsMore.utf8Bytes a).length ≤ Std.Usize.max)
    (dropsGuard : database.KeyIdGuard → Prop)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u ⦃ StrCtxKeeps root ⦄)
    (hdropg : ∀ g, database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) →
      CertificateGuardDropRequired tx d ns kt cert a g → dropsGuard g)
    (hset : ∀ g, database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
        (some cert) none ⦃ StrCtxKeeps root ⦄)
    (hnew : ∀ g, CertificateBlobStored tx d ns kt u cert g →
      database.KeyMetaData.new ⦃ fun _ => True ⦄ ∧
      database.DateTime.now ⦃ fun _ => True ⦄ ∧
      DateTimeStrCtxSpec rootDt root)
    (hadd : ∀ g m0 t, CertificateBlobStored tx d ns kt u cert g →
      database.KeyMetaData.new = ok m0 → database.DateTime.now = ok (.Ok t) →
      database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) ⦃ fun _ => True ⦄)
    (hmeta : ∀ g m0 t m1, CertificateMetadataPrepared tx d ns kt u cert g m0 t m1 →
      database.KeyMetaData.store_in_db m1 g tx ⦃ StrCtxKeeps root ⦄)
    (hrebind : ∀ g m0 t m1, CertificateMetadataStored tx d ns kt u cert g m0 t m1 →
      ExternalsMore.StringDerefSpec ∧ ∀ sa : Str, sa.val = ExternalsMore.utf8Bytes a →
        database.KeystoreDB.rebind_alias tx g sa d ns kt ⦃ StrCtxKeeps root ⦄)
    (updated : rusqlite.transaction.Transaction → database.KeyIdGuard → Str → Std.I32 →
      Std.I64 → database.KeyType → Nat)
    (hflag : ∀ g m0 t m1 (sa : Str) b, CertificateMetadataStored tx d ns kt u cert g m0 t m1 →
      sa.val = ExternalsMore.utf8Bytes a →
      database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Ok b) →
      RebindAliasFlagContract updated) :
    call (d, ns, kt, u, cert, a) tx ⦃ (result :
        core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      match result with
      | .Ok (b, g) =>
          ∃ (m0 : database.KeyMetaData) (t : database.DateTime) (m1 : database.KeyMetaData)
            (sa : Str), CertificateMetadataStored tx d ns kt u cert g m0 t m1 ∧
            sa.val = ExternalsMore.utf8Bytes a ∧
            database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Ok b) ∧
            b = decide (0 < updated tx g sa d ns kt)
      | .Err e =>
          (∃ x, database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Err x) ∧
            WithStrContext database.KeyIdGuard x e ∧ root e = root x) ∨
          (∃ g x, database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) ∧
            database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
              (some cert) none = ok (.Err x) ∧
            WithStrContext Unit x e ∧ root e = root x) ∨
          (∃ g m0 x, CertificateBlobStored tx d ns kt u cert g ∧
            database.KeyMetaData.new = ok m0 ∧ database.DateTime.now = ok (.Err x) ∧
            root e = rootDt x) ∨
          (∃ g m0 t m1 x, CertificateMetadataPrepared tx d ns kt u cert g m0 t m1 ∧
            database.KeyMetaData.store_in_db m1 g tx = ok (.Err x) ∧
            WithStrContext Unit x e ∧ root e = root x) ∨
          (∃ (g : database.KeyIdGuard) (m0 : database.KeyMetaData) (t : database.DateTime)
              (m1 : database.KeyMetaData) (sa : Str) (x : anyhow.Error),
            CertificateMetadataStored tx d ns kt u cert g m0 t m1 ∧
            sa.val = ExternalsMore.utf8Bytes a ∧
            database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Err x) ∧
            WithStrContext Bool x e ∧ root e = root x) ⦄ := by
  have withEq : ∀ {α : Type} {m : Result α} {p : α → Prop}, m ⦃ p ⦄ → m ⦃ r => m = ok r ∧ p r ⦄ :=
    fun h => by
      obtain ⟨v, hv, hp⟩ := spec_iff_ok.mp h
      exact spec_of_ok hv ⟨hv, hp⟩
  unfold call
  step with withEq hcreate as ⟨r, hr, hkr⟩
  cases r with
  | Err x =>
    obtain ⟨e, he, hroot⟩ := hkr (toStr "Trying to create new key entry.")
    step with of_eq_ok he as ⟨r1, hr1⟩; subst r1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok]
    exact Or.inl ⟨x, hr, ⟨_, he⟩, hroot⟩
  | Ok g =>
    have he := hkr (toStr "Trying to create new key entry.")
    step with of_eq_ok he as ⟨r1, hr1⟩; subst r1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, database.KeyIdGuard.id]
    step with withEq (hset g hr) as ⟨r2, hr2, hkr2⟩
    cases r2 with
    | Err x =>
      have _ := hdropg g hr (Or.inl ⟨x, hr2⟩)
      obtain ⟨e, he2, hroot2⟩ := hkr2 (toStr "Trying to insert certificate.")
      step with of_eq_ok he2 as ⟨r3, hr3⟩; subst r3
      simp only [bind_ok, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, WP.spec_ok]
      exact Or.inr (Or.inl ⟨g, x, hr, hr2, ⟨_, he2⟩, hroot2⟩)
    | Ok u2 =>
      cases u2
      have hblob : CertificateBlobStored tx d ns kt u cert g := ⟨hr, hr2⟩
      have he2 := hkr2 (toStr "Trying to insert certificate.")
      step with of_eq_ok he2 as ⟨r3, hr3⟩; subst r3
      simp only [bind_ok]
      obtain ⟨hnew_m, hnow, hdt⟩ := hnew g hblob
      step with withEq hnew_m as ⟨m0, hm0⟩
      step with withEq hnow as ⟨r4, hr4⟩
      cases r4 with
      | Err x =>
        have _ := hdropg g hr (Or.inr (Or.inl ⟨m0, x, hr2, hm0, hr4⟩))
        obtain ⟨e, he4, hroot4⟩ := hdt.2 x (toStr "Trying to make creation time.")
        step with of_eq_ok he4 as ⟨r5, hr5⟩; subst r5
        simp only [bind_ok, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, WP.spec_ok]
        exact Or.inr (Or.inr (Or.inl ⟨g, m0, x, hblob, hm0, hr4, hroot4⟩))
      | Ok t =>
        have he4 := hdt.1 t (toStr "Trying to make creation time.")
        step with of_eq_ok he4 as ⟨r5, hr5⟩; subst r5
        simp only [bind_ok]
        step with withEq (hadd g m0 t hblob hm0 hr4) as ⟨m1, hm1⟩
        have hprep : CertificateMetadataPrepared tx d ns kt u cert g m0 t m1 :=
          ⟨hblob, hm0, hr4, hm1⟩
        step with withEq (hmeta g m0 t m1 hprep) as ⟨r6, hr6, hkr6⟩
        cases r6 with
        | Err x =>
          have _ := hdropg g hr (Or.inr (Or.inr (Or.inl ⟨m0, t, m1, x, hr2, hm0, hr4, hm1, hr6⟩)))
          obtain ⟨e, he6, hroot6⟩ := hkr6 (toStr "Trying to insert key metadata.")
          step with of_eq_ok he6 as ⟨r7, hr7⟩; subst r7
          simp only [bind_ok, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, WP.spec_ok]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨g, m0, t, m1, x, hprep, hr6, ⟨_, he6⟩, hroot6⟩)))
        | Ok u6 =>
          cases u6
          have hstored : CertificateMetadataStored tx d ns kt u cert g m0 t m1 := ⟨hprep, hr6⟩
          have he6 := hkr6 (toStr "Trying to insert key metadata.")
          step with of_eq_ok he6 as ⟨r7, hr7⟩; subst r7
          simp only [bind_ok]
          obtain ⟨hderef, hreb⟩ := hrebind g m0 t m1 hstored
          obtain ⟨sa, hsa_eq, hsa_val⟩ := hderef a ha
          step with of_eq_ok hsa_eq as ⟨s2, hs2⟩; subst s2
          step with withEq (hreb sa hsa_val) as ⟨r8, hr8, hkr8⟩
          cases r8 with
          | Err x =>
            have _ := hdropg g hr
              (Or.inr (Or.inr (Or.inr ⟨m0, t, m1, sa, x, hr2, hm0, hr4, hm1, hr6, hsa_val, hr8⟩)))
            obtain ⟨e, he8, hroot8⟩ := hkr8 (toStr "Trying to rebind alias.")
            step with of_eq_ok he8 as ⟨r9, hr9⟩; subst r9
            simp only [bind_ok, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, WP.spec_ok]
            exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨g, m0, t, m1, sa, x, hstored, hsa_val, hr8, ⟨_, he8⟩, hroot8⟩)))
          | Ok b =>
            have he8 := hkr8 (toStr "Trying to rebind alias.")
            step with of_eq_ok he8 as ⟨r9, hr9⟩; subst r9
            have hbf := hflag g m0 t m1 sa b hstored hsa_val hr8 tx g sa d ns kt b hr8
            open database.DoGcResultTErrorT.do_gc.closure.Insts in
            simp only [bind_ok, bind_tc_ok,
              core.result.ResultTError.Insts.Keystore2DatabaseDoGc.do_gc, core.result.Result.map,
              CoreOpsFunctionFnOnceTupleTPairBoolT.call_once, WP.spec_ok]
            exact ⟨m0, t, m1, sa, hstored, hsa_val, hr8, hbf⟩

end CoreOpsFunctionFnTupleShared6TransactionResultPairBoolKeyIdGuardError
end keystore2.database.KeystoreDB.store_new_certificate.closure.Insts

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.Permission (KeyDesc)
open database.KeystoreDB.store_new_certificate.closure.Insts renaming
  CoreOpsFunctionFnTupleShared6TransactionResultPairBoolKeyIdGuardError → newCertFn

/-- dropped effect: key-id lock release (the drop of the `KeyIdGuard` that the closure took, when a
later step or the commit fails, database.rs:629-636) and the rollback of the transaction when it is
dropped; the model does not represent these drops (idealisations I1, I2).
conditional: an accepted descriptor (alias `a`, domain `APP` or `SELINUX`, no blob). When the first
attempt of `with_transaction` returns and is final with the result `r0` (`TxFirstAttempt`) and the
method returns `r1`, `r1` is `r0` with context messages added to an error (`ContextOutcome`). The
database returned keeps the `gc` and `perboot` of `self` (`DbFrame`); its connection is SQLite state
that the model does not represent. The transaction is run in the immediate mode
`TX_store_new_certificate` on the tuple of the domain, the namespace, the key type, the uuid, the
certificate and the alias. Hypotheses: `watch` returns, and so does the drop of its watch point when
the method returns (`WatchDropReturns drops w`); the contract for `with_transaction`, and the
connection of `self` is one of keystore2 (`KeystoreConn stock`); the first attempt with that closure
and the observations `begin`, `commit` (after the closure) and `drops` (the drop of the watch point
returns); the method returns `r1` (the contract for `with_transaction` is stated on its returning
path: a run in which the drop of a guard panics on a poisoned key id mutex, database.rs:629-636,
does not return); `format` and `from_str_nonconst` do not panic. If this call to
`with_transaction` returns an error, its cause chain is stable and
terminates, and the outer String context preserves its root.
Intent: doc comment database.rs:2009-2011, the struct database.rs:823-827 (no method assigns `gc`
or `perboot`) and the test `test_insert_and_load_certificate_entry_domain_app`
(database/tests.rs:565-598). -/
theorem store_new_certificate_transaction (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (cert : Slice Std.U8) (km_uuid : database.Uuid) (a : String)
    (w : Option watchdog_rs.WatchPoint)
    (r0 : core.result.Result database.KeyIdGuard anyhow.Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (halias : key.alias = some a) (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hblob : key.blob = none)
    (hfirst : TxFirstAttempt walks code begin commit drops newCertFn
      (key.domain, key.nspace, key_type, km_uuid, cert, a)
      self (database.TransactionBehavior.Immediate (toStr "TX_store_new_certificate")) r0)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard)
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction newCertFn self
        (.Immediate (toStr "TX_store_new_certificate"))
        (key.domain, key.nspace, key_type, km_uuid, cert, a) =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result database.KeyIdGuard anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.store_new_certificate self key key_type cert km_uuid =
      ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1 := by
  have _ := hwdrop
  have hc := hwt.2.2.1 self (.Immediate (toStr "TX_store_new_certificate"))
    (key.domain, key.nspace, key_type, km_uuid, cert, a) hconn
  obtain ⟨fmt, hf⟩ := hargs (toStr "keystore2/src/database.rs:2055")
  obtain ⟨message, hm⟩ := hfmt fmt
  have hmethod : database.KeystoreDB.store_new_certificate self key key_type cert km_uuid =
      (do
        let (r, db) ← database.KeystoreDB.with_transaction newCertFn self
          (.Immediate (toStr "TX_store_new_certificate"))
          (key.domain, key.nspace, key_type, km_uuid, cert, a)
        let fmt ← core.fmt.Arguments.from_str_nonconst (toStr "keystore2/src/database.rs:2055")
        let msg ← alloc.fmt.format fmt
        let msg' ← core.hint.must_use msg
        let r' ← Keystore2Verify.SpecStyle.stringCtx r msg'
        ok (r', db)) := by
    unfold database.KeystoreDB.store_new_certificate
    simp only [hwatch, bind_ok, halias]
    split
    · rw [hblob]
    · rw [hblob]
    · rename_i h0 h2
      rcases hdom with hd | hd
      · exact False.elim (h0 hd)
      · exact False.elim (h2 hd)
  rw [hmethod] at hret
  cases ht : database.KeystoreDB.with_transaction newCertFn self
      (.Immediate (toStr "TX_store_new_certificate"))
      (key.domain, key.nspace, key_type, km_uuid, cert, a) with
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
      simp only [ht, hf, hm, bind_ok, uncurry_apply_pair, core.hint.must_use] at hret
      simp only [Keystore2Verify.SpecStyle.stringCtx, hx, bind_ok, Result.ok.injEq,
        Prod.mk.injEq] at hret
      obtain ⟨hre, hdb⟩ := hret
      subst r1
      subst self1
      exact ⟨⟨fun x h => hh.1 x h, fun e h => (hh.2 e h).elim fun _ h' => by cases h'.1⟩, hd⟩
    | Err e =>
      obtain ⟨e', hx, he⟩ := hctx.2 e message (hwalk e db ht)
      simp only [ht, hf, hm, bind_ok, uncurry_apply_pair, core.hint.must_use] at hret
      simp only [Keystore2Verify.SpecStyle.stringCtx, hx, bind_ok, Result.ok.injEq,
        Prod.mk.injEq] at hret
      obtain ⟨hre, hdb⟩ := hret
      subst r1
      subst self1
      refine ⟨⟨(fun x h => by cases hh.1 x h), fun x h => ?_⟩, hd⟩
      obtain ⟨y, hy, hr⟩ := hh.2 x h
      cases hy
      exact ⟨e', rfl, he.trans hr⟩

/-- dropped effect: key-id lock release (a `KeyIdGuard` that the closure took is dropped while the
panic unwinds, database.rs:629-636) and the rollback of the transaction when it is dropped; the
model does not represent these drops (idealisations I1, I2).
conditional: an accepted descriptor (alias `a`, domain `APP` or `SELINUX`, no blob). When the
transaction `TX_store_new_certificate` starts with `tx`, the watch point of `with_transaction` and
its drop return, and the transaction closure fails with `err` on `tx` (a panic, for example of
`KeyMetaData::new`), the call fails with
`err`: the panic is passed on. Hypotheses: `watch` returns, and the drop of its watch point, which
runs while the panic unwinds, returns (`WatchDropReturns drops w`); the contract for
`with_transaction`, and the connection of `self` is one of keystore2 (`KeystoreConn stock`); the
start of the transaction (`begin`), its watch point (`TxWatchReturns`), the drop of the transaction
while the panic unwinds (`dropsTx tx`: it rolls back, and a run in which it blocks forever does not
fail) and the failure of the closure.
Intent: the code database.rs:2031-2055 (neither `with_transaction` nor `store_new_certificate`
catches a panic of the closure). -/
theorem store_new_certificate_transaction_fails (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (cert : Slice Std.U8) (km_uuid : database.Uuid) (a : String)
    (w : Option watchdog_rs.WatchPoint) (tx : rusqlite.transaction.Transaction) (err : Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (halias : key.alias = some a) (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hblob : key.blob = none)
    (hbegin : begin self
      (database.TransactionBehavior.Immediate (toStr "TX_store_new_certificate")) = .Ok tx)
    (htw : TxWatchReturns drops
      (database.TransactionBehavior.Immediate (toStr "TX_store_new_certificate")))
    (hdtx : dropsTx tx)
    (hfail : newCertFn.call (key.domain, key.nspace, key_type, km_uuid, cert, a) tx = fail err) :
    database.KeystoreDB.store_new_certificate self key key_type cert km_uuid = fail err := by
  have hmethod : database.KeystoreDB.store_new_certificate self key key_type cert km_uuid =
      (do
        let (r, db) ← database.KeystoreDB.with_transaction newCertFn self
          (.Immediate (toStr "TX_store_new_certificate"))
          (key.domain, key.nspace, key_type, km_uuid, cert, a)
        let fmt ← core.fmt.Arguments.from_str_nonconst (toStr "keystore2/src/database.rs:2055")
        let msg ← alloc.fmt.format fmt
        let msg' ← core.hint.must_use msg
        let r' ← Keystore2Verify.SpecStyle.stringCtx r msg'
        ok (r', db)) := by
    unfold database.KeystoreDB.store_new_certificate
    simp only [hwatch, bind_ok, halias]
    split
    · rw [hblob]
    · rw [hblob]
    · rename_i h0 h2
      rcases hdom with hd | hd
      · exact False.elim (h0 hd)
      · exact False.elim (h2 hd)
  have _ := hwdrop
  have hf := (hwt.2.2.1 self (.Immediate (toStr "TX_store_new_certificate"))
    (key.domain, key.nspace, key_type, km_uuid, cert, a) hconn).2.2.2 tx err hbegin htw hdtx hfail
  rw [hmethod, hf]
  simp

end Keystore2Verify.DatabaseKeystoreDb

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
  renaming INVALID_ARGUMENT → invalidArgument
open database.KeystoreDB.store_new_certificate.closure.Insts renaming
  CoreOpsFunctionFnTupleShared6TransactionResultPairBoolKeyIdGuardError → newCertFn

/-- **Spec theorem for
`keystore2::database::{keystore2::database::KeystoreDB}::store_new_certificate`**

conditional: covers both rejected and accepted key descriptors. A descriptor without an alias,
with an alias and a domain that is neither `APP` (0) nor `SELINUX` (2), or with an alias, the
domain `APP` or `SELINUX` and a blob, is rejected before any transaction starts (`Err` whose root
cause is `Rc INVALID_ARGUMENT`, database unchanged). An accepted descriptor (alias `a`, domain
`APP` or `SELINUX`, no blob) runs the immediate transaction `TX_store_new_certificate`, producing
`ContextOutcome root r0 res ∧ DbFrame self db1` for any `WithTransactionContract`, `KeystoreConn`,
`TxFirstAttempt`, walked error set, and `AnyWalkedCtxSpec`.
Hypotheses: `watch` returns `w` and its drop returns (`WatchDropReturns drops w`); `format` and
`from_str_nonconst` do not panic; on rejected descriptors `KsErrCtxSpec`; on accepted descriptors
a witnessing transaction contract, connection, first-attempt trace, walked error bound, and
walked context assumption.
message text not specified (idealisation I6)
Intent: the check database.rs:2021-2030 and the transaction database.rs:2031-2055. -/
@[step]
theorem store_new_certificate_spec (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (cert : Slice Std.U8) (km_uuid : database.Uuid)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hrej : (key.alias = none ∨ (key.domain ≠ 0#i32 ∧ key.domain ≠ 2#i32) ∨
      key.blob ≠ none) → KsErrCtxSpec root database.KeyIdGuard)
    (hacc : ∀ a, key.alias = some a → (key.domain = 0#i32 ∨ key.domain = 2#i32) →
      key.blob = none →
      ∃ (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
        (begin : database.KeystoreDB → database.TransactionBehavior →
          core.result.Result rusqlite.transaction.Transaction anyhow.Error)
        (commit : TxCommit) (dropsTx : rusqlite.transaction.Transaction → Prop)
        (stock : rusqlite.Connection → Prop)
        (r0 : core.result.Result database.KeyIdGuard anyhow.Error),
        WithTransactionContract walks code begin commit drops dropsTx stock root ∧
        KeystoreConn stock self.conn ∧
        TxFirstAttempt walks code begin commit drops newCertFn
          (key.domain, key.nspace, key_type, km_uuid, cert, a)
          self (database.TransactionBehavior.Immediate (toStr "TX_store_new_certificate")) r0 ∧
        database.KeystoreDB.with_transaction newCertFn self
          (.Immediate (toStr "TX_store_new_certificate"))
          (key.domain, key.nspace, key_type, km_uuid, cert, a)
          ⦃ ((r : core.result.Result database.KeyIdGuard anyhow.Error),
            (_db1 : database.KeystoreDB)) => ∀ e, r = .Err e → walks e ⦄ ∧
        ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard) :
    store_new_certificate self key key_type cert km_uuid ⦃
        ((res : core.result.Result database.KeyIdGuard anyhow.Error),
          (db1 : database.KeystoreDB)) =>
      ((key.alias = none ∨ (key.domain ≠ 0#i32 ∧ key.domain ≠ 2#i32) ∨ key.blob ≠ none) →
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
          TxFirstAttempt walks code begin commit drops newCertFn
            (key.domain, key.nspace, key_type, km_uuid, cert, a)
            self (database.TransactionBehavior.Immediate (toStr "TX_store_new_certificate")) r0 →
          (∀ (e : anyhow.Error) (db' : database.KeystoreDB),
            database.KeystoreDB.with_transaction newCertFn self
              (.Immediate (toStr "TX_store_new_certificate"))
              (key.domain, key.nspace, key_type, km_uuid, cert, a) = ok (.Err e, db') →
            walks e) →
          ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard →
          ContextOutcome root r0 res ∧ DbFrame self db1) ⦄ := by
  by_cases hk : key.alias = none ∨ (key.domain ≠ 0#i32 ∧ key.domain ≠ 2#i32) ∨ key.blob ≠ none
  · have hstep := store_new_certificate_spec_rejected root self key key_type cert
      km_uuid w hwatch drops hwdrop hk hfmt hargs (hrej hk)
    obtain ⟨⟨res, db1⟩, hres, hpost⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hstep
    apply Keystore2Verify.SpecStyle.spec_of_ok hres
    refine ⟨fun _ => hpost, ?_⟩
    intro a ha hd hb
    exfalso
    rcases hk with h | h | h
    · rw [ha] at h; cases h
    · rcases hd with hd | hd
      · exact h.1 hd
      · exact h.2 hd
    · exact h hb
  · push Not at hk
    obtain ⟨hne_alias, hdom_imp, hblob⟩ := hk
    cases ha : key.alias with
    | none => exact False.elim (hne_alias ha)
    | some a =>
      have hdom : key.domain = 0#i32 ∨ key.domain = 2#i32 := by
        by_cases h0 : key.domain = 0#i32
        · exact Or.inl h0
        · exact Or.inr (hdom_imp h0)
      obtain ⟨walks0, code0, begin0, commit0, dropsTx0, stock0, r0,
        _hwt0, _hconn0, _hfirst0, htx0, hctx0⟩ := hacc a ha hdom hblob
      obtain ⟨⟨r, db1⟩, hteq, hwalk0⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp htx0
      obtain ⟨fmt, hf⟩ := hargs (toStr "keystore2/src/database.rs:2055")
      obtain ⟨msg, hm⟩ := hfmt fmt
      have hmethod :
          store_new_certificate self key key_type cert km_uuid =
          (do
            let (r, db) ← database.KeystoreDB.with_transaction newCertFn self
              (.Immediate (toStr "TX_store_new_certificate"))
              (key.domain, key.nspace, key_type, km_uuid, cert, a)
            let fmt ← core.fmt.Arguments.from_str_nonconst
              (toStr "keystore2/src/database.rs:2055")
            let msg ← alloc.fmt.format fmt
            let msg' ← core.hint.must_use msg
            let r' ← Keystore2Verify.SpecStyle.stringCtx r msg'
            ok (r', db)) := by
        unfold store_new_certificate
        simp only [hwatch, bind_ok, ha]
        split
        · rw [hblob]
        · rw [hblob]
        · rename_i h0 h2
          rcases hdom with hd | hd
          · exact False.elim (h0 hd)
          · exact False.elim (h2 hd)
      have hret_ex : ∃ res,
          store_new_certificate self key key_type cert km_uuid =
            ok (res, db1) := by
        cases r with
        | Ok v =>
          refine ⟨.Ok v, ?_⟩
          rw [hmethod, hteq]
          simp only [bind_ok, uncurry_apply_pair, hf, hm, core.hint.must_use,
            Keystore2Verify.SpecStyle.stringCtx, hctx0.1 (Or.inl rfl) v msg]
        | Err e =>
          obtain ⟨e', hx, _⟩ := hctx0.2 e msg (hwalk0 e rfl)
          refine ⟨.Err e', ?_⟩
          rw [hmethod, hteq]
          simp only [bind_ok, uncurry_apply_pair, hf, hm, core.hint.must_use,
            Keystore2Verify.SpecStyle.stringCtx, hx]
      obtain ⟨res, hret⟩ := hret_ex
      apply Keystore2Verify.SpecStyle.spec_of_ok hret
      refine ⟨?_, ?_⟩
      · intro hbad
        exfalso
        rcases hbad with h | h | h
        · cases h
        · rcases hdom with hd | hd
          · exact h.1 hd
          · exact h.2 hd
        · exact h hblob
      · intro a' ha' hdom' hblob' walks code begin commit dropsTx stock r0'
          hwt hconn hfirst hwalk hctx
        cases ha'
        exact store_new_certificate_transaction root walks code begin commit drops dropsTx
          stock self key key_type cert km_uuid a w r0' hwt hwatch hwdrop hconn
          ha hdom' hblob' hfirst hfmt hargs hctx hwalk res db1 hret

end keystore2.database.KeystoreDB
