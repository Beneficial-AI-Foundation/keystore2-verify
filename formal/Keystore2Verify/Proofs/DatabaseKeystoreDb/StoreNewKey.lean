/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.Database.DoGc
import Keystore2Verify.Proofs.Database.KeyIdGuard

/-!
# Spec theorems for `keystore2::database::KeystoreDB::store_new_key`

`store_new_key` stores a new key with an alias. It rejects a descriptor that is not valid before
the transaction starts. The closure of the transaction creates the key entry, stores the blobs,
the certificates, the parameters and the metadata, and binds the alias.

An accepted descriptor has an alias, the domain `APP` (0) or `SELINUX` (2), and no blob. Every
other descriptor returns the same error before the transaction starts (the spec theorem of the
method). An accepted descriptor goes to an immediate transaction `TX_store_new_key`
(`store_new_key_transaction`). The helpers that the closure calls are not translated, and their
SQLite effects are not modelled.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
  renaming INVALID_ARGUMENT → invalidArgument

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::store_new_key`**

conditional: a descriptor without an alias, with an alias and a domain that is neither `APP` (0)
nor `SELINUX` (2) (whatever its blob), or with an alias, the domain `APP` or `SELINUX` and a blob,
is rejected. The result is an `Err` whose root cause is the keystore2 error `Rc INVALID_ARGUMENT`,
and the database is returned unchanged. In the Rust source this path returns before
`with_transaction` is called; an accepted descriptor is `store_new_key_transaction`. Hypotheses:
`watch` returns, and so does the drop of its watch point when the method returns
(`WatchDropReturns drops w`); `format` and `from_str_nonconst` do not panic; the `context`
assumption for a keystore2 error; the descriptor is rejected.
message text not specified (idealisation I6)
Intent: the context message database.rs:1949 ("Need alias and domain must be APP or SELINUX.") of
the check database.rs:1942-1951, and the doc comment database.rs:1925-1926 (the new key is bound to
the given alias).
Intent: the context message database.rs:1949 ("Need alias and domain must be APP or SELINUX.").
Intent: the check database.rs:1942-1951, whose accepted patterns require `blob: None` (a new key
is addressed by its alias, not by a blob). -/
private theorem store_new_key_spec_rejected (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blob_info : database.BlobInfo) (cert_info : database.CertificateInfo)
    (metadata : database.KeyMetaData) (km_uuid : database.Uuid)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hkey : key.alias = none ∨ (key.domain ≠ 0#i32 ∧ key.domain ≠ 2#i32) ∨
      key.blob ≠ none)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : KsErrCtxSpec root database.KeyIdGuard) :
    store_new_key self key key_type params blob_info cert_info metadata km_uuid
        ⦃ ((res : core.result.Result database.KeyIdGuard anyhow.Error),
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
  unfold store_new_key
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

/-! The transaction closure of `store_new_key` has the spec theorem `call_spec`, which combines its
nine returning outcomes (the result `Ok` and the errors of its eight helper calls): its domain is
the union of their guards, and its post-condition gives the result of each case whose guard holds.

What the model does not observe: the translation models `set_blob_internal` as a function of its
arguments. When the superseded blob and its metadata equal the key blob and its metadata
(`blob_info.superseded_blob = some (blob_info.blob, blob_info.metadata)`,
`BlobInfo::new_with_superseded(b, m, Some((b, m)))`, database.rs:667), the two writes of
database.rs:1962-1983 are one Lean term (idealisation I3), so the translation cannot represent the
split outcome in which the first write returns `Ok ()` and the second returns `Err`. SQLite can
accept the first write and return an error (for example `SQLITE_FULL`) on the second. No statement
about the translation can describe that run, in this form or in any other. `store_new_key_spec`
therefore excludes this domain (`StoreNewKeyDistinctSupersededBlob`, premise `hdistinct`), and
`Keystore2Verify.DatabaseKeystoreDb.store_new_key_same_superseded_blob` proves the single-term
behaviour on it, both when that one write term returns `Err e` and when it returns `Ok ()` and the
remaining steps succeed. -/

namespace keystore2.database.KeystoreDB.store_new_key.closure.Insts
namespace CoreOpsFunctionFnTupleShared10TransactionResultPairBoolKeyIdGuardError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb

attribute [local step] Keystore2Verify.StepAdapters.from_residual_same_spec

@[local step]
private theorem do_gc_ok_spec {T : Type} (v : T) (need_gc : Bool) :
    core.result.ResultTError.Insts.Keystore2DatabaseDoGc.do_gc (.Ok v) need_gc
      ⦃ (res : core.result.Result (Bool × T) anyhow.Error) => res = .Ok (need_gc, v) ⦄ := by
  unfold core.result.ResultTError.Insts.Keystore2DatabaseDoGc.do_gc core.result.Result.map
  dsimp only
  unfold
    database.DoGcResultTErrorT.do_gc.closure.Insts.CoreOpsFunctionFnOnceTupleTPairBoolT.call_once
  step*

private lemma call_ok_spec (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (g : database.KeyIdGuard) (sa : Str) (b : Bool)
    (updated : rusqlite.transaction.Transaction → database.KeyIdGuard → Str → Std.I32 →
      Std.I64 → database.KeyType → Nat)
    (h : StoreNewKeyClosureOkGuard tx d ns kt u bi ci params md a g sa b updated) :
    call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃
        (result : core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      result = .Ok (b || bi.superseded_blob.isSome, g) ⦄ := by
  obtain ⟨hc, hsup, hkb, hcert, hchain, hpar, hmd, hderef, hsa, -, hreb, hG, hU, hB⟩ := h
  obtain ⟨t, ht, htv⟩ := hderef a (hsa ▸ Slice.length_ineq sa)
  obtain rfl : t = sa := (Slice.eq_iff _ _).mpr (htv.trans hsa.symm)
  simp only [ExternalsMore.ContextPreservesOkAssumption] at hG hU hB
  unfold StoreNewKeySupersededStored at hsup
  unfold StoreNewKeyCertStored at hcert
  unfold StoreNewKeyChainStored at hchain
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hc
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hkb
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hpar
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hmd
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr ht
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hreb
  have := fun x c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hG x c)
  have := fun x c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hU x c)
  have := fun x c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hB x c)
  unfold call
  repeat (step; try subst_vars; try dsimp only)
  rcases hsb : bi.superseded_blob with _ | ⟨sb, smd⟩ <;> simp only [hsb] at hsup ⊢
  · repeat (step; try subst_vars; try dsimp only)
    rcases hc1 : ci.cert with _ | c1 <;> simp only [hc1] at hcert ⊢ <;>
      (try have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hcert c1 rfl)) <;>
      (repeat (step; try subst_vars; try dsimp only)) <;>
      rcases hc2 : ci.cert_chain with _ | c2 <;> simp only [hc2] at hchain ⊢ <;>
      (try have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hchain c2 rfl)) <;>
      cases b <;> (repeat (step; try subst_vars; try dsimp only)) <;>
      (try simp only [Bool.false_eq_true, ↓reduceIte]) <;>
      (repeat (step; try subst_vars)) <;> rfl
  · have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hsup sb smd rfl)
    repeat (step; try subst_vars; try dsimp only)
    rcases hc1 : ci.cert with _ | c1 <;> simp only [hc1] at hcert ⊢ <;>
      (try have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hcert c1 rfl)) <;>
      (repeat (step; try subst_vars; try dsimp only)) <;>
      rcases hc2 : ci.cert_chain with _ | c2 <;> simp only [hc2] at hchain ⊢ <;>
      (try have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hchain c2 rfl)) <;>
      cases b <;> (repeat (step; try subst_vars; try dsimp only)) <;> rfl

private lemma call_create_err_spec (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (e : anyhow.Error)
    (h : StoreNewKeyClosureCreateErrGuard tx d ns kt u root walks e) :
    call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃
        (result : core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = root e ⦄ := by
  obtain ⟨hc, hW, hw⟩ := h
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hc
  have := fun c => (hW.2 e c hw).elim fun e' h' =>
    Keystore2Verify.SpecStyle.spec_of_ok
      (p := fun r => ∃ e', r = .Err e' ∧ root e' = root e) h'.1 ⟨e', rfl, h'.2⟩
  unfold call
  repeat (step; try subst_vars; try dsimp only)
  exact ⟨_, rfl, ‹_›⟩

private lemma call_superseded_err_spec (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (e : anyhow.Error)
    (g : database.KeyIdGuard) (dropsGuard : database.KeyIdGuard → Prop)
    (sb : Slice Std.U8) (smd : database.BlobMetaData)
    (h : StoreNewKeyClosureSupersededErrGuard tx d ns kt u bi root walks g sb smd e dropsGuard) :
    call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃
        (result : core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = root e ⦄ := by
  obtain ⟨hc, -, hsb, hset, hG, hW, hw⟩ := h
  simp only [ExternalsMore.ContextPreservesOkAssumption] at hG
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hc
  have := fun x c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hG x c)
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hset
  have := fun c => (hW.2 e c hw).elim fun e' h' =>
    Keystore2Verify.SpecStyle.spec_of_ok
      (p := fun r => ∃ e', r = .Err e' ∧ root e' = root e) h'.1 ⟨e', rfl, h'.2⟩
  unfold call
  repeat (step; try subst_vars; try dsimp only)
  simp only [hsb]
  repeat (step; try subst_vars; try dsimp only)
  exact ⟨_, rfl, ‹_›⟩

private lemma call_key_blob_err_spec (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (e : anyhow.Error)
    (g : database.KeyIdGuard) (dropsGuard : database.KeyIdGuard → Prop)
    (h : StoreNewKeyClosureKeyBlobErrGuard tx d ns kt u bi root walks g e dropsGuard) :
    call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃
        (result : core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = root e ⦄ := by
  obtain ⟨hc, -, hsup, hkb, hG, hW, hw⟩ := h
  simp only [ExternalsMore.ContextPreservesOkAssumption] at hG
  have hU := hW.1 (Or.inr rfl)
  unfold StoreNewKeySupersededStored at hsup
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hc
  have := fun x c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hG x c)
  have := fun x c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hU x c)
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hkb
  have := fun c => (hW.2 e c hw).elim fun e' h' =>
    Keystore2Verify.SpecStyle.spec_of_ok
      (p := fun r => ∃ e', r = .Err e' ∧ root e' = root e) h'.1 ⟨e', rfl, h'.2⟩
  unfold call
  repeat (step; try subst_vars; try dsimp only)
  rcases hsb : bi.superseded_blob with _ | ⟨sb, smd⟩ <;> simp only [hsb] at hsup ⊢
  · repeat (step; try subst_vars; try dsimp only)
    exact ⟨_, rfl, ‹_›⟩
  · have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hsup sb smd rfl)
    repeat (step; try subst_vars; try dsimp only)
    exact ⟨_, rfl, ‹_›⟩

private lemma call_cert_err_spec (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (e : anyhow.Error)
    (g : database.KeyIdGuard) (dropsGuard : database.KeyIdGuard → Prop) (c : alloc.vec.Vec Std.U8)
    (h : StoreNewKeyClosureCertErrGuard tx d ns kt u bi ci root walks g c e dropsGuard) :
    call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃
        (result : core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = root e ⦄ := by
  obtain ⟨hc, -, hsup, hkb, hc1, hcert, hG, hW, hw⟩ := h
  simp only [ExternalsMore.ContextPreservesOkAssumption] at hG
  have hU := hW.1 (Or.inr rfl)
  unfold StoreNewKeySupersededStored at hsup
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hc
  have := fun x c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hG x c)
  have := fun x c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hU x c)
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hkb
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hcert
  have := fun c => (hW.2 e c hw).elim fun e' h' =>
    Keystore2Verify.SpecStyle.spec_of_ok
      (p := fun r => ∃ e', r = .Err e' ∧ root e' = root e) h'.1 ⟨e', rfl, h'.2⟩
  unfold call
  repeat (step; try subst_vars; try dsimp only)
  rcases hsb : bi.superseded_blob with _ | ⟨sb, smd⟩ <;> simp only [hsb] at hsup ⊢
  · repeat (step; try subst_vars; try dsimp only)
    simp only [hc1]
    repeat (step; try subst_vars; try dsimp only)
    exact ⟨_, rfl, ‹_›⟩
  · have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hsup sb smd rfl)
    repeat (step; try subst_vars; try dsimp only)
    simp only [hc1]
    repeat (step; try subst_vars; try dsimp only)
    exact ⟨_, rfl, ‹_›⟩

private lemma call_chain_err_spec (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (e : anyhow.Error)
    (g : database.KeyIdGuard) (dropsGuard : database.KeyIdGuard → Prop) (c : alloc.vec.Vec Std.U8)
    (h : StoreNewKeyClosureChainErrGuard tx d ns kt u bi ci root walks g c e dropsGuard) :
    call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃
        (result : core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = root e ⦄ := by
  obtain ⟨hc, -, hsup, hkb, hcert, hc2, hchain, hG, hW, hw⟩ := h
  simp only [ExternalsMore.ContextPreservesOkAssumption] at hG
  have hU := hW.1 (Or.inr rfl)
  unfold StoreNewKeySupersededStored at hsup
  unfold StoreNewKeyCertStored at hcert
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hc
  have := fun x c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hG x c)
  have := fun x c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hU x c)
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hkb
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hchain
  have := fun c => (hW.2 e c hw).elim fun e' h' =>
    Keystore2Verify.SpecStyle.spec_of_ok
      (p := fun r => ∃ e', r = .Err e' ∧ root e' = root e) h'.1 ⟨e', rfl, h'.2⟩
  unfold call
  repeat (step; try subst_vars; try dsimp only)
  rcases hsb : bi.superseded_blob with _ | ⟨sb, smd⟩ <;> simp only [hsb] at hsup ⊢ <;>
    (try have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hsup sb smd rfl)) <;>
    (repeat (step; try subst_vars; try dsimp only)) <;>
    rcases hc1 : ci.cert with _ | c1 <;> simp only [hc1] at hcert ⊢ <;>
    (try have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hcert c1 rfl)) <;>
    (repeat (step; try subst_vars; try dsimp only)) <;>
    simp only [hc2] <;>
    (repeat (step; try subst_vars; try dsimp only)) <;>
    exact ⟨_, rfl, ‹_›⟩

private lemma call_params_err_spec (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (e : anyhow.Error)
    (g : database.KeyIdGuard) (dropsGuard : database.KeyIdGuard → Prop)
    (h : StoreNewKeyClosureParamsErrGuard tx d ns kt u bi ci params root walks g e dropsGuard) :
    call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃
        (result : core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = root e ⦄ := by
  obtain ⟨hc, -, hsup, hkb, hcert, hchain, hpar, hG, hW, hw⟩ := h
  simp only [ExternalsMore.ContextPreservesOkAssumption] at hG
  have hU := hW.1 (Or.inr rfl)
  unfold StoreNewKeySupersededStored at hsup
  unfold StoreNewKeyCertStored at hcert
  unfold StoreNewKeyChainStored at hchain
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hc
  have := fun x c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hG x c)
  have := fun x c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hU x c)
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hkb
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hpar
  have := fun c => (hW.2 e c hw).elim fun e' h' =>
    Keystore2Verify.SpecStyle.spec_of_ok
      (p := fun r => ∃ e', r = .Err e' ∧ root e' = root e) h'.1 ⟨e', rfl, h'.2⟩
  unfold call
  repeat (step; try subst_vars; try dsimp only)
  rcases hsb : bi.superseded_blob with _ | ⟨sb, smd⟩ <;> simp only [hsb] at hsup ⊢ <;>
    (try have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hsup sb smd rfl)) <;>
    (repeat (step; try subst_vars; try dsimp only)) <;>
    rcases hc1 : ci.cert with _ | c1 <;> simp only [hc1] at hcert ⊢ <;>
    (try have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hcert c1 rfl)) <;>
    (repeat (step; try subst_vars; try dsimp only)) <;>
    rcases hc2 : ci.cert_chain with _ | c2 <;> simp only [hc2] at hchain ⊢ <;>
    (try have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hchain c2 rfl)) <;>
    (repeat (step; try subst_vars; try dsimp only)) <;>
    exact ⟨_, rfl, ‹_›⟩

private lemma call_metadata_err_spec (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (e : anyhow.Error)
    (g : database.KeyIdGuard) (dropsGuard : database.KeyIdGuard → Prop)
    (h : StoreNewKeyClosureMetadataErrGuard tx d ns kt u bi ci params md root walks g e
      dropsGuard) :
    call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃
        (result : core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = root e ⦄ := by
  obtain ⟨hc, -, hsup, hkb, hcert, hchain, hpar, hmd, hG, hW, hw⟩ := h
  simp only [ExternalsMore.ContextPreservesOkAssumption] at hG
  have hU := hW.1 (Or.inr rfl)
  unfold StoreNewKeySupersededStored at hsup
  unfold StoreNewKeyCertStored at hcert
  unfold StoreNewKeyChainStored at hchain
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hc
  have := fun x c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hG x c)
  have := fun x c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hU x c)
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hkb
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hpar
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hmd
  have := fun c => (hW.2 e c hw).elim fun e' h' =>
    Keystore2Verify.SpecStyle.spec_of_ok
      (p := fun r => ∃ e', r = .Err e' ∧ root e' = root e) h'.1 ⟨e', rfl, h'.2⟩
  unfold call
  repeat (step; try subst_vars; try dsimp only)
  rcases hsb : bi.superseded_blob with _ | ⟨sb, smd⟩ <;> simp only [hsb] at hsup ⊢ <;>
    (try have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hsup sb smd rfl)) <;>
    (repeat (step; try subst_vars; try dsimp only)) <;>
    rcases hc1 : ci.cert with _ | c1 <;> simp only [hc1] at hcert ⊢ <;>
    (try have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hcert c1 rfl)) <;>
    (repeat (step; try subst_vars; try dsimp only)) <;>
    rcases hc2 : ci.cert_chain with _ | c2 <;> simp only [hc2] at hchain ⊢ <;>
    (try have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hchain c2 rfl)) <;>
    (repeat (step; try subst_vars; try dsimp only)) <;>
    exact ⟨_, rfl, ‹_›⟩

private lemma call_rebind_err_spec (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (e : anyhow.Error)
    (g : database.KeyIdGuard) (dropsGuard : database.KeyIdGuard → Prop) (sa : Str)
    (h : StoreNewKeyClosureRebindErrGuard tx d ns kt u bi ci params md a root walks g sa e
      dropsGuard) :
    call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃
        (result : core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = root e ⦄ := by
  obtain ⟨hc, -, hsup, hkb, hcert, hchain, hpar, hmd, hderef, hsa, hreb, hG, hU, hW, hw⟩ := h
  obtain ⟨t, ht, htv⟩ := hderef a (hsa ▸ Slice.length_ineq sa)
  obtain rfl : t = sa := (Slice.eq_iff _ _).mpr (htv.trans hsa.symm)
  simp only [ExternalsMore.ContextPreservesOkAssumption] at hG hU
  unfold StoreNewKeySupersededStored at hsup
  unfold StoreNewKeyCertStored at hcert
  unfold StoreNewKeyChainStored at hchain
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hc
  have := fun x c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hG x c)
  have := fun x c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hU x c)
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hkb
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hpar
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hmd
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr ht
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hreb
  have := fun c => (hW.2 e c hw).elim fun e' h' =>
    Keystore2Verify.SpecStyle.spec_of_ok
      (p := fun r => ∃ e', r = .Err e' ∧ root e' = root e) h'.1 ⟨e', rfl, h'.2⟩
  unfold call
  repeat (step; try subst_vars; try dsimp only)
  rcases hsb : bi.superseded_blob with _ | ⟨sb, smd⟩ <;> simp only [hsb] at hsup ⊢ <;>
    (try have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hsup sb smd rfl)) <;>
    (repeat (step; try subst_vars; try dsimp only)) <;>
    rcases hc1 : ci.cert with _ | c1 <;> simp only [hc1] at hcert ⊢ <;>
    (try have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hcert c1 rfl)) <;>
    (repeat (step; try subst_vars; try dsimp only)) <;>
    rcases hc2 : ci.cert_chain with _ | c2 <;> simp only [hc2] at hchain ⊢ <;>
    (try have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hchain c2 rfl)) <;>
    (repeat (step; try subst_vars; try dsimp only)) <;>
    exact ⟨_, rfl, ‹_›⟩

/-- **Spec theorem for
`keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{impl
core::ops::function::Fn<(&'_10 rusqlite::transaction::Transaction<'_11>,),
core::result::Result<(bool, keystore2::database::KeyIdGuard), anyhow::Error>> for
keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{closure}<'_0, '_1, '_2,
'_3, '_4, '_5, '_6, '_7, '_8, '_9>}::call`**

boundary(KeystoreDB::create_key_entry_internal, set_blob_internal, insert_keyparameter_internal,
KeyMetaData::store_in_db, rebind_alias): the statement pins the arguments and the outcome of each
helper call of the closure up to the failing one. The rows they write are SQLite state that the
model does not represent.
conditional: the transaction closure of `store_new_key`, on the domain `d`, the namespace `ns`, the
key type `kt`, the uuid `u`, the blob information `bi`, the certificate information `ci`, the
parameters, the metadata `md` and the alias `a`, in one of nine cases (`StoreNewKeyClosureDomain`);
for each case whose guard holds, the result is the one of that case (`StoreNewKeyClosurePost`).
It returns `Ok (b || superseded, g)` when every helper call returns `Ok`
(`StoreNewKeyClosureOkGuard`): `g` is the guard of the new key entry, `b` is what `rebind_alias`
returned (a key was displaced), and `superseded` says that `bi` has a superseded blob; with the
contract for `rebind_alias` (`RebindAliasFlagContract`, with the observation `updated`), `b` is true
exactly when `updated tx g sa d ns kt` is positive. The helpers are called with the new key id
`g`: the superseded blob (if any) and then the key blob, with their metadata, as `KEY_BLOB`; the
certificate as `CERT` and the chain as `CERT_CHAIN` (if any); the parameters; the metadata; and
`rebind_alias` with the alias, the domain, the namespace and the key type.
It returns an error with the root cause of the error `e` of a helper call, and no later step runs,
in eight cases: creating the key entry returns `Err e` (`StoreNewKeyClosureCreateErrGuard`), and
no other helper is called; or the key entry is created with the guard `g`, every earlier call
returns `Ok`, and then storing the superseded blob `sb` (with its metadata `smd`) as `KEY_BLOB`,
storing the key blob with its metadata as `KEY_BLOB`, storing the certificate `c` as `CERT`,
storing the chain `c` as `CERT_CHAIN`, storing the parameters, storing the metadata `md`, or
binding the alias (the bytes `sa` of `a`) to the new key returns `Err e` (one guard each, from
`StoreNewKeyClosureSupersededErrGuard` to `StoreNewKeyClosureRebindErrGuard`).
Hypotheses (in each guard): the outcomes of the helper calls up to the last one of the case;
`deref` of the alias gives `sa` (`StringDerefSpec`) when the rebind is reached; the `context`
assumptions for `anyhow::Error` at the three result types.
On the seven error paths after the key entry was created, the closure returns its error after the
creation, so the guard `g` is dropped on that path; its drop locks the mutex of the key id lock and
panics when that lock is poisoned (database.rs:629-636), which the translation does not represent
(idealisation I1): the premise `dropsGuard g` says that the drop returns, and the run in which it
panics is not stated.
Walked errors: the error `e` of the failing call has a cause chain that can be walked
(`walks e`, the domain of `AnyWalkedStrCtxSpec`); the `context` calls before it keep an
`Ok` (`AnyStrCtxPreservesOkSpec`).
message text not specified (idealisation I6)
Intent: doc comment database.rs:1924-1928 (the function creates a new key entry, populates the blob,
key parameter and metadata fields, rebinds the alias, and returns a hint for the garbage collector),
the comment database.rs:1957-1961 (the superseded blob is stored first so that the collector deletes
it), and the test `test_many_rebind_same_alias` (database/tests.rs:3150), which sees one live key
per alias.
Intent: the code database.rs:1953-1954 (`.context(..)?` returns at once), so that
`with_transaction` rolls the transaction back.
Intent: the code database.rs:1962-1970 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new key stays (doc comment database.rs:1924-1928).
Intent: the code database.rs:1976-1983 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new key stays (doc comment database.rs:1924-1928).
Intent: the code database.rs:1984-1987 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new key stays (doc comment database.rs:1924-1928).
Intent: the code database.rs:1988-1997 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new key stays (doc comment database.rs:1924-1928).
Intent: the code database.rs:1998-1999 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new key stays (doc comment database.rs:1924-1928).
Intent: the code database.rs:2000 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new key stays (doc comment database.rs:1924-1928).
Intent: the code database.rs:2001-2003 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new key stays (doc comment database.rs:1924-1928). -/
@[step]
theorem call_spec (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String)
    (hdom : StoreNewKeyClosureDomain tx d ns kt u bi ci params md a) :
    call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃ (result :
        core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      StoreNewKeyClosurePost tx d ns kt u bi ci params md a result ⦄ := by
  have hcall : call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃ fun _ => True ⦄ := by
    rcases hdom with ⟨g, sa, b, up, h⟩ | ⟨root, walks, e, h⟩ |
      ⟨root, walks, g, sb, smd, e, dg, h⟩ | ⟨root, walks, g, e, dg, h⟩ |
      ⟨root, walks, g, c, e, dg, h⟩ | ⟨root, walks, g, c, e, dg, h⟩ |
      ⟨root, walks, g, e, dg, h⟩ | ⟨root, walks, g, e, dg, h⟩ |
      ⟨root, walks, g, sa, e, dg, h⟩
    · step with call_ok_spec tx d ns kt u bi ci params md a g sa b up h
    · step with call_create_err_spec tx d ns kt u bi ci params md a root walks e h
    · step with call_superseded_err_spec tx d ns kt u bi ci params md a root walks e g dg sb smd h
    · step with call_key_blob_err_spec tx d ns kt u bi ci params md a root walks e g dg h
    · step with call_cert_err_spec tx d ns kt u bi ci params md a root walks e g dg c h
    · step with call_chain_err_spec tx d ns kt u bi ci params md a root walks e g dg c h
    · step with call_params_err_spec tx d ns kt u bi ci params md a root walks e g dg h
    · step with call_metadata_err_spec tx d ns kt u bi ci params md a root walks e g dg h
    · step with call_rebind_err_spec tx d ns kt u bi ci params md a root walks e g dg sa h
  step with Keystore2Verify.StepAdapters.spec_with_eq hcall as ⟨r, hr⟩
  have inj : ∀ v, call (d, ns, kt, u, bi, ci, params, md, a) tx = ok v → r = v := fun v hv => by
    simpa using hr.symm.trans hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g sa b up h
    obtain ⟨v, hv, rfl⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (call_ok_spec tx d ns kt u bi ci params md a g sa b up h)
    obtain ⟨-, -, -, -, -, -, -, -, -, hflag, hreb, -⟩ := h
    exact ⟨inj _ hv, hflag tx g sa d ns kt b hreb⟩
  · intro root walks e h
    obtain ⟨v, hv, e', rfl, hroot⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (call_create_err_spec tx d ns kt u bi ci params md a root walks e h)
    exact ⟨e', inj _ hv, hroot⟩
  · intro root walks g sb smd e dg h
    obtain ⟨v, hv, e', rfl, hroot⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (call_superseded_err_spec tx d ns kt u bi ci params md a root walks e g dg sb smd h)
    exact ⟨e', inj _ hv, hroot⟩
  · intro root walks g e dg h
    obtain ⟨v, hv, e', rfl, hroot⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (call_key_blob_err_spec tx d ns kt u bi ci params md a root walks e g dg h)
    exact ⟨e', inj _ hv, hroot⟩
  · intro root walks g c e dg h
    obtain ⟨v, hv, e', rfl, hroot⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (call_cert_err_spec tx d ns kt u bi ci params md a root walks e g dg c h)
    exact ⟨e', inj _ hv, hroot⟩
  · intro root walks g c e dg h
    obtain ⟨v, hv, e', rfl, hroot⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (call_chain_err_spec tx d ns kt u bi ci params md a root walks e g dg c h)
    exact ⟨e', inj _ hv, hroot⟩
  · intro root walks g e dg h
    obtain ⟨v, hv, e', rfl, hroot⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (call_params_err_spec tx d ns kt u bi ci params md a root walks e g dg h)
    exact ⟨e', inj _ hv, hroot⟩
  · intro root walks g e dg h
    obtain ⟨v, hv, e', rfl, hroot⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (call_metadata_err_spec tx d ns kt u bi ci params md a root walks e g dg h)
    exact ⟨e', inj _ hv, hroot⟩
  · intro root walks g sa e dg h
    obtain ⟨v, hv, e', rfl, hroot⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (call_rebind_err_spec tx d ns kt u bi ci params md a root walks e g dg sa h)
    exact ⟨e', inj _ hv, hroot⟩

end CoreOpsFunctionFnTupleShared10TransactionResultPairBoolKeyIdGuardError
end keystore2.database.KeystoreDB.store_new_key.closure.Insts

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.Permission (KeyDesc)
open database.KeystoreDB.store_new_key.closure.Insts renaming
  CoreOpsFunctionFnTupleShared10TransactionResultPairBoolKeyIdGuardError → newKeyFn

/-- dropped effect: key-id lock release (the drop of the `KeyIdGuard` that the closure took, when a
later step or the commit fails, database.rs:629-636) and the rollback of the transaction when it is
dropped; the model does not represent these drops (idealisations I1, I2).
conditional: an accepted descriptor (alias `a`, domain `APP` or `SELINUX`, no blob). When the first
attempt of `with_transaction` returns and is final with the result `r0` (`TxFirstAttempt`) and the
method returns `r1`, `r1` is `r0` with context messages added to an error (`ContextOutcome`). The
database returned keeps the `gc` and `perboot` of `self` (`DbFrame`); its connection is SQLite state
that the model does not represent. The transaction is run in the immediate mode `TX_store_new_key`
on the tuple of the domain, the namespace, the key type, the uuid, the blob and certificate
information, the parameters, the metadata and the alias. Hypotheses: `watch` returns, and so does
the drop of its watch point when the method returns (`WatchDropReturns drops w`); the contract for
`with_transaction`, and the connection of `self` is one of keystore2 (`KeystoreConn stock`); the
first attempt with that closure and the observations `begin`, `commit` (after the closure) and
`drops` (the drop of the watch point returns); the method returns `r1` (the contract for
`with_transaction` is stated on its returning path: a run in which the drop of a guard panics on a
poisoned key id mutex, database.rs:629-636, does not return); `format` and `from_str_nonconst` do
not panic. If this call to `with_transaction` returns an error, its cause chain is stable and
terminates, and the outer String context preserves its root. With the statements about the
closure, `r0`
is `Ok g` for the guard `g` of the new key exactly when every step ran and the transaction was
committed.
Intent: doc comment database.rs:1924-1928, the struct database.rs:823-827 (no method assigns `gc`
or `perboot`) and the test `test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508),
which loads the stored key back. -/
theorem store_new_key_transaction (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blob_info : database.BlobInfo) (cert_info : database.CertificateInfo)
    (metadata : database.KeyMetaData) (km_uuid : database.Uuid) (a : String)
    (w : Option watchdog_rs.WatchPoint)
    (r0 : core.result.Result database.KeyIdGuard anyhow.Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (halias : key.alias = some a) (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hblob : key.blob = none)
    (hfirst : TxFirstAttempt walks code begin commit drops newKeyFn
      (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a)
      self (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")) r0)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard)
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction newKeyFn self
        (.Immediate (toStr "TX_store_new_key"))
        (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a) =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result database.KeyIdGuard anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.store_new_key self key key_type params blob_info cert_info metadata
      km_uuid = ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1 := by
  have _ := hwdrop
  have hc := hwt.2.1 self (.Immediate (toStr "TX_store_new_key"))
    (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a) hconn
  obtain ⟨fmt, hf⟩ := hargs (toStr "keystore2/src/database.rs:2006")
  obtain ⟨message, hm⟩ := hfmt fmt
  have hmethod :
      database.KeystoreDB.store_new_key self key key_type params blob_info cert_info metadata
        km_uuid =
      (do
        let (r, db) ← database.KeystoreDB.with_transaction newKeyFn self
          (.Immediate (toStr "TX_store_new_key"))
          (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a)
        let fmt ← core.fmt.Arguments.from_str_nonconst (toStr "keystore2/src/database.rs:2006")
        let msg ← alloc.fmt.format fmt
        let msg' ← core.hint.must_use msg
        let r' ← Keystore2Verify.SpecStyle.stringCtx r msg'
        ok (r', db)) := by
    unfold database.KeystoreDB.store_new_key
    simp only [hwatch, bind_ok, halias]
    split
    · rw [hblob]
    · rw [hblob]
    · rename_i h0 h2
      rcases hdom with hd | hd
      · exact False.elim (h0 hd)
      · exact False.elim (h2 hd)
  rw [hmethod] at hret
  cases ht : database.KeystoreDB.with_transaction newKeyFn self
      (.Immediate (toStr "TX_store_new_key"))
      (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a) with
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
transaction `TX_store_new_key` starts with `tx`, the watch point of `with_transaction` and its drop
return, and the transaction closure fails with `err` on `tx` (a panic, for example of `rand::random`
in `insert_with_retry`, database.rs:2995-3000, when the thread's random number generator cannot be
seeded from the OS, through `create_key_entry_internal`), the call fails with `err`: the panic is
passed on. Hypotheses: `watch` returns, and the drop of its watch point, which runs while the panic
unwinds, returns (`WatchDropReturns drops w`); the contract for `with_transaction`, and the
connection of `self` is one of keystore2 (`KeystoreConn stock`); the start of the transaction
(`begin`), its watch point (`TxWatchReturns`), the drop of the transaction while the panic unwinds
(`dropsTx tx`: it rolls back, and a run in which it blocks forever does not fail) and the failure of
the closure.
Intent: the code database.rs:1952-2006 (neither `with_transaction` nor `store_new_key` catches a
panic of the closure). -/
theorem store_new_key_transaction_fails (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blob_info : database.BlobInfo) (cert_info : database.CertificateInfo)
    (metadata : database.KeyMetaData) (km_uuid : database.Uuid) (a : String)
    (w : Option watchdog_rs.WatchPoint) (tx : rusqlite.transaction.Transaction) (err : Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (halias : key.alias = some a) (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hblob : key.blob = none)
    (hbegin : begin self (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")) =
      .Ok tx)
    (htw : TxWatchReturns drops
      (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")))
    (hdtx : dropsTx tx)
    (hfail : newKeyFn.call
      (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a) tx =
        fail err) :
    database.KeystoreDB.store_new_key self key key_type params blob_info cert_info metadata
      km_uuid = fail err := by
  have hmethod :
      database.KeystoreDB.store_new_key self key key_type params blob_info cert_info metadata
        km_uuid =
      (do
        let (r, db) ← database.KeystoreDB.with_transaction newKeyFn self
          (.Immediate (toStr "TX_store_new_key"))
          (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a)
        let fmt ← core.fmt.Arguments.from_str_nonconst (toStr "keystore2/src/database.rs:2006")
        let msg ← alloc.fmt.format fmt
        let msg' ← core.hint.must_use msg
        let r' ← Keystore2Verify.SpecStyle.stringCtx r msg'
        ok (r', db)) := by
    unfold database.KeystoreDB.store_new_key
    simp only [hwatch, bind_ok, halias]
    split
    · rw [hblob]
    · rw [hblob]
    · rename_i h0 h2
      rcases hdom with hd | hd
      · exact False.elim (h0 hd)
      · exact False.elim (h2 hd)
  have _ := hwdrop
  have hf := (hwt.2.1 self (.Immediate (toStr "TX_store_new_key"))
    (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a)
    hconn).2.2.2 tx err hbegin htw hdtx hfail
  rw [hmethod, hf]
  simp

/-- boundary(KeystoreDB::set_blob_internal): the two successive writes of the key blob in the
transaction closure of `store_new_key` (database.rs:1962-1983) have the same arguments when the
superseded blob and its metadata equal the key blob and its metadata, so under idealisation I3 they
are one Lean term `set_blob_internal tx g KEY_BLOB (some blob_info.blob) (some blob_info.metadata)`
with one outcome. The statement is about that term only. It does not describe the split outcome in
which the first write returns `Ok ()` and the second returns `Err`: the translation cannot
represent it, and no statement about the translation can (`store_new_key_spec` excludes this domain
by `hdistinct`, `StoreNewKeyDistinctSupersededBlob`).
dropped effect: the drop of the entry guard `g` when the closure returns its error (a drop that
returns: `dropsGuard g`), and the rollback of the transaction (idealisations I1, I2); the rows that
the writes make are SQLite state that the model does not represent.
conditional: an accepted descriptor (alias `a`, domain `APP` or `SELINUX`, no blob) whose blob
information has the superseded blob equal to the key blob, with equal metadata
(`blob_info.superseded_blob = some (blob_info.blob, blob_info.metadata)`). The first attempt of
`with_transaction` starts a transaction `tx` on `self.conn` with its watch point returning. The
database that `store_new_key` returns keeps the `gc` and `perboot` of `self` (`DbFrame`). If the
key entry is created with guard `g` and the one write term returns `Err e` for a final error `e`
(`FinalError walks code e`, so its cause chain can be walked and it is neither SQLite busy nor
locked), the call returns an `Err e'` with the root cause of `e`. If the closure returns `Ok` (every
helper call returns `Ok`, with the one write term returning `Ok ()`), the commit succeeds and the
notification of the garbage collector returns, the call returns `Ok g`: the flag of the closure is
true because a superseded blob is present. Each arm is conditional on the outcomes of the opaque
callees of the closure, which the translation does not model. The statement does not say that the
call returns: a run that does not return is not constrained.
Hypotheses: those of `store_new_key_transaction` for an accepted descriptor (`watch` returns and so
does its drop, `format` and `from_str_nonconst` do not panic, the contract for `with_transaction`,
the connection of `self`, the begin of the first attempt on `self.conn` and its watch point, the
walked `context` assumptions, the walked error bound) and the identical superseded blob; in the
error arm the entry creation and guard drop, the one write term returning `Err e`, the `context`
assumptions for the walked error `e`, and the finality of the error of the closure; in the `Ok` arm
the guard `StoreNewKeyClosureOkGuard`, the commit returning and the notification returning.
Domain: accepted descriptors whose superseded blob equals the key blob and its metadata; call sites:
database.rs:667 (`BlobInfo::new_with_superseded`) and database.rs:1962-1983.
Intent: the code database.rs:1962-1983 (each `.context(..)?` returns the error of its write at
once, so that `with_transaction` rolls the transaction back and nothing of the new key stays), the
code database.rs:2000-2006 (the closure returns the guard of the new key after the last step), and
the doc comment database.rs:1924-1928. -/
theorem store_new_key_same_superseded_blob (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blob_info : database.BlobInfo) (cert_info : database.CertificateInfo)
    (metadata : database.KeyMetaData) (km_uuid : database.Uuid) (a : String)
    (w : Option watchdog_rs.WatchPoint) (tx : rusqlite.transaction.Transaction)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (halias : key.alias = some a) (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hblob : key.blob = none)
    (hsame : blob_info.superseded_blob = some (blob_info.blob, blob_info.metadata))
    (hbegin : begin self (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")) =
      .Ok tx)
    (htw : TxWatchReturns drops
      (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")))
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard)
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction newKeyFn self
        (.Immediate (toStr "TX_store_new_key"))
        (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a) =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result database.KeyIdGuard anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.store_new_key self key key_type params blob_info cert_info
      metadata km_uuid = ok (r1, self1)) :
    DbFrame self self1 ∧
    (∀ (g : database.KeyIdGuard) (e : anyhow.Error) (dropsGuard : database.KeyIdGuard → Prop),
      database.KeystoreDB.create_key_entry_internal tx key.domain key.nspace key_type
        km_uuid = ok (.Ok g) →
      dropsGuard g →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
        (some blob_info.blob) (some blob_info.metadata) = ok (.Err e) →
      ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard →
      ExternalsMore.AnyWalkedStrCtxSpec walks root Unit →
      FinalError walks code e →
      (∀ e1, newKeyFn.call (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info,
        params, metadata, a) tx = ok (.Err e1) → FinalError walks code e1) →
      ∃ e', r1 = .Err e' ∧ root e' = root e) ∧
    (∀ (g : database.KeyIdGuard) (sa : Str) (b : Bool)
      (updated : rusqlite.transaction.Transaction → database.KeyIdGuard → Str → Std.I32 →
        Std.I64 → database.KeyType → Nat),
      StoreNewKeyClosureOkGuard tx key.domain key.nspace key_type km_uuid blob_info cert_info
        params metadata a g sa b updated →
      commit newKeyFn (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params,
        metadata, a) tx = .Ok () →
      GcNotifyReturns self true →
      r1 = .Ok g) := by
  have _ := hwdrop
  have hc := hwt.2.1 self (.Immediate (toStr "TX_store_new_key"))
    (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a) hconn
  have hderef := hc.1 tx hbegin
  obtain ⟨fmt, hf⟩ := hargs (toStr "keystore2/src/database.rs:2006")
  obtain ⟨message, hm⟩ := hfmt fmt
  have hmethod :
      database.KeystoreDB.store_new_key self key key_type params blob_info cert_info metadata
        km_uuid =
      (do
        let (r, db) ← database.KeystoreDB.with_transaction newKeyFn self
          (.Immediate (toStr "TX_store_new_key"))
          (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a)
        let fmt ← core.fmt.Arguments.from_str_nonconst (toStr "keystore2/src/database.rs:2006")
        let msg ← alloc.fmt.format fmt
        let msg' ← core.hint.must_use msg
        let r' ← Keystore2Verify.SpecStyle.stringCtx r msg'
        ok (r', db)) := by
    unfold database.KeystoreDB.store_new_key
    simp only [hwatch, bind_ok, halias]
    split
    · rw [hblob]
    · rw [hblob]
    · rename_i h0 h2
      rcases hdom with hd | hd
      · exact False.elim (h0 hd)
      · exact False.elim (h2 hd)
  have hframe : DbFrame self self1 := by
    have hret' := hret
    rw [hmethod] at hret'
    cases ht : database.KeystoreDB.with_transaction newKeyFn self
        (.Immediate (toStr "TX_store_new_key"))
        (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a)
      with
    | vis i k => simp [ht] at hret'
    | div => simp [ht] at hret'
    | ret pair =>
      obtain ⟨r, db⟩ := pair
      change _ = ok (r, db) at ht
      have hd := hc.2.2.1 r db ht
      cases r with
      | Ok value =>
        have hx := hctx.1 (Or.inl rfl) value message
        simp only [ht, hf, hm, bind_ok, uncurry_apply_pair, core.hint.must_use] at hret'
        simp only [Keystore2Verify.SpecStyle.stringCtx, hx, bind_ok, Result.ok.injEq,
          Prod.mk.injEq] at hret'
        obtain ⟨-, hdb⟩ := hret'
        subst self1
        exact hd
      | Err e =>
        obtain ⟨e', hx, -⟩ := hctx.2 e message (hwalk e db ht)
        simp only [ht, hf, hm, bind_ok, uncurry_apply_pair, core.hint.must_use] at hret'
        simp only [Keystore2Verify.SpecStyle.stringCtx, hx, bind_ok, Result.ok.injEq,
          Prod.mk.injEq] at hret'
        obtain ⟨-, hdb⟩ := hret'
        subst self1
        exact hd
  refine ⟨hframe, ?_, ?_⟩
  · intro g e dropsGuard hcreate hdg hwrite hctxG hctxU hfinal hctxFinal
    have hguard : StoreNewKeyClosureSupersededErrGuard tx key.domain key.nspace key_type km_uuid
        blob_info root walks g blob_info.blob blob_info.metadata e dropsGuard :=
      ⟨hcreate, hdg, hsame, hwrite, hctxG, hctxU, hfinal.1⟩
    obtain ⟨v, hv, hpost⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (newKeyFn.call_spec tx key.domain key.nspace key_type km_uuid blob_info cert_info params
        metadata a (Or.inr (Or.inr (Or.inl ⟨root, walks, g, blob_info.blob, blob_info.metadata, e,
          dropsGuard, hguard⟩))))
    obtain ⟨e1, rfl, hroot⟩ := hpost.2.2.1 root walks g blob_info.blob blob_info.metadata e
      dropsGuard hguard
    have hr := (store_new_key_transaction root walks code begin commit drops dropsTx stock self
      key key_type params blob_info cert_info metadata km_uuid a w (.Err e1) hwt hwatch hwdrop
      hconn halias hdom hblob
      (Or.inr ⟨tx, hbegin, hderef, htw, Or.inl ⟨e1, hv, hctxFinal e1 hv, rfl⟩⟩) hfmt hargs
      hctx hwalk r1 self1 hret).1.2 e1 rfl
    obtain ⟨e', hr1, hr2⟩ := hr
    exact ⟨e', hr1, hr2.trans hroot⟩
  · intro g sa b updated hok hcommit hgc
    obtain ⟨v, hv, hpost⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (newKeyFn.call_spec tx key.domain key.nspace key_type km_uuid blob_info cert_info params
        metadata a (Or.inl ⟨g, sa, b, updated, hok⟩))
    have hvok := (hpost.1 g sa b updated hok).1
    rw [hsame] at hvok
    subst hvok
    simp only [Option.isSome_some, Bool.or_true] at hv
    exact (store_new_key_transaction root walks code begin commit drops dropsTx stock self key
      key_type params blob_info cert_info metadata km_uuid a w (.Ok g) hwt hwatch hwdrop hconn
      halias hdom hblob
      (Or.inr ⟨tx, hbegin, hderef, htw,
        Or.inr ⟨true, g, hv, Or.inr ⟨hcommit, hgc, rfl⟩⟩⟩)
      hfmt hargs hctx hwalk r1 self1 hret).1.1 g rfl

end Keystore2Verify.DatabaseKeystoreDb

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
  renaming INVALID_ARGUMENT → invalidArgument
open database.KeystoreDB.store_new_key.closure.Insts renaming
  CoreOpsFunctionFnTupleShared10TransactionResultPairBoolKeyIdGuardError → newKeyFn

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::store_new_key`**

conditional: covers both rejected and accepted key descriptors. A descriptor without an alias,
with an alias and a domain that is neither `APP` (0) nor `SELINUX` (2), or with an alias, the
domain `APP` or `SELINUX` and a blob, is rejected before any transaction starts (`Err` whose root
cause is `Rc INVALID_ARGUMENT`, database unchanged). An accepted descriptor (alias `a`, domain
`APP` or `SELINUX`, no blob) runs the immediate transaction `TX_store_new_key`, producing
`ContextOutcome root r0 res ∧ DbFrame self db1` for any `WithTransactionContract`, `KeystoreConn`,
`TxFirstAttempt`, walked error set, and `AnyWalkedCtxSpec`.
Hypotheses: `watch` returns `w` and its drop returns (`WatchDropReturns drops w`); `format` and
`from_str_nonconst` do not panic; on rejected descriptors `KsErrCtxSpec`; on accepted descriptors
a witnessing transaction contract, connection, first-attempt trace, walked error bound, and
walked context assumption.
Excluded: `blob_info.superseded_blob = some (blob_info.blob, blob_info.metadata)`
(`StoreNewKeyDistinctSupersededBlob`, premise `hdistinct`). The two writes of database.rs:1962-1983
then share one Lean term under idealisation I3, so the translation cannot represent the split
outcome in which the first write returns `Ok ()` and the second returns `Err`. `hdistinct` keeps
this domain out of this theorem.
`Keystore2Verify.DatabaseKeystoreDb.store_new_key_same_superseded_blob` proves the single-term
behaviour on this domain: the error arm when that write term returns `Err e`, and the `Ok` arm when
it returns `Ok ()` and the remaining steps succeed. A rejected descriptor needs no such premise:
`hdistinct` holds there vacuously.
message text not specified (idealisation I6)
Intent: the check database.rs:1942-1951 and the transaction database.rs:1952-2006. -/
@[step]
theorem store_new_key_spec (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blob_info : database.BlobInfo) (cert_info : database.CertificateInfo)
    (metadata : database.KeyMetaData) (km_uuid : database.Uuid)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hrej : (key.alias = none ∨ (key.domain ≠ 0#i32 ∧ key.domain ≠ 2#i32) ∨
      key.blob ≠ none) → KsErrCtxSpec root database.KeyIdGuard)
    (hdistinct : ∀ a, key.alias = some a → (key.domain = 0#i32 ∨ key.domain = 2#i32) →
      key.blob = none → StoreNewKeyDistinctSupersededBlob blob_info)
    (hacc : ∀ a, key.alias = some a → (key.domain = 0#i32 ∨ key.domain = 2#i32) →
      key.blob = none → StoreNewKeyDistinctSupersededBlob blob_info →
      ∃ (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
        (begin : database.KeystoreDB → database.TransactionBehavior →
          core.result.Result rusqlite.transaction.Transaction anyhow.Error)
        (commit : TxCommit) (dropsTx : rusqlite.transaction.Transaction → Prop)
        (stock : rusqlite.Connection → Prop)
        (r0 : core.result.Result database.KeyIdGuard anyhow.Error),
        WithTransactionContract walks code begin commit drops dropsTx stock root ∧
        KeystoreConn stock self.conn ∧
        TxFirstAttempt walks code begin commit drops newKeyFn
          (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a)
          self (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")) r0 ∧
        database.KeystoreDB.with_transaction newKeyFn self
          (.Immediate (toStr "TX_store_new_key"))
          (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a)
          ⦃ ((r : core.result.Result database.KeyIdGuard anyhow.Error),
            (_db1 : database.KeystoreDB)) => ∀ e, r = .Err e → walks e ⦄ ∧
        ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard) :
    store_new_key self key key_type params blob_info cert_info metadata km_uuid ⦃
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
          TxFirstAttempt walks code begin commit drops newKeyFn
            (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a)
            self (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")) r0 →
          (∀ (e : anyhow.Error) (db' : database.KeystoreDB),
            database.KeystoreDB.with_transaction newKeyFn self
              (.Immediate (toStr "TX_store_new_key"))
              (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a)
              = ok (.Err e, db') →
            walks e) →
          ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard →
          ContextOutcome root r0 res ∧ DbFrame self db1) ⦄ := by
  by_cases hk : key.alias = none ∨ (key.domain ≠ 0#i32 ∧ key.domain ≠ 2#i32) ∨ key.blob ≠ none
  · have hstep := store_new_key_spec_rejected root self key key_type params blob_info
      cert_info metadata km_uuid w hwatch drops hwdrop hk hfmt hargs (hrej hk)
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
        _hwt0, _hconn0, _hfirst0, htx0, hctx0⟩ := hacc a ha hdom hblob (hdistinct a ha hdom hblob)
      obtain ⟨⟨r, db1⟩, hteq, hwalk0⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp htx0
      obtain ⟨fmt, hf⟩ := hargs (toStr "keystore2/src/database.rs:2006")
      obtain ⟨msg, hm⟩ := hfmt fmt
      have hmethod :
          store_new_key self key key_type params blob_info cert_info metadata km_uuid =
          (do
            let (r, db) ← database.KeystoreDB.with_transaction newKeyFn self
              (.Immediate (toStr "TX_store_new_key"))
              (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a)
            let fmt ← core.fmt.Arguments.from_str_nonconst
              (toStr "keystore2/src/database.rs:2006")
            let msg ← alloc.fmt.format fmt
            let msg' ← core.hint.must_use msg
            let r' ← Keystore2Verify.SpecStyle.stringCtx r msg'
            ok (r', db)) := by
        unfold store_new_key
        simp only [hwatch, bind_ok, ha]
        split
        · rw [hblob]
        · rw [hblob]
        · rename_i h0 h2
          rcases hdom with hd | hd
          · exact False.elim (h0 hd)
          · exact False.elim (h2 hd)
      have hret_ex : ∃ res,
          store_new_key self key key_type params blob_info cert_info metadata km_uuid =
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
        exact store_new_key_transaction root walks code begin commit drops dropsTx
          stock self key key_type params blob_info cert_info metadata km_uuid a w r0'
          hwt hwatch hwdrop hconn ha hdom' hblob' hfirst hfmt hargs hctx hwalk res db1 hret

end keystore2.database.KeystoreDB
