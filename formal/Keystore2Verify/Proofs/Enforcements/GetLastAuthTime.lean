/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.Database.AuthTokenEntry
import Keystore2Verify.Proofs.Enforcements.FindAuthToken

/-!
# Spec theorems for `Enforcements::get_last_auth_time`

`get_last_auth_time` returns the time at which the latest token for a secure user ID and an
authenticator type was received, or `None` when no token matches. The primary `@[step]` spec
(`get_last_auth_time_spec`) obtains the search equation from `find_auth_token_spec`,
`get_last_auth_time_predicate`, and `AuthTokenEntry.satisfies_spec`, and delegates the `Option.map`
receipt-time projection to `get_last_auth_time_of_find`; `get_last_auth_time_of_find` and search
failure (`get_last_auth_time_search_fails`) stay as plain theorems.

Source: "keystore2/src/enforcements.rs"
-/

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open enforcements.Enforcements.get_last_auth_time.closure.Insts renaming
  CoreOpsFunctionFnTupleShared2AuthTokenEntryBool → lastAuthPredicate

/-- conditional: if the search for a token that satisfies `(sid, auth_type)` fails with `er` (a
panic when the thread-local database cannot be accessed or when its cell is mutably borrowed),
`get_last_auth_time` fails with `er`. Hypothesis: the outcome of `find_auth_token` with the
predicate for `sid` and `auth_type`.
Intent: enforcements.rs:846; the failure of the search is passed on. -/
theorem get_last_auth_time_search_fails (self : enforcements.Enforcements)
    (sid : utils.SecureUserId) (auth_type : AuthType) (er : Error)
    (hfind : enforcements.Enforcements.find_auth_token lastAuthPredicate (sid, auth_type)
      = fail er) :
    enforcements.Enforcements.get_last_auth_time self sid auth_type = fail er := by
  simp [enforcements.Enforcements.get_last_auth_time, hfind]

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::Enforcements}::get_last_auth_time`**

conditional: if the search for a token that satisfies `(sid, auth_type)` returns `o`,
`get_last_auth_time` returns the time at which the entry of `o` was received: `None` when the
search finds nothing, and `Some e.time_received` when it finds the entry `e`. Hypothesis: the
outcome of `find_auth_token` with the predicate for `sid` and `auth_type` is `o`.
Intent: the doc comment of `get_last_auth_time`, enforcements.rs:839. -/
theorem get_last_auth_time_of_find (self : enforcements.Enforcements) (sid : utils.SecureUserId)
    (auth_type : AuthType) (o : Option database.AuthTokenEntry)
    (hfind : enforcements.Enforcements.find_auth_token lastAuthPredicate (sid, auth_type) = ok o) :
    enforcements.Enforcements.get_last_auth_time self sid auth_type
      ⦃ (result : Option database.BootTime) =>
        result = o.map (fun e => e.time_received) ⦄ := by
  unfold enforcements.Enforcements.get_last_auth_time
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hfind as ⟨o', ho'⟩
  subst ho'
  cases o' with
  | none =>
    unfold core.option.Option.map
    step*
    rfl
  | some e =>
    open enforcements.Enforcements.get_last_auth_time.closure_1.Insts in
    unfold core.option.Option.map
    dsimp only
    unfold CoreOpsFunctionFnOnceTupleAuthTokenEntryBootTime.call_once
      database.AuthTokenEntry.impl.time_received
    step*
    rfl

end Keystore2Verify.Enforcements

namespace keystore2.enforcements.Enforcements
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Enforcements
open Keystore2Verify.ExternalsMore Keystore2Verify.DatabaseKeystoreDb
open std.thread.local
open get_last_auth_time.closure.Insts renaming
  CoreOpsFunctionFnTupleShared2AuthTokenEntryBool → lastAuthPredicate
open core.cell.Ref.Insts.CoreOpsDerefDeref renaming deref → refDeref
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open database.AuthTokenEntry.satisfies.closure.Insts renaming
  CoreOpsFunctionFnMutTupleShared0SecureUserIdBool → satisfiesFnMut

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::Enforcements}::get_last_auth_time`**

boundary(Arc::deref, PerbootDB::find_auth_token_entry): the statement pins the per-boot state `pd`
behind the shared `Arc` of the thread-local database `kd`, and reads the process-wide token set
through `tokens` (one read, idealisation I3). `PerbootDB::find_auth_token_entry` is left opaque by
extraction, so the search property (`None` vs. newest matching entry) comes from its contract
(`FindAuthTokenEntryContract tokens`) via `find_auth_token_spec` (with
`find_auth_token_closure_search` as a parallel result about the inner closure),
`get_last_auth_time_predicate`, and `AuthTokenEntry.satisfies_spec`. The proof obtains the search
equation from `find_auth_token_spec` and delegates the receipt-time projection to
`get_last_auth_time_of_find` (so `get_last_auth_time_spec` depends on `get_last_auth_time_of_find`,
not the other way round).
conditional: for the token set `tokens pd` that the search reads, `get_last_auth_time` returns
`None` exactly when no stored token matches `(sid, auth_type)` (either `userId = sid` or
`authenticatorId = sid`, and `auth_type &&& authenticatorType ≠ 0`), and `Some t` only when `t` is
the `time_received` of a matching stored token whose receipt time is maximal among all matching
tokens in `tokens pd`.
Hypotheses: `DbWithSpec cell`, outcomes of `globals::DB`, `cell lk`, `RefCell::borrow`,
`Ref::deref`, and `Arc::deref`, `FindAuthTokenEntryContract tokens`, and `IterAnySpec` for the
`AuthTokenEntry::satisfies` closure.
Intent: the doc comment of `get_last_auth_time`, enforcements.rs:839, and enforcements.rs:840-849.
-/
@[step]
theorem get_last_auth_time_spec (self : Enforcements) (sid : utils.SecureUserId)
    (auth_type : AuthType)
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (lk : LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB)
    (r : core.cell.Ref database.KeystoreDB)
    (kd : database.KeystoreDB)
    (pd : database.perboot.PerbootDB)
    (tokens : database.perboot.PerbootDB → List database.AuthTokenEntry)
    (hdb : globals.DB = ok lk)
    (hcell : cell lk = some c)
    (hb : core.cell.RefCell.borrow c = ok r)
    (hd : refDeref r = ok kd)
    (hpd : arcDeref alloc.alloc.Global kd.perboot = ok pd)
    (hfind : FindAuthTokenEntryContract tokens)
    (hany : Keystore2Verify.Database.IterAnySpec satisfiesFnMut) :
    get_last_auth_time self sid auth_type ⦃ (result : Option database.BootTime) =>
      (result = none ↔ ∀ x ∈ tokens pd,
        ¬ ((sid = x.auth_token.userId ∨ sid = x.auth_token.authenticatorId) ∧
          (auth_type &&& x.auth_token.authenticatorType) ≠ 0#i32)) ∧
      ∀ t, result = some t →
        ∃ x ∈ tokens pd,
          (sid = x.auth_token.userId ∨ sid = x.auth_token.authenticatorId) ∧
          (auth_type &&& x.auth_token.authenticatorType) ≠ 0#i32 ∧
          x.time_received = t ∧
          ∀ y ∈ tokens pd,
            (sid = y.auth_token.userId ∨ sid = y.auth_token.authenticatorId) →
            (auth_type &&& y.auth_token.authenticatorType) ≠ 0#i32 →
            y.time_received.val ≤ t.val ⦄ := by
  have hpred : ∀ x : database.AuthTokenEntry,
      ∃ b, lastAuthPredicate.call (sid, auth_type) x = ok b ∧
        (b = true ↔
          (sid = x.auth_token.userId ∨ sid = x.auth_token.authenticatorId) ∧
          (auth_type &&& x.auth_token.authenticatorType) ≠ 0#i32) := by
    intro x
    rw [get_last_auth_time_predicate]
    obtain ⟨b, hb_eq, hb_iff⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (database.AuthTokenEntry.satisfies_spec x
        (Array.to_slice (Array.make 1#usize [sid])) auth_type hany)
    refine ⟨b, hb_eq, hb_iff.trans ?_⟩
    change (∃ sid_1 ∈ [sid],
      (sid_1 = x.auth_token.userId ∨ sid_1 = x.auth_token.authenticatorId) ∧
      (auth_type &&& x.auth_token.authenticatorType) ≠ 0#i32) ↔ _
    simp only [List.mem_singleton, exists_eq_left]
  have htot : ∀ x ∈ tokens pd, ∃ b, lastAuthPredicate.call (sid, auth_type) x = ok b :=
    fun x _ => let ⟨b, hb_eq, _⟩ := hpred x; ⟨b, hb_eq⟩
  have htrue : ∀ x, lastAuthPredicate.call (sid, auth_type) x = ok true ↔
      (sid = x.auth_token.userId ∨ sid = x.auth_token.authenticatorId) ∧
      (auth_type &&& x.auth_token.authenticatorType) ≠ 0#i32 := by
    intro x
    obtain ⟨b, hb_eq, hb_iff⟩ := hpred x
    rw [hb_eq]
    constructor
    · intro h
      exact hb_iff.mp (Result.ok_injective h)
    · intro h
      rw [hb_iff.mpr h]
  have hfalse : ∀ x, lastAuthPredicate.call (sid, auth_type) x = ok false ↔
      ¬ ((sid = x.auth_token.userId ∨ sid = x.auth_token.authenticatorId) ∧
        (auth_type &&& x.auth_token.authenticatorType) ≠ 0#i32) := by
    intro x
    obtain ⟨b, hb_eq, hb_iff⟩ := hpred x
    rw [hb_eq]
    cases b with
    | false =>
      simp only [true_iff]
      intro hm
      exact Bool.false_ne_true (hb_iff.mpr hm)
    | true =>
      simp only [ok.injEq, Bool.true_eq_false, false_iff, not_not]
      exact hb_iff.mp rfl
  obtain ⟨o, hfind_eq, hnone, hsome⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
    (find_auth_token_spec lastAuthPredicate (sid, auth_type) AuthTokenPredicate.bySid
      cell hwith lk c r kd pd tokens hdb hcell hb hd hpd hfind htot)
  refine WP.spec_mono (get_last_auth_time_of_find self sid auth_type o hfind_eq) ?_
  intro result hres
  subst hres
  cases o with
  | none =>
    refine ⟨⟨fun _ x hx => (hfalse x).mp (hnone.mp rfl x hx), fun _ => rfl⟩, ?_⟩
    intro t ht
    cases ht
  | some e =>
    obtain ⟨he_mem, he_true, he_max⟩ := hsome e rfl
    obtain ⟨he_sid, he_ty⟩ := (htrue e).mp he_true
    refine ⟨⟨fun h => (Option.some_ne_none _ h).elim,
      fun hall => absurd ⟨he_sid, he_ty⟩ (hall e he_mem)⟩, ?_⟩
    intro t ht
    cases ht
    refine ⟨e, he_mem, he_sid, he_ty, rfl, fun y hy hys hyt => ?_⟩
    exact he_max y hy ((htrue y).mpr ⟨hys, hyt⟩)

end keystore2.enforcements.Enforcements
