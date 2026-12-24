/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `keystore2::database::KeystoreDB::find_auth_token_entry`

`find_auth_token_entry` returns the newest auth token of the per-boot token set that a predicate
accepts, or `None` when the predicate accepts no token.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open alloc.sync.Arc.Insts.CoreOpsDerefDeref renaming deref → arcDeref
open core.ops.function renaming Fn → FnTrait

/-- **Spec theorem for
`keystore2::database::{keystore2::database::KeystoreDB}::find_auth_token_entry`**

boundary(Arc::deref, PerbootDB::find_auth_token_entry): the statement pins the per-boot state `pd`
behind the shared `Arc` of the database (the model shows no contents of an `Arc`); the token set in
it is process-wide state that the statement reads through `tokens` (one read, idealisation I3).
`PerbootDB::find_auth_token_entry` is left opaque by extraction, so the search property below
(`None` vs. newest matching `Some x`) comes directly from its contract
(`FindAuthTokenEntryContract tokens`); only the `Arc::deref` step is proved from extracted code.
conditional: when the predicate returns a `Bool` on every token of the per-boot state,
`find_auth_token_entry` returns some `o`; `o` is `None` exactly when the predicate returns `false`
on every token of the per-boot state, and `o = Some x` means that `x` is a token on which the
predicate returns `true` and that no token on which it returns `true` has a later `time_received`
(tokens with the same time are allowed). Hypotheses: `deref` of the shared state returns `pd`; the
predicate is one that keystore2 passes (`AuthTokenPredicate`: it reads fields of the entry only, so
a clone gives the same answer); the contract for opaque `PerbootDB::find_auth_token_entry`
(`FindAuthTokenEntryContract tokens`), with the observation `tokens` of the token set it reads; the
predicate returns a `Bool` on every token of `tokens pd`.
Intent: doc comment database.rs:3024 ("Find the newest auth token matching the given predicate") and
the test `find_auth_token_entry_returns_latest` (database/tests.rs:2522-2555), where the token
inserted last is returned although other tokens have a later token timestamp. -/
@[step]
theorem find_auth_token_entry_spec {F : Type}
    (inst : FnTrait F database.AuthTokenEntry Bool)
    (self : database.KeystoreDB) (p : F) (pd : database.perboot.PerbootDB)
    (tokens : database.perboot.PerbootDB → List database.AuthTokenEntry)
    (hp : AuthTokenPredicate inst)
    (hderef : arcDeref alloc.alloc.Global self.perboot = ok pd)
    (hfind : FindAuthTokenEntryContract tokens)
    (htot : ∀ x ∈ tokens pd, ∃ b, inst.call p x = ok b) :
    find_auth_token_entry inst self p ⦃ (result : Option database.AuthTokenEntry) =>
      (result = none ↔ ∀ x ∈ tokens pd, inst.call p x = ok false) ∧
      ∀ x, result = some x → x ∈ tokens pd ∧ inst.call p x = ok true ∧
        ∀ y ∈ tokens pd, inst.call p y = ok true →
          y.time_received.val ≤ x.time_received.val ⦄ := by
  unfold find_auth_token_entry
  have hc := hfind F inst hp
  obtain ⟨o, ho⟩ := hc.1 pd p htot
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hderef as ⟨pd', hpd'⟩
  subst pd'
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr ho as ⟨o', ho'⟩
  subst o'
  exact hc.2.1 pd p o ho

end keystore2.database.KeystoreDB
