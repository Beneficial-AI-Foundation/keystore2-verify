/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `DoGc`

The trait `DoGc` is implemented for `Result<T, anyhow::Error>`. Its three methods `do_gc`,
`no_gc` and `need_gc` pair a garbage-collection flag with the value of an `Ok` and pass an
`Err` on.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.core.result.ResultTError.Insts.Keystore2DatabaseDoGc
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals

/-- **Spec theorem for
`keystore2::database::{impl keystore2::database::DoGc<T> for
core::result::Result<T, anyhow::Error>}::do_gc`**

exact: `do_gc` never fails. It pairs the flag with the value of an `Ok`. An `Err` stays an
`Err` with the same root cause (`root`, the classifier of `anyhow::Error`). -/
@[step]
theorem do_gc_spec {T : Type} (self : core.result.Result T anyhow.Error) (need_gc : Bool)
    (root : anyhow.Error → ErrRoot) :
    do_gc self need_gc ⦃ (result : core.result.Result (Bool × T) anyhow.Error) =>
      match result with
      | .Ok p => self = .Ok p.2 ∧ p.1 = need_gc
      | .Err e => ∃ e', self = .Err e' ∧ root e = root e' ⦄ := by
  unfold do_gc core.result.Result.map
  dsimp only [database.DoGcResultTErrorT.do_gc.closure.Insts.CoreOpsFunctionFnOnceTupleTPairBoolT]
  unfold
    database.DoGcResultTErrorT.do_gc.closure.Insts.CoreOpsFunctionFnOnceTupleTPairBoolT.call_once
  cases self
  · step*
  · step*

/-- **Spec theorem for
`keystore2::database::{impl keystore2::database::DoGc<T> for
core::result::Result<T, anyhow::Error>}::no_gc`**

exact: `no_gc` never fails. It pairs `false` with the value of an `Ok`. An `Err` stays an
`Err` with the same root cause (`root`). -/
@[step]
theorem no_gc_spec {T : Type} (self : core.result.Result T anyhow.Error)
    (root : anyhow.Error → ErrRoot) :
    no_gc self ⦃ (result : core.result.Result (Bool × T) anyhow.Error) =>
      match result with
      | .Ok p => self = .Ok p.2 ∧ p.1 = false
      | .Err e => ∃ e', self = .Err e' ∧ root e = root e' ⦄ := by
  unfold no_gc
  step with do_gc_spec self false root
  exact result_post

/-- **Spec theorem for
`keystore2::database::{impl keystore2::database::DoGc<T> for
core::result::Result<T, anyhow::Error>}::need_gc`**

exact: `need_gc` never fails. It pairs `true` with the value of an `Ok`. An `Err` stays an
`Err` with the same root cause (`root`). -/
@[step]
theorem need_gc_spec {T : Type} (self : core.result.Result T anyhow.Error)
    (root : anyhow.Error → ErrRoot) :
    need_gc self ⦃ (result : core.result.Result (Bool × T) anyhow.Error) =>
      match result with
      | .Ok p => self = .Ok p.2 ∧ p.1 = true
      | .Err e => ∃ e', self = .Err e' ∧ root e = root e' ⦄ := by
  unfold need_gc
  step with do_gc_spec self true root
  exact result_post

end keystore2.core.result.ResultTError.Insts.Keystore2DatabaseDoGc
