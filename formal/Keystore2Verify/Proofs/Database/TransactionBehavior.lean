/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `TransactionBehavior`

`TransactionBehavior` is the way in which a transaction starts. The statements cover the
derived `clone` and the conversion into the `TransactionBehavior` of `rusqlite`.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.TransactionBehavior.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::clone::Clone for
keystore2::database::TransactionBehavior}::clone`**

exact: `clone` (a copy, since the type is `Copy`) never fails and returns its argument,
for `Deferred` and for `Immediate s`. -/
@[step]
theorem clone_spec (self : database.TransactionBehavior) :
    clone self ⦃ (result : database.TransactionBehavior) =>
      result = self ⦄ := by
  unfold clone
  cases self <;> step*

end keystore2.database.TransactionBehavior.Insts.CoreCloneClone

namespace keystore2.rusqlite.transaction.TransactionBehavior.Insts
namespace CoreConvertFromTransactionBehavior
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::convert::From<keystore2::database::TransactionBehavior> for
rusqlite::transaction::TransactionBehavior}::from`**

exact: `From<TransactionBehavior> for rusqlite::TransactionBehavior` never fails. `Deferred`
gives `Deferred`, and `Immediate s` gives `Immediate` for every `s`: the name is dropped, and
the result is never `Exclusive`. -/
@[step]
theorem from_spec (val : database.TransactionBehavior) :
    «from» val ⦃ (result : rusqlite.transaction.TransactionBehavior) =>
      (val = .Deferred → result = .Deferred) ∧
      (∀ s, val = .Immediate s → result = .Immediate) ⦄ := by
  unfold «from»
  cases val <;> step*

end CoreConvertFromTransactionBehavior
end keystore2.rusqlite.transaction.TransactionBehavior.Insts
