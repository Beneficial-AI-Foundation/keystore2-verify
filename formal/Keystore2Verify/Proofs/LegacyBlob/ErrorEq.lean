/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `PartialEq` of `keystore2::legacy_blob::Error`

The derived `eq` of the error type of `legacy_blob` never fails. It returns whether the two
errors are of the same variant.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.Error.Insts.CoreCmpPartialEqError
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

/-- **Spec theorem for
`keystore2::legacy_blob::{impl core::cmp::PartialEq<keystore2::legacy_blob::Error>
for keystore2::legacy_blob::Error}::eq`**

exact: `eq` never fails. It returns `true` exactly when the two errors are the same variant
(the derived comparison of the discriminants). -/
@[step]
theorem eq_spec (self other : legacy_blob.Error) :
    eq self other ⦃ (result : Bool) =>
      result = decide (errorIndex self = errorIndex other) ⦄ := by
  unfold eq read_discriminant errorIndex
  cases self <;> cases other <;> step*

end keystore2.legacy_blob.Error.Insts.CoreCmpPartialEqError
