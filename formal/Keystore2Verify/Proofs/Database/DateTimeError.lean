/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `DateTimeError`

The two `From` conversions that `thiserror` derives for `DateTimeError`: from a
`SystemTimeError` and from a `TryFromIntError`.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.DateTimeError.Insts.CoreConvertFromSystemTimeError
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::convert::From<std::time::SystemTimeError> for
keystore2::database::DateTimeError}::from`**

exact: `From<SystemTimeError>` never fails and wraps the error in `SystemTimeError`. -/
@[step]
theorem from_spec (source : std.time.SystemTimeError) :
    «from» source ⦃ (result : database.DateTimeError) =>
      result = .SystemTimeError source ⦄ := by
  unfold «from»
  step*

end keystore2.database.DateTimeError.Insts.CoreConvertFromSystemTimeError

namespace keystore2.database.DateTimeError.Insts.CoreConvertFromTryFromIntError
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::database::{impl core::convert::From<core::num::error::TryFromIntError> for
keystore2::database::DateTimeError}::from`**

exact: `From<TryFromIntError>` never fails and returns a `TypeConversion` error.
`TryFromIntError` is a zero-sized error in Rust (a struct around `()`), and Aeneas models it as
`Unit`: the conversion carries no data, so the statement says only which variant the result is,
and not that it depends on `source`.
Intent: the attribute `#[from]` on `DateTimeError::TypeConversion` (database.rs:406-408: a failed
integer conversion is reported as this variant). -/
@[step]
theorem from_spec (source : core.num.error.TryFromIntError) :
    «from» source ⦃ (result : database.DateTimeError) =>
      ∃ e, result = .TypeConversion e ⦄ := by
  unfold «from»
  step*
  exact ⟨(), trivial⟩

end keystore2.database.DateTimeError.Insts.CoreConvertFromTryFromIntError
