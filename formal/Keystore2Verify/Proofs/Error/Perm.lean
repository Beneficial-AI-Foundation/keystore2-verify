/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Error
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `keystore2::error::Error::perm`

`Error::perm()` is the short hand for `Error::Rc(ResponseCode::PERMISSION_DENIED)`.

Source: "keystore2/src/error.rs"
-/

namespace keystore2.error.Error
open Aeneas Aeneas.Std Result
open Keystore2Verify

/-- **Spec theorem for `keystore2::error::{keystore2::error::Error}::perm`**

conditional: `Error::perm()` returns `Error::Rc(PERMISSION_DENIED)`, the code 6. Hypothesis:
the assumption about the `ResponseCode` constants (`KsResponseCodesSpec`).
Intent: doc comment error.rs:94 (short hand for `Error::Rc(ResponseCode::PERMISSION_DENIED)`) and
ResponseCode.aidl (`PERMISSION_DENIED = 6`). -/
@[step]
theorem perm_spec (h : ExternalsMore.KsResponseCodesSpec) :
    perm ⦃ (result : error.Error) =>
      result = error.Error.Rc 6#i32 ⦄ := by
  unfold perm
  rw [h.1]
  step*

end keystore2.error.Error
