/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Error
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `keystore2::error::Error::sys`

`Error::sys()` is the short hand for `Error::Rc(ResponseCode::SYSTEM_ERROR)`.

Source: "keystore2/src/error.rs"
-/

namespace keystore2.error.Error
open Aeneas Aeneas.Std Result
open android_system_keystore2.aidl.android.system.keystore2

/-- **Spec theorem for `keystore2::error::{keystore2::error::Error}::sys`**

exact: `Error::sys()` returns `Error::Rc` with the code 4, `ResponseCode::SYSTEM_ERROR`. -/
@[step]
theorem sys_spec :
    sys ⦃ (result : error.Error) =>
      result = error.Error.Rc 4#i32 ⦄ := by
  unfold sys
  step*
  simp [ResponseCode.ResponseCode.SYSTEM_ERROR]

end keystore2.error.Error
