/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Error
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `keystore2::error::Error::from` (`PostProcessorError`)

`From<PostProcessorError> for Error` wraps the status of the post-processor error in the
`BinderTransaction` variant of `Error`.

Source: "keystore2/src/error.rs"
-/

namespace keystore2.error.Error.Insts.CoreConvertFromPostProcessorError
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::error::{impl
core::convert::From<postprocessor_client::PostProcessorError> for keystore2::error::Error}::from`**

exact: `Error::from` of a `PostProcessorError` returns the `BinderTransaction` variant that
wraps its status. -/
@[step]
theorem from_spec (e : postprocessor_client.PostProcessorError) :
    «from» e ⦃ (result : error.Error) =>
      result = error.Error.BinderTransaction e ⦄ := by
  unfold «from»
  step*

end keystore2.error.Error.Insts.CoreConvertFromPostProcessorError
