/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Utils
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorem for `keystore2::utils::ui_opts_2_compat`

`ui_opts_2_compat` converts the UI option flags of the APC AIDL interface into the flags of the
compatibility module for the protected confirmation service.

Source: "keystore2/src/utils.rs"
-/

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open Keystore2Verify.Utils

/-- **Spec theorem for `keystore2::utils::ui_opts_2_compat`**

conditional: `ui_opts_2_compat` returns the struct whose field `inverted` is `true` exactly when
`opt` has the bit of `FLAG_UI_OPTION_INVERTED` (1) set, and whose field `magnified` is `true`
exactly when `opt` has the bit of `FLAG_UI_OPTION_MAGNIFIED` (2) set. Negative `opt` count as bit
patterns. Hypothesis: the values of the two constants (`UiOptionFlagsSpec`).
Intent: the doc comment utils.rs:538-540 (the UI option flags of the APC AIDL as the flags of the
compatibility module) and the code utils.rs:543-544 (`(opt & FLAG_UI_OPTION_INVERTED) != 0`, and
the same for `FLAG_UI_OPTION_MAGNIFIED`). -/
@[step]
theorem ui_opts_2_compat_spec (opt : Std.I32) (hf : UiOptionFlagsSpec) :
    ui_opts_2_compat opt ⦃ (result : keystore2_apc_compat.ApcCompatUiOptions) =>
      (result.inverted = true ↔ (opt &&& 1#i32) ≠ 0#i32) ∧
      (result.magnified = true ↔ (opt &&& 2#i32) ≠ 0#i32) ⦄ := by
  rcases hf with ⟨hi, hm⟩
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hi
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hm
  unfold ui_opts_2_compat
  step*
  have hi1 : i1 = opt &&& 1#i32 := IScalar.val_eq_imp _ _ (by rw [i1_post, i_post])
  have hi3 : i3 = opt &&& 2#i32 := IScalar.val_eq_imp _ _ (by rw [i3_post, i2_post])
  simp only [hi1, hi3, bne_iff_ne, ne_eq, and_self]

end keystore2.utils
