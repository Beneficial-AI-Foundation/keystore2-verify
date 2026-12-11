import Keystore2Verify.Specs.Defs.Utils

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2

/-- conditional: `ui_opts_2_compat` returns the struct whose field `inverted` is `true` exactly when
`opt` has the bit of `FLAG_UI_OPTION_INVERTED` (1) set, and whose field `magnified` is `true`
exactly when `opt` has the bit of `FLAG_UI_OPTION_MAGNIFIED` (2) set. Negative `opt` count as bit
patterns. Hypothesis: the values of the two constants (`UiOptionFlagsSpec`).
Intent: the doc comment utils.rs:538-540 (the UI option flags of the APC AIDL as the flags of the
compatibility module) and the code utils.rs:543-544 (`(opt & FLAG_UI_OPTION_INVERTED) != 0`, and
the same for `FLAG_UI_OPTION_MAGNIFIED`). -/
theorem ui_opts_2_compat_flags (hf : UiOptionFlagsSpec) (opt : Std.I32) :
    ∃ r, utils.ui_opts_2_compat opt = ok r ∧
      (r.inverted = true ↔ (opt &&& 1#i32) ≠ 0#i32) ∧
      (r.magnified = true ↔ (opt &&& 2#i32) ≠ 0#i32) := by
  sorry

end Keystore2Verify.Utils
