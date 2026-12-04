import Keystore2Verify.Specs.Defs.Utils

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2

/-! In each theorem the codes of the compatibility module are those of the stand-in
(fvs-harness/models/keystore2_apc_compat/src/lib.rs:6-11: `APC_COMPAT_ERROR_OK` is 0 up to
`APC_COMPAT_ERROR_SYSTEM_ERROR`, 5), and the result is the number of the APC `ResponseCode`, from
the assumptions about the constants of the APC interface: `ApcCompatCodesSpec` for `OK`,
`CANCELLED` and `ABORTED`, `ExternalsMore.ApcResponseCodesSpec` for `OPERATION_PENDING`, `IGNORED`
and `SYSTEM_ERROR`. -/

/-- conditional: for the code `0`, `compat_2_response_code` returns `ResponseCode::OK` of the APC
interface, the number 0. Hypothesis: the values of the constants (`ApcCompatCodesSpec`).
Intent: the doc comment utils.rs:523-525 (the response code of the compatibility module as a
`ResponseCode` of the APC AIDL) and the arm utils.rs:528. -/
theorem compat_2_response_code_ok (hc : ApcCompatCodesSpec) :
    utils.compat_2_response_code 0#u32 = ok 0#i32 := by
  sorry

/-- conditional: for the code `1`, `compat_2_response_code` returns `ResponseCode::CANCELLED` of the
APC interface, the number 1. Hypothesis: the values of the constants (`ApcCompatCodesSpec`).
Intent: the doc comment utils.rs:523-525 and the arm utils.rs:529. -/
theorem compat_2_response_code_cancelled (hc : ApcCompatCodesSpec) :
    utils.compat_2_response_code 1#u32 = ok 1#i32 := by
  sorry

/-- conditional: for the code `2`, `compat_2_response_code` returns `ResponseCode::ABORTED` of the
APC interface, the number 2. Hypothesis: the values of the constants (`ApcCompatCodesSpec`).
Intent: the doc comment utils.rs:523-525 and the arm utils.rs:530. -/
theorem compat_2_response_code_aborted (hc : ApcCompatCodesSpec) :
    utils.compat_2_response_code 2#u32 = ok 2#i32 := by
  sorry

/-- conditional: for the code `3`, `compat_2_response_code` returns
`ResponseCode::OPERATION_PENDING` of the APC interface, the number 3. Hypothesis: the values of the
constants (`ExternalsMore.ApcResponseCodesSpec`).
Intent: the doc comment utils.rs:523-525 and the arm utils.rs:531. -/
theorem compat_2_response_code_operation_pending (hc : ExternalsMore.ApcResponseCodesSpec) :
    utils.compat_2_response_code 3#u32 = ok 3#i32 := by
  sorry

/-- conditional: for the code `4`, `compat_2_response_code` returns `ResponseCode::IGNORED` of the
APC interface, the number 4. Hypothesis: the values of the constants
(`ExternalsMore.ApcResponseCodesSpec`).
Intent: the doc comment utils.rs:523-525 and the arm utils.rs:532. -/
theorem compat_2_response_code_ignored (hc : ExternalsMore.ApcResponseCodesSpec) :
    utils.compat_2_response_code 4#u32 = ok 4#i32 := by
  sorry

/-- conditional: for the code `5`, `compat_2_response_code` returns `ResponseCode::SYSTEM_ERROR` of
the APC interface, the number 5. Hypothesis: the values of the constants
(`ExternalsMore.ApcResponseCodesSpec`).
Intent: the doc comment utils.rs:523-525 and the arm utils.rs:533. -/
theorem compat_2_response_code_system_error (hc : ExternalsMore.ApcResponseCodesSpec) :
    utils.compat_2_response_code 5#u32 = ok 5#i32 := by
  sorry

/-- conditional: for every code `rc` of 6 or more, `compat_2_response_code` returns the constant
`ResponseCode::SYSTEM_ERROR`, the number 5, as for the code 5. Hypothesis: the values of the
constants (`ExternalsMore.ApcResponseCodesSpec`).
Intent: the doc comment utils.rs:523-525 and the default arm utils.rs:534 (an unknown code is a
system error). -/
theorem compat_2_response_code_other (rc : Std.U32) (hrc : 6 ≤ rc.val)
    (hc : ExternalsMore.ApcResponseCodesSpec) :
    utils.compat_2_response_code rc = ok 5#i32 := by
  sorry

end Keystore2Verify.Utils
