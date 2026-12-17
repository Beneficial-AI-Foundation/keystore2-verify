/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Utils
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorem for `keystore2::utils::compat_2_response_code`

`compat_2_response_code` turns a response code of the compatibility module for the protected
confirmation service into a `ResponseCode` of the APC AIDL interface. The codes 0 to 5 give the
`ResponseCode` with the same number, and every larger code gives `SYSTEM_ERROR`.

Source: "keystore2/src/utils.rs"
-/

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Utils

/-- **Spec theorem for `keystore2::utils::compat_2_response_code`**

conditional: `compat_2_response_code` returns the APC `ResponseCode` with the same number for the
codes 0 to 4 (`OK`, `CANCELLED`, `ABORTED`, `OPERATION_PENDING`, `IGNORED`), and
`ResponseCode::SYSTEM_ERROR`, the number 5, for the code 5 and for every larger code. The codes of
the compatibility module are those of the stand-in
(fvs-harness/models/keystore2_apc_compat/src/lib.rs:6-11: `APC_COMPAT_ERROR_OK` is 0 up to
`APC_COMPAT_ERROR_SYSTEM_ERROR`, 5). Hypotheses: only for the codes 0 to 2: the values of the
constants `OK`, `CANCELLED` and `ABORTED` (`ApcCompatCodesSpec`); only for the codes from 3: the
values of the constants `OPERATION_PENDING`, `IGNORED` and `SYSTEM_ERROR`
(`ExternalsMore.ApcResponseCodesSpec`). That inherited assumption also fixes the fourth constant,
`UNIMPLEMENTED` as 6, which `compat_2_response_code` does not use: the codes from 6 take the
default arm and give `SYSTEM_ERROR`.
Intent: the doc comment utils.rs:523-525 (the response code of the compatibility module as a
`ResponseCode` of the APC AIDL), the arms utils.rs:528-533 and the default arm utils.rs:534 (an
unknown code is a system error). -/
@[step]
theorem compat_2_response_code_spec (rc : Std.U32)
    (hc : rc.val ≤ 2 → ApcCompatCodesSpec)
    (hr : 3 ≤ rc.val → ExternalsMore.ApcResponseCodesSpec) :
    compat_2_response_code rc
      ⦃ (result : android_security_apc.aidl.android.security.apc.ResponseCode.ResponseCode) =>
      (rc.val = 0 → result = 0#i32) ∧ (rc.val = 1 → result = 1#i32) ∧
      (rc.val = 2 → result = 2#i32) ∧ (rc.val = 3 → result = 3#i32) ∧
      (rc.val = 4 → result = 4#i32) ∧ (5 ≤ rc.val → result = 5#i32) ⦄ := by
  unfold compat_2_response_code
  unfold ApcCompatCodesSpec at hc
  unfold ExternalsMore.ApcResponseCodesSpec at hr
  simp only [ExternalsMore.AidlConstAssumption] at hc hr
  split
  · step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hc (by decide)).1 as ⟨res, hres⟩
    subst hres; decide
  · step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hc (by decide)).2.1 as ⟨res, hres⟩
    subst hres; decide
  · step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hc (by decide)).2.2 as ⟨res, hres⟩
    subst hres; decide
  · step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hr (by decide)).1 as ⟨res, hres⟩
    subst hres; decide
  · step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hr (by decide)).2.1 as ⟨res, hres⟩
    subst hres; decide
  · step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hr (by decide)).2.2.1 as ⟨res, hres⟩
    subst hres; decide
  · rename_i h0 h1 h2 h3 h4 _
    have ne0 : rc.val ≠ 0 := fun h => h0 (UScalar.val_eq_imp _ _ h)
    have ne1 : rc.val ≠ 1 := fun h => h1 (UScalar.val_eq_imp _ _ h)
    have ne2 : rc.val ≠ 2 := fun h => h2 (UScalar.val_eq_imp _ _ h)
    have ne3 : rc.val ≠ 3 := fun h => h3 (UScalar.val_eq_imp _ _ h)
    have ne4 : rc.val ≠ 4 := fun h => h4 (UScalar.val_eq_imp _ _ h)
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hr (by omega)).2.2.1 as ⟨res, hres⟩
    subst hres
    simp only [ne0, ne1, ne2, ne3, ne4, false_implies, implies_true, and_self]

end keystore2.utils
