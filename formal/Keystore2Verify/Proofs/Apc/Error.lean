/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::apc::{keystore2::apc::Error}`

The shorthand constructors `Error::sys`, `Error::pending`, `Error::ignored` and
`Error::unimplemented` return `Error::Rc` with the APC response code `SYSTEM_ERROR` (5),
`OPERATION_PENDING` (3), `IGNORED` (4) and `UNIMPLEMENTED` (6).

Source: "keystore2/src/apc.rs"
-/

namespace keystore2.apc.Error
open Aeneas Aeneas.Std Result
open Keystore2Verify

/-- **Spec theorem for `keystore2::apc::{keystore2::apc::Error}::sys`**

exact: `Error::sys` returns `Error::Rc(5)`, the code `ResponseCode::SYSTEM_ERROR`. Hypothesis:
the assumption about the APC response codes.
Intent: doc comment apc.rs:55 (short hand for `Error::Rc(ResponseCode::SYSTEM_ERROR)`) and
ResponseCode.aidl (SYSTEM_ERROR = 5). -/
@[step]
theorem sys_spec (h : ExternalsMore.ApcResponseCodesSpec) :
    sys ⦃ (result : apc.Error) => result = apc.Error.Rc 5#i32 ⦄ := by
  obtain ⟨hp, hi, hs, hu⟩ := h
  unfold sys
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hs as ⟨c, hc⟩
  simp only [hc]

/-- **Spec theorem for `keystore2::apc::{keystore2::apc::Error}::pending`**

exact: `Error::pending` returns `Error::Rc(3)`, the code `ResponseCode::OPERATION_PENDING`.
Hypothesis: the assumption about the APC response codes.
Intent: doc comment apc.rs:60 (short hand for `Error::Rc(ResponseCode::OPERATION_PENDING)`) and
ResponseCode.aidl (OPERATION_PENDING = 3). -/
@[step]
theorem pending_spec (h : ExternalsMore.ApcResponseCodesSpec) :
    pending ⦃ (result : apc.Error) => result = apc.Error.Rc 3#i32 ⦄ := by
  obtain ⟨hp, hi, hs, hu⟩ := h
  unfold pending
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hp as ⟨c, hc⟩
  simp only [hc]

/-- **Spec theorem for `keystore2::apc::{keystore2::apc::Error}::ignored`**

exact: `Error::ignored` returns `Error::Rc(4)`, the code `ResponseCode::IGNORED`. Hypothesis:
the assumption about the APC response codes.
Intent: doc comment apc.rs:65 (short hand for `Error::Rc(ResponseCode::IGNORED)`) and
ResponseCode.aidl (IGNORED = 4). -/
@[step]
theorem ignored_spec (h : ExternalsMore.ApcResponseCodesSpec) :
    ignored ⦃ (result : apc.Error) => result = apc.Error.Rc 4#i32 ⦄ := by
  obtain ⟨hp, hi, hs, hu⟩ := h
  unfold ignored
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hi as ⟨c, hc⟩
  simp only [hc]

/-- **Spec theorem for `keystore2::apc::{keystore2::apc::Error}::unimplemented`**

exact: `Error::unimplemented` returns `Error::Rc(6)`, the code `ResponseCode::UNIMPLEMENTED`.
Hypothesis: the assumption about the APC response codes.
Intent: doc comment apc.rs:70 (short hand for `Error::Rc(ResponseCode::UNIMPLEMENTED)`) and
ResponseCode.aidl (UNIMPLEMENTED = 6). -/
@[step]
theorem unimplemented_spec (h : ExternalsMore.ApcResponseCodesSpec) :
    unimplemented ⦃ (result : apc.Error) => result = apc.Error.Rc 6#i32 ⦄ := by
  obtain ⟨hp, hi, hs, hu⟩ := h
  unfold unimplemented
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hu as ⟨c, hc⟩
  simp only [hc]

end keystore2.apc.Error
