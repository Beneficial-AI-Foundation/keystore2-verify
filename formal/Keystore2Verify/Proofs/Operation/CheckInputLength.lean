import Keystore2Verify.Specs.Defs.Operation

namespace Keystore2Verify.Operation
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open android_system_keystore2.aidl.android.system.keystore2
open operation.Operation renaming check_input_length → checkInputLength

/-- exact: an input of at most `MAX_RECEIVE_DATA` = 32768 bytes (including the empty input) is
accepted: `check_input_length` returns `Ok ()`. -/
theorem check_input_length_ok (data : Slice Std.U8) (h : data.length ≤ 32768) :
    checkInputLength data = ok (.Ok ()) := by
  sorry

/-- conditional: an input of more than 32768 bytes (32769 is the smallest) is rejected with an
error whose root cause is the keystore2 error `Rc(TOO_MUCH_DATA)`, the code 21, with no context.
Hypotheses: the assumption about the `ResponseCode` constants (`KsResponseCodesSpec`); the
assumptions about `anyhow::kind::Trait::new` (`AnyhowKindTraitNewSpec`) and
`anyhow::__private::must_use` (`AnyhowMustUseSpec`).
Intent: comment and body operation.rs:354-362 (an input longer than `MAX_RECEIVE_DATA` is rejected
with `TOO_MUCH_DATA`) and ResponseCode.aidl (`TOO_MUCH_DATA = 21`). -/
theorem check_input_length_too_long (root : anyhow.Error → ErrRoot)
    (hnew : AnyhowKindTraitNewSpec root) (hmust : AnyhowMustUseSpec)
    (hrc : ExternalsMore.KsResponseCodesSpec)
    (data : Slice Std.U8) (h : 32768 < data.length) :
    ∃ e, checkInputLength data = ok (.Err e) ∧ root e = ErrRoot.ks (error.Error.Rc 21#i32) := by
  sorry
