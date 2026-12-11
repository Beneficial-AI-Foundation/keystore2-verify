import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore

namespace Keystore2Verify.Apc
open Aeneas Aeneas.Std Result keystore2
open keystore2.android_security_apc.aidl.android.security.apc
open keystore2.std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault
  renaming default → hashMapDefault
open keystore2.core.time.Duration
  renaming from_secs → durationFromSecs, checked_sub → durationCheckedSub,
    checked_mul → durationCheckedMul
open keystore2.std.time.Instant renaming elapsed → instantElapsed
open Aeneas.Std.core.option.Option renaming unwrap_or → optionUnwrapOr
open keystore2.std.sync.mpsc (Sender)
open keystore2.std.collections.hash.map (HashMap)
open keystore2.std.hash.random (RandomState)
open keystore2.std.hash.random.RandomState.Insts renaming CoreDefaultDefault → randomStateDefault

/-- exact: `Error::sys` returns `Error::Rc(5)`, the code `ResponseCode::SYSTEM_ERROR`. Hypothesis:
the assumption about the APC response codes.
Intent: doc comment apc.rs:55 (short hand for `Error::Rc(ResponseCode::SYSTEM_ERROR)`) and
ResponseCode.aidl (SYSTEM_ERROR = 5). -/
theorem apc_error_sys_ok (h : ExternalsMore.ApcResponseCodesSpec) :
    apc.Error.sys = ok (apc.Error.Rc 5#i32) := by
  sorry

/-- exact: `Error::pending` returns `Error::Rc(3)`, the code `ResponseCode::OPERATION_PENDING`.
Hypothesis: the assumption about the APC response codes.
Intent: doc comment apc.rs:60 (short hand for `Error::Rc(ResponseCode::OPERATION_PENDING)`) and
ResponseCode.aidl (OPERATION_PENDING = 3). -/
theorem apc_error_pending_ok (h : ExternalsMore.ApcResponseCodesSpec) :
    apc.Error.pending = ok (apc.Error.Rc 3#i32) := by
  sorry

/-- exact: `Error::ignored` returns `Error::Rc(4)`, the code `ResponseCode::IGNORED`. Hypothesis:
the assumption about the APC response codes.
Intent: doc comment apc.rs:65 (short hand for `Error::Rc(ResponseCode::IGNORED)`) and
ResponseCode.aidl (IGNORED = 4). -/
theorem apc_error_ignored_ok (h : ExternalsMore.ApcResponseCodesSpec) :
    apc.Error.ignored = ok (apc.Error.Rc 4#i32) := by
  sorry

/-- exact: `Error::unimplemented` returns `Error::Rc(6)`, the code `ResponseCode::UNIMPLEMENTED`.
Hypothesis: the assumption about the APC response codes.
Intent: doc comment apc.rs:70 (short hand for `Error::Rc(ResponseCode::UNIMPLEMENTED)`) and
ResponseCode.aidl (UNIMPLEMENTED = 6). -/
theorem apc_error_unimplemented_ok (h : ExternalsMore.ApcResponseCodesSpec) :
    apc.Error.unimplemented = ok (apc.Error.Rc 6#i32) := by
  sorry

end Keystore2Verify.Apc
