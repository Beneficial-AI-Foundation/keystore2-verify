import Keystore2Verify.Specs.Defs.Error

namespace Keystore2Verify.Error
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open error.Error.Insts.CoreConvertFromError renaming «from» → errorFromRkpd
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode

/-- conditional: `Error::from` maps `RequestCancelled`, `GetRegistrationFailed` and
`RetryableTimeout` to `Rc OUT_OF_KEYS_TRANSIENT_ERROR`, the code 25. Hypothesis: the assumption
about the `ResponseCode` constants.
Intent: `From<rkpd_client::Error> for Error` (error.rs:122-153), the mapping of RKPD failures to the
`OUT_OF_KEYS_*` and `BACKEND_BUSY` codes of ResponseCode.aidl that clients act on. -/
theorem Error_from_rkpd_transient (e : rkpd_client.Error)
    (he : e = rkpd_client.Error.RequestCancelled ∨ e = rkpd_client.Error.GetRegistrationFailed ∨
      e = rkpd_client.Error.RetryableTimeout)
    (h : ExternalsMore.KsResponseCodesSpec) :
    errorFromRkpd e = ok (error.Error.Rc 25#i32) := by
  sorry

/-- conditional: `Error::from` maps `GetKeyFailed ERROR_UNKNOWN` (1) to
`Rc OUT_OF_KEYS_TRANSIENT_ERROR`, the code 25. Hypothesis: the assumption about the
`ResponseCode` constants.
Intent: `From<rkpd_client::Error> for Error` (error.rs:122-153), the mapping of RKPD failures to the
`OUT_OF_KEYS_*` and `BACKEND_BUSY` codes of ResponseCode.aidl that clients act on. -/
theorem Error_from_rkpd_get_key_unknown (h : ExternalsMore.KsResponseCodesSpec) :
    errorFromRkpd (rkpd_client.Error.GetKeyFailed 1#i8) = ok (error.Error.Rc 25#i32) := by
  sorry

/-- conditional: `Error::from` maps `GetKeyFailed ERROR_PERMANENT` (5) to
`Rc OUT_OF_KEYS_PERMANENT_ERROR`, the code 26. Hypothesis: the assumption about the
`ResponseCode` constants.
Intent: `From<rkpd_client::Error> for Error` (error.rs:122-153), the mapping of RKPD failures to the
`OUT_OF_KEYS_*` and `BACKEND_BUSY` codes of ResponseCode.aidl that clients act on. -/
theorem Error_from_rkpd_get_key_permanent (h : ExternalsMore.KsResponseCodesSpec) :
    errorFromRkpd (rkpd_client.Error.GetKeyFailed 5#i8) = ok (error.Error.Rc 26#i32) := by
  sorry

/-- conditional: `Error::from` maps `GetKeyFailed ERROR_PENDING_INTERNET_CONNECTIVITY` (3) to
`Rc OUT_OF_KEYS_PENDING_INTERNET_CONNECTIVITY`, the code 24. Hypothesis: the assumption about the
`ResponseCode` constants.
Intent: `From<rkpd_client::Error> for Error` (error.rs:122-153), the mapping of RKPD failures to the
`OUT_OF_KEYS_*` and `BACKEND_BUSY` codes of ResponseCode.aidl that clients act on. -/
theorem Error_from_rkpd_get_key_pending (h : ExternalsMore.KsResponseCodesSpec) :
    errorFromRkpd (rkpd_client.Error.GetKeyFailed 3#i8) = ok (error.Error.Rc 24#i32) := by
  sorry

/-- conditional: `Error::from` maps `GetKeyFailed ERROR_REQUIRES_SECURITY_PATCH` (2) to
`Rc OUT_OF_KEYS_REQUIRES_SYSTEM_UPGRADE`, the code 23. Hypothesis: the assumption about the
`ResponseCode` constants.
Intent: `From<rkpd_client::Error> for Error` (error.rs:122-153), the mapping of RKPD failures to the
`OUT_OF_KEYS_*` and `BACKEND_BUSY` codes of ResponseCode.aidl that clients act on. -/
theorem Error_from_rkpd_get_key_security_patch (h : ExternalsMore.KsResponseCodesSpec) :
    errorFromRkpd (rkpd_client.Error.GetKeyFailed 2#i8) = ok (error.Error.Rc 23#i32) := by
  sorry

/-- conditional: `Error::from` maps `GetKeyFailed` with any code other than 1, 2, 3 and 5 to
`Rc OUT_OF_KEYS_TRANSIENT_ERROR`, the code 25. In the Rust source this path also logs the code at
`Error` level. Hypotheses: the assumption about the `ResponseCode` constants, and the four
assumptions about logging.
Intent: `From<rkpd_client::Error> for Error` (error.rs:122-153), the mapping of RKPD failures to the
`OUT_OF_KEYS_*` and `BACKEND_BUSY` codes of ResponseCode.aidl that clients act on. -/
theorem Error_from_rkpd_get_key_other (g : Std.I8)
    (h1 : g ≠ 1#i8) (h2 : g ≠ 2#i8) (h3 : g ≠ 3#i8) (h5 : g ≠ 5#i8)
    (h : ExternalsMore.KsResponseCodesSpec)
    (hmax : LogMaxLevelSpec) (hcmp : LogLevelPartialCmpSpec) (hloc : LogLocSpec)
    (hlog : LogPrivateApiLogSpec) :
    errorFromRkpd (rkpd_client.Error.GetKeyFailed g) = ok (error.Error.Rc 25#i32) := by
  sorry

/-- exact: `Error::from` maps `StoreUpgradedKeyFailed` and `Timeout` to `Rc SYSTEM_ERROR`,
the code 4. -/
theorem Error_from_rkpd_system_error (e : rkpd_client.Error)
    (he : e = rkpd_client.Error.StoreUpgradedKeyFailed ∨ e = rkpd_client.Error.Timeout) :
    errorFromRkpd e = ok (error.Error.Rc 4#i32) := by
  sorry

/-- exact: `Error::from` maps `BinderTransaction s` to the `BinderTransaction` variant of
`Error` with the same status. -/
theorem Error_from_rkpd_binder_transaction (s : binder.StatusCode) :
    errorFromRkpd (rkpd_client.Error.BinderTransaction s) =
      ok (error.Error.BinderTransaction s) := by
  sorry

/-- conditional: `Error::from` maps `TooManyConcurrentOperations` to `Rc BACKEND_BUSY`, the code 18.
Hypothesis: the assumption about the `ResponseCode` constants.
Intent: `From<rkpd_client::Error> for Error` (error.rs:122-153), the mapping of RKPD failures to the
`OUT_OF_KEYS_*` and `BACKEND_BUSY` codes of ResponseCode.aidl that clients act on. -/
theorem Error_from_rkpd_too_many_operations (h : ExternalsMore.KsResponseCodesSpec) :
    errorFromRkpd rkpd_client.Error.TooManyConcurrentOperations =
      ok (error.Error.Rc 18#i32) := by
  sorry

end Keystore2Verify.Error
