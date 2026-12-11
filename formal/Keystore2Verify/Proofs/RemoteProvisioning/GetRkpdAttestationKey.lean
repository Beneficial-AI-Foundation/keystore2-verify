import Keystore2Verify.Specs.Defs.RemoteProvisioning
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

namespace Keystore2Verify.RemoteProvisioning
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open remote_provisioning renaming get_rkpd_attestation_key → getRkpdKey
open android_security_rkp_aidl.aidl.android.security.rkp.RemotelyProvisionedKey
  renaming RemotelyProvisionedKey → RemotelyProvisionedKey

/-! `get_rkpd_attestation_key` looks up the name of the remotely provisioned component of the
security level (`get_remotely_provisioned_component_name`, translated: `…/default` for the TEE and
`…/strongbox` for StrongBox), arms a watch point with `wd::watch_millis` (1000 ms) and keeps it
(`_wd`) while it calls `rkpd_client::get_rkpd_attestation_key`, a Binder call. The translation
discards the watch point at once. The watch helpers are opaque and may panic or return `None`
(idealisation I8), and dropping a watch point disarms it, which can panic on a poisoned lock
(keystore2/watchdog/src/lib.rs:42-45, 325-331; idealisation I1). So a statement about a path that
reaches the watch point takes its outcome `w` as a hypothesis, and the premise that the drop of
`w` returns (`WatchDropReturns`). -/

/-- boundary(rkpd_client::get_rkpd_attestation_key): the statement pins the arguments and the
outcome of the Binder call.
dropped effect: the watch point is disarmed when it drops at the end of the call; the model does
not represent the disarm (idealisation I1).
conditional: if the name of the remotely provisioned component of `security_level` is `nm`,
`get_rkpd_attestation_key` returns `Ok v` when `rkpd_client::get_rkpd_attestation_key` returns
`Ok v` for the name, as a `&str` that holds the bytes of `nm` (`s`), and for `caller_uid` converted
to a `u32` (`as u32`, which wraps). Nothing is added to the result.
Hypotheses: the name lookup returns `Ok nm`; `watch_millis` returns `w`, and so does the drop of
`w` (`WatchDropReturns`); the assumption about `String::deref`, for a name whose bytes fit a slice
(every Rust `String`), so the request is made with the bytes of `nm`; the outcome of
`rkpd_client::get_rkpd_attestation_key` for that request; `format` and `from_str_nonconst` do not
fail; the assumption about `context` for an `anyhow::Error` whose cause chain can be walked.
Intent: the comment remote_provisioning.rs:151-154 (the key comes from RKPD for the component of
the security level), the borrow `&rpc_name` at remote_provisioning.rs:158, and the caller
`get_rkpd_attestation_key_and_certs` (remote_provisioning.rs:94-140). -/
theorem get_rkpd_attestation_key_ok (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : ExternalsMore.AnyWalkedCtxSpec walks root String)
    (security_level : SecurityLevel.SecurityLevel) (caller_uid : utils.AppUid)
    (nm : String)
    (hname : globals.get_remotely_provisioned_component_name security_level = ok (.Ok nm))
    (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis (toStr "Calling get_rkpd_attestation_key()")
      1000#u64 = ok w)
    (drops : watchdog_rs.WatchPoint → Prop)
    (hwdrop : DatabaseKeystoreDb.WatchDropReturns drops w)
    (hderef : ExternalsMore.StringDerefSpec)
    (hlen : (ExternalsMore.utf8Bytes nm).length ≤ Std.Usize.max)
    (s : Str) (hs : s.val = ExternalsMore.utf8Bytes nm)
    (v : RemotelyProvisionedKey)
    (hrkpd : rkpd_client.get_rkpd_attestation_key s (IScalar.hcast .U32 caller_uid) =
      ok (.Ok v)) :
    getRkpdKey security_level caller_uid = ok (.Ok v) := by
  sorry

/-- boundary(rkpd_client::get_rkpd_attestation_key): the statement pins the arguments and the
outcome of the Binder call.
dropped effect: the watch point is disarmed when it drops at the end of the call; the model does
not represent the disarm (idealisation I1).
conditional: if the lookup and the call that the function forwards to have the outcomes below and
the final result is an error `e`, the function returns the same error `e`: the value that
`rkpd_client` returned, moved through with no context added. Hypotheses: the name lookup returns
`Ok nm`; `watch_millis` returns `w`, and so does the drop of `w` (`WatchDropReturns`); the
assumption about `String::deref`, for a name whose bytes fit a slice (every Rust `String`), so the
request is made with the bytes of `nm` (`s`); the outcome of
`rkpd_client::get_rkpd_attestation_key` for that request; `format` and `from_str_nonconst` do not
fail; the assumption about `context` for an `anyhow::Error` whose cause chain can be walked.
The error is returned unchanged, so a caller that downcasts it to `rkpd_client::Error` finds the
error of `rkpd_client`.
Intent: the caller `wrapped_rkpd_error_to_ks_error` (error.rs:163-172) downcasts this error to
`rkpd_client::Error`; the code remote_provisioning.rs:158 returns the result of
`rkpd_client::get_rkpd_attestation_key` as it is. -/
theorem get_rkpd_attestation_key_downstream_err (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : ExternalsMore.AnyWalkedCtxSpec walks root String)
    (security_level : SecurityLevel.SecurityLevel) (caller_uid : utils.AppUid)
    (nm : String)
    (hname : globals.get_remotely_provisioned_component_name security_level = ok (.Ok nm))
    (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis (toStr "Calling get_rkpd_attestation_key()")
      1000#u64 = ok w)
    (drops : watchdog_rs.WatchPoint → Prop)
    (hwdrop : DatabaseKeystoreDb.WatchDropReturns drops w)
    (hderef : ExternalsMore.StringDerefSpec)
    (hlen : (ExternalsMore.utf8Bytes nm).length ≤ Std.Usize.max)
    (s : Str) (hs : s.val = ExternalsMore.utf8Bytes nm)
    (e : anyhow.Error)
    (hrkpd : rkpd_client.get_rkpd_attestation_key s (IScalar.hcast .U32 caller_uid) =
      ok (.Err e)) :
    getRkpdKey security_level caller_uid = ok (.Err e) := by
  sorry

/-- conditional: if the name lookup returns an error `e` whose cause chain can be walked,
`get_rkpd_attestation_key` returns an error with the same root cause. In the Rust source this path
returns before the watch point is armed and before `rkpd_client::get_rkpd_attestation_key` is
called. Hypotheses: the name lookup returns `Err e`, and `walks e`; `format` and
`from_str_nonconst` do not fail; the assumption about `context` for an `anyhow::Error` whose cause
chain can be walked.
Intent: the comment remote_provisioning.rs:151-154 (a failed lookup of the component is passed on
to the caller, which falls back to the factory key) and the `?` at remote_provisioning.rs:155-156.
-/
theorem get_rkpd_attestation_key_name_err (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : ExternalsMore.AnyWalkedCtxSpec walks root String)
    (security_level : SecurityLevel.SecurityLevel) (caller_uid : utils.AppUid)
    (e : anyhow.Error)
    (hname : globals.get_remotely_provisioned_component_name security_level = ok (.Err e))
    (hwk : walks e) :
    ∃ e', getRkpdKey security_level caller_uid = ok (.Err e') ∧ root e' = root e := by
  sorry

/-- boundary(rkpd_client::get_rkpd_attestation_key): the named component and caller UID determine
the request. The watch-point drop returns during unwinding.
conditional: a failure of the RKPD call after the watch is armed propagates when the
watch-point drop returns during unwinding.
Intent: remote_provisioning.rs:155-158. -/
theorem get_rkpd_attestation_key_downstream_fail (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : ExternalsMore.AnyWalkedCtxSpec walks root String)
    (security_level : SecurityLevel.SecurityLevel) (caller_uid : utils.AppUid)
    (nm : String)
    (hname : globals.get_remotely_provisioned_component_name security_level = ok (.Ok nm))
    (w : Option watchdog_rs.WatchPoint)
    (hw : watchdog_helper.watchdog.watch_millis (toStr "Calling get_rkpd_attestation_key()")
      1000#u64 = ok w)
    (drops : watchdog_rs.WatchPoint → Prop)
    (hwdrop : DatabaseKeystoreDb.WatchDropReturns drops w)
    (hderef : ExternalsMore.StringDerefSpec)
    (hlen : (ExternalsMore.utf8Bytes nm).length ≤ Std.Usize.max)
    (s : Str) (hs : s.val = ExternalsMore.utf8Bytes nm)
    (x : Error)
    (hrkpd : rkpd_client.get_rkpd_attestation_key s (IScalar.hcast .U32 caller_uid) =
      fail x) :
    getRkpdKey security_level caller_uid = fail x := by
  sorry

/-- boundary(watchdog::watch_millis): the observed watch call fails.
conditional: a failure while arming the watch propagates before the RKPD call.
Intent: remote_provisioning.rs:155-158 and watchdog/src/lib.rs:303-320. -/
theorem get_rkpd_attestation_key_watch_fail (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : ExternalsMore.AnyWalkedCtxSpec walks root String)
    (security_level : SecurityLevel.SecurityLevel) (caller_uid : utils.AppUid)
    (nm : String)
    (hname : globals.get_remotely_provisioned_component_name security_level = ok (.Ok nm))
    (x : Error)
    (hw : watchdog_helper.watchdog.watch_millis (toStr "Calling get_rkpd_attestation_key()")
      1000#u64 = fail x) :
    getRkpdKey security_level caller_uid = fail x := by
  sorry
