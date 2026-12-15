import Keystore2Verify.Specs.Defs.RemoteProvisioning
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorem for `keystore2::remote_provisioning::get_rkpd_attestation_key`

`get_rkpd_attestation_key` looks up the name of the remotely provisioned component for a security
level, arms a watch point, and asks RKPD for an attestation key for that component and caller UID.
The spec theorem covers the result, the error that the function returns unchanged and the error of
the name lookup; two panic equations cover the panics of the downstream call and of the watch.

Source: "keystore2/src/remote_provisioning.rs"
-/

/-! `get_rkpd_attestation_key` looks up the name of the remotely provisioned component of the
security level (`get_remotely_provisioned_component_name`, translated: `…/default` for the TEE and
`…/strongbox` for StrongBox), arms a watch point with `wd::watch_millis` (1000 ms) and keeps it
(`_wd`) while it calls `rkpd_client::get_rkpd_attestation_key`, a Binder call. The translation
discards the watch point at once. The watch helpers are opaque and may panic or return `None`
(idealisation I8), and dropping a watch point disarms it, which can panic on a poisoned lock
(keystore2/watchdog/src/lib.rs:42-45, 325-331; idealisation I1). So on a path that reaches the
watch point the spec theorem assumes that the watch returns a `w` whose drop returns
(`WatchDropReturns`), and the panic equations take the outcome of the watch as a hypothesis. -/

namespace keystore2.remote_provisioning
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.SpecStyle
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open keystore2.android_security_rkp_aidl.aidl.android.security.rkp.RemotelyProvisionedKey
  renaming RemotelyProvisionedKey → RemotelyProvisionedKey

/-- **Spec theorem for `keystore2::remote_provisioning::get_rkpd_attestation_key`**

boundary(rkpd_client::get_rkpd_attestation_key): the statement pins the arguments and the
outcome of the Binder call.
dropped effect: the watch point is disarmed when it drops at the end of the call; the model does
not represent the disarm (idealisation I1).
conditional: if the name of the remotely provisioned component of `security_level` is `rpc_name`,
`get_rkpd_attestation_key` returns the outcome of `rkpd_client::get_rkpd_attestation_key` for the
name, as a `&str` that holds the bytes of `rpc_name` (`s`), and for `caller_uid` converted to a
`u32` (`as u32`, which wraps): `Ok v` with nothing added, or the same error `e` that `rkpd_client`
returned, moved through with no context added, so a caller's `downcast_ref::<rkpd_client::Error>()`
has the same outcome as on the error of `rkpd_client`: `Some` of its RKPD error when it holds one,
and `None` when it does not (for example when `rkpd_client` adds a context to a Binder error status
of `getKey`). If the name lookup returns an error `x`,
`get_rkpd_attestation_key` returns `x` with a context added and the same root cause; in the Rust
source this path returns before the watch point is armed and before
`rkpd_client::get_rkpd_attestation_key` is called.
Hypotheses: `format` and `from_str_nonconst` do not fail; the name lookup returns, and the
`context` on its result keeps it (`StringCtxKeeps`); on the path where the lookup returns a name,
`watch_millis` returns `w` and so does the drop of `w` (`WatchDropReturns`), the assumption about
`String::deref` holds for a name whose bytes fit a slice (every Rust `String`), so the request is
made with the bytes of `rpc_name`, and `rkpd_client::get_rkpd_attestation_key` returns for that
request.
Intent: the comment remote_provisioning.rs:151-154 (the key comes from RKPD for the component of
the security level, and a failed lookup of the component is passed on to the caller, which may fall
back to the factory key: in hybrid mode the caller returns `Ok(None)`, but on an RKP-only device it
maps an error that is not an RKPD error to `Error::Rc(SYSTEM_ERROR)` and returns an error,
remote_provisioning.rs:111-127), the `?` at remote_provisioning.rs:155-156, the borrow `&rpc_name`
at remote_provisioning.rs:158, which returns the result of `rkpd_client::get_rkpd_attestation_key`
as it is, the caller `get_rkpd_attestation_key_and_certs` (remote_provisioning.rs:94-140), and the
caller `wrapped_rkpd_error_to_ks_error` (error.rs:163-172), which downcasts the error to
`rkpd_client::Error`. -/
@[step]
theorem get_rkpd_attestation_key_spec (root : anyhow.Error → ErrRoot)
    (security_level : SecurityLevel.SecurityLevel) (caller_uid : utils.AppUid)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (h_name : globals.get_remotely_provisioned_component_name security_level
      ⦃ (r : core.result.Result String anyhow.Error) => StringCtxKeeps root r ⦄)
    (drops : watchdog_rs.WatchPoint → Prop)
    (h_watch : ∀ rpc_name, globals.get_remotely_provisioned_component_name security_level =
        ok (.Ok rpc_name) →
      watchdog_helper.watchdog.watch_millis (toStr "Calling get_rkpd_attestation_key()")
        1000#u64 ⦃ (w : Option watchdog_rs.WatchPoint) =>
          DatabaseKeystoreDb.WatchDropReturns drops w ⦄)
    (h_deref : ∀ rpc_name, globals.get_remotely_provisioned_component_name security_level =
        ok (.Ok rpc_name) →
      ExternalsMore.StringDerefSpec ∧ (ExternalsMore.utf8Bytes rpc_name).length ≤ Std.Usize.max)
    (h_rkpd : ∀ rpc_name (s : Str),
      globals.get_remotely_provisioned_component_name security_level = ok (.Ok rpc_name) →
      s.val = ExternalsMore.utf8Bytes rpc_name →
      rkpd_client.get_rkpd_attestation_key s (IScalar.hcast .U32 caller_uid)
        ⦃ fun _ => True ⦄) :
    get_rkpd_attestation_key security_level caller_uid
      ⦃ (result : core.result.Result RemotelyProvisionedKey anyhow.Error) =>
      match result with
      | .Ok v => ∃ (rpc_name : String) (s : Str),
          globals.get_remotely_provisioned_component_name security_level = ok (.Ok rpc_name) ∧
          s.val = ExternalsMore.utf8Bytes rpc_name ∧
          rkpd_client.get_rkpd_attestation_key s (IScalar.hcast .U32 caller_uid) = ok (.Ok v)
      | .Err e =>
          (∃ x, globals.get_remotely_provisioned_component_name security_level = ok (.Err x) ∧
            WithStringContext String x e ∧ root e = root x) ∨
          (∃ (rpc_name : String) (s : Str),
            globals.get_remotely_provisioned_component_name security_level = ok (.Ok rpc_name) ∧
            s.val = ExternalsMore.utf8Bytes rpc_name ∧
            rkpd_client.get_rkpd_attestation_key s (IScalar.hcast .U32 caller_uid) =
              ok (.Err e)) ⦄ := by
  choose fstr hfstr using hstr
  choose ffmt hffmt using hfmt
  obtain ⟨r, hr_eq, hr_ctx⟩ := spec_iff_ok.mp h_name
  have hmu : ∀ x : String, core.hint.must_use x = ok x := fun _ => rfl
  cases r with
  | Ok nm =>
    have hctx := hr_ctx (ffmt (fstr (toStr "keystore2/src/remote_provisioning.rs:156: Trying to get IRPC name.")))
    obtain ⟨w, hw_eq, -⟩ := spec_iff_ok.mp (h_watch nm hr_eq)
    obtain ⟨hd, hlen⟩ := h_deref nm hr_eq
    obtain ⟨t, ht, htv⟩ := hd nm hlen
    obtain ⟨res, hres, -⟩ := spec_iff_ok.mp (h_rkpd nm t hr_eq htv)
    refine spec_of_ok (v := res) ?_ ?_
    · unfold get_rkpd_attestation_key
      simp [hr_eq, hfstr, hffmt, hmu, hctx, hw_eq, ht, hres,
        core.result.Result.Insts.CoreOpsTry.branch, lift]
    · cases res with
      | Ok v => exact ⟨nm, t, hr_eq, htv, hres⟩
      | Err e => exact Or.inr ⟨nm, t, hr_eq, htv, hres⟩
  | Err x =>
    obtain ⟨e, hce, hroot⟩ := hr_ctx (ffmt (fstr (toStr "keystore2/src/remote_provisioning.rs:156: Trying to get IRPC name."))) 
    refine spec_of_ok (v := .Err e) ?_ ?_
    · unfold get_rkpd_attestation_key
      simp [hr_eq, hfstr, hffmt, hmu, hce, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · exact Or.inl ⟨x, hr_eq, ⟨_, hce⟩, hroot⟩

end keystore2.remote_provisioning

namespace Keystore2Verify.RemoteProvisioning
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open remote_provisioning renaming get_rkpd_attestation_key → getRkpdKey
open android_security_rkp_aidl.aidl.android.security.rkp.RemotelyProvisionedKey
  renaming RemotelyProvisionedKey → RemotelyProvisionedKey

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
  choose fstr hfstr using hstr
  choose ffmt hffmt using hfmt
  have hmu : ∀ x : String, core.hint.must_use x = ok x := fun _ => rfl
  have hctx := Keystore2Verify.SpecStyle.StringCtxKeeps.of_walked_ok (v := nm) (root := root) hany
    (ffmt (fstr (toStr "keystore2/src/remote_provisioning.rs:156: Trying to get IRPC name.")))
  obtain ⟨t, ht, htv⟩ := hderef nm hlen
  have _hd := hwdrop
  have hts : t = s := by
    show (t : Slice U8) = (s : Slice U8)
    apply Slice.ext
    exact htv.trans hs.symm
  unfold getRkpdKey
  simp [hname, hfstr, hffmt, hmu, hctx, hw, ht, hts, hrkpd,
    core.result.Result.Insts.CoreOpsTry.branch, lift]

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
  choose fstr hfstr using hstr
  choose ffmt hffmt using hfmt
  have hmu : ∀ x : String, core.hint.must_use x = ok x := fun _ => rfl
  have hctx := Keystore2Verify.SpecStyle.StringCtxKeeps.of_walked_ok (v := nm) (root := root) hany
    (ffmt (fstr (toStr "keystore2/src/remote_provisioning.rs:156: Trying to get IRPC name.")))
  unfold getRkpdKey
  simp [hname, hfstr, hffmt, hmu, hctx, hw,
    core.result.Result.Insts.CoreOpsTry.branch]
