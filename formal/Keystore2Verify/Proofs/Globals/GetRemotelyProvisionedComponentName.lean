import Keystore2Verify.Specs.Defs.Globals
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorem for `keystore2::globals::get_remotely_provisioned_component_name`

`get_remotely_provisioned_component_name` gives the service name of the remotely provisioned
component of a security level: `…/default` for the level 1 (`TRUSTED_ENVIRONMENT`) and
`…/strongbox` for the level 2 (`STRONGBOX`), when the Binder service manager declares that service.
It returns an error with the root cause `HARDWARE_TYPE_UNAVAILABLE` when the service is not
declared or the level is another one, and it passes on the error of the service manager.

Source: "keystore2/src/globals.rs"
-/

/-! In `get_remotely_provisioned_component_name`, the instance name is the descriptor of
`IRemotelyProvisionedComponent`, then `/default` for the level 1 (`TRUSTED_ENVIRONMENT`) or
`/strongbox` for the level 2 (`STRONGBOX`): `rpcInstanceName`. The translated code builds it with
`str::to_owned` and `String::push_str` (the translation patch of globals.rs:433 and 441 replaces
the two `format!` calls by these, which build the same `String`), so the assumptions about these two
external functions and about `String::deref` give the bytes that `is_declared` gets. Whether the
service is declared is a lookup in the Binder service manager, ambient state that the model does
not represent: the spec theorem names the outcome of that one lookup (idealisation I3).
The errors are stated by their root cause: the context text of the Rust source is
`keystore2/src/globals.rs:451: Failed to get rpc for sec level ` and the `Debug` text of the
level; it is not specified (idealisation I6). -/

namespace keystore2.globals
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Globals
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for `keystore2::globals::get_remotely_provisioned_component_name`**

boundary(binder::is_declared): the statement pins the service name that is looked up and the
outcome of the lookup.
conditional: if the level has the name `n` (`rpcInstanceName`: `…/default` for the TEE,
`…/strongbox` for StrongBox), the function looks up `n` with `is_declared` (on a `&str` `s1` that
holds the bytes of `n`). If the lookup returns `Ok(true)`, the function returns `Ok(n)`. If it
returns `Ok(false)`, the function returns an error whose root cause is `Error::Km(ec)`, where `ec`
is `ErrorCode::HARDWARE_TYPE_UNAVAILABLE`. If it returns the status code `Err(st)`, the function
returns at once an error made from `st`: no `HARDWARE_TYPE_UNAVAILABLE` and no context are added,
and the root cause is not a class that the model knows. This `Err(st)` branch is counterfactual on
Android 17: the two instance names are fixed and have no NUL byte (the AIDL descriptor of
`IRemotelyProvisionedComponent` and the suffixes `/default` and `/strongbox`), and Android 17's
`binder::is_declared` returns `Err(UNEXPECTED_NULL)` only when the name has an interior NUL
(frameworks/native, libs/binder/rust/src/service.rs:221, tag android-17.0.0_r1), so on these two
names it returns `Ok`. The branch is kept only because `binder.is_declared` is opaque in the
extraction, so the model does not exclude it. If the level is neither 1 nor 2 (it can be
0, 100 or any other number), the function returns an error whose root cause is
`Error::Km(HARDWARE_TYPE_UNAVAILABLE)` (-68 under `HardwareTypeUnavailableSpec`); in the Rust
source this path returns before `is_declared` is called.
Hypotheses: on the path of a level with a name, the assumptions about `to_owned`, `push_str` and
`deref` of strings, and that `is_declared` returns on the bytes of the name; on the path where the
lookup returns `Ok`, and on the path of a level with no name, that the constant
`ErrorCode::HARDWARE_TYPE_UNAVAILABLE` returns, the assumption for `format` (the context text) and
for `Result::context` at the call that adds the context; on the path where the lookup returns a
status code, the assumption for `anyhow::Error::from` at a status code.
Intent: the doc comment globals.rs:426 (the service name of the component of the given security
level) and the caller `get_rkpd_attestation_key` (remote_provisioning.rs:155-158), which asks RKPD
for the key of that component; globals.rs:434-437, 442-445, 450 (no declared service gives
`HARDWARE_TYPE_UNAVAILABLE`) and the comment of the caller remote_provisioning.rs:151-154 (a
missing component is a normal case that the caller falls back from); globals.rs:448-450 (any other
level has no component: `HARDWARE_TYPE_UNAVAILABLE`); the `?` at globals.rs:434 and 442 (an error
of the service manager is passed on). -/
@[step]
theorem get_remotely_provisioned_component_name_spec (root : anyhow.Error → ErrRoot)
    (security_level : SecLevel)
    (h_name : ∀ n, rpcInstanceName security_level = some n →
      ExternalsMore.StrToOwnedSpec ∧ ExternalsMore.StringPushStrSpec ∧
        ExternalsMore.StringDerefSpec)
    (h_decl : ∀ n, rpcInstanceName security_level = some n →
      ∀ s1 : Str, s1.val = ExternalsMore.utf8Bytes n → binder.is_declared s1 ⦃ fun _ => True ⦄)
    (h_found : ∀ n, rpcInstanceName security_level = some n →
      ∀ (s1 : Str) b, s1.val = ExternalsMore.utf8Bytes n → binder.is_declared s1 = ok (.Ok b) →
      ErrorCode.ErrorCode.HARDWARE_TYPE_UNAVAILABLE ⦃ fun _ => True ⦄ ∧ AllocFmtFormatSpec ∧
        KsCtxSpec root String)
    (h_status : ∀ n, rpcInstanceName security_level = some n →
      ∀ (s1 : Str) st, s1.val = ExternalsMore.utf8Bytes n →
      binder.is_declared s1 = ok (.Err st) → StatusCodeFromSpec root)
    (h_other : rpcInstanceName security_level = none →
      ErrorCode.ErrorCode.HARDWARE_TYPE_UNAVAILABLE ⦃ fun _ => True ⦄ ∧ AllocFmtFormatSpec ∧
        KsCtxSpec root String) :
    get_remotely_provisioned_component_name security_level ⦃ (result :
        core.result.Result String anyhow.Error) =>
      match result with
      | .Ok n => ∃ s1 : Str, rpcInstanceName security_level = some n ∧
          s1.val = ExternalsMore.utf8Bytes n ∧ binder.is_declared s1 = ok (.Ok true)
      | .Err e =>
          ((rpcInstanceName security_level = none ∨
            ∃ (n : String) (s1 : Str), rpcInstanceName security_level = some n ∧
              s1.val = ExternalsMore.utf8Bytes n ∧ binder.is_declared s1 = ok (.Ok false)) ∧
            ∃ ec, ErrorCode.ErrorCode.HARDWARE_TYPE_UNAVAILABLE = ok ec ∧ KmRoot root ec e) ∨
          (∃ (n : String) (s1 : Str) (st : binder.StatusCode),
            rpcInstanceName security_level = some n ∧ s1.val = ExternalsMore.utf8Bytes n ∧
            binder.is_declared s1 = ok (.Err st) ∧ root e = ErrRoot.other) ⦄ := by
  have hdesc_bytes : ExternalsMore.utf8Bytes rpcDescriptor =
      (toStr "android.hardware.security.keymint.IRemotelyProvisionedComponent").val := by
    simp only [ExternalsMore.utf8Bytes, toStr, rpcDescriptor]
    decide +kernel
  unfold get_remotely_provisioned_component_name
  simp only [android_hardware_security_rkp.aidl.android.hardware.security.keymint.IRemotelyProvisionedComponent.IRemotelyProvisionedComponent.get_descriptor.default,
    bind_ok]
  split
  · have hrpc : rpcInstanceName 1#i32 = some (rpcDescriptor ++ "/default") := by
      simp [rpcInstanceName]
    obtain ⟨hto, hpush, hderef⟩ := h_name (rpcDescriptor ++ "/default") hrpc
    have hsuf_bytes : ExternalsMore.utf8Bytes "/default" = (toStr "/default").val := by
      simp only [ExternalsMore.utf8Bytes, toStr]
      decide +kernel
    have hto_eq := hto (toStr "android.hardware.security.keymint.IRemotelyProvisionedComponent")
      rpcDescriptor hdesc_bytes
    have hpush_eq := hpush rpcDescriptor "/default" (toStr "/default") hsuf_bytes
    have hlen : (ExternalsMore.utf8Bytes (rpcDescriptor ++ "/default")).length ≤ Std.Usize.max := by
      have : (ExternalsMore.utf8Bytes (rpcDescriptor ++ "/default")).length = 71 := by decide
      scalar_tac
    obtain ⟨s, hs, hs_val⟩ := hderef (rpcDescriptor ++ "/default") hlen
    obtain ⟨r, hr, -⟩ :=
      Keystore2Verify.SpecStyle.spec_iff_ok.mp (h_decl (rpcDescriptor ++ "/default") hrpc s hs_val)
    cases r with
    | Ok val =>
      obtain ⟨hec_spec, hfmt, hctx⟩ :=
        h_found (rpcDescriptor ++ "/default") hrpc s val hs_val hr
      obtain ⟨ec, hec, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hec_spec
      obtain ⟨s1, hs1⟩ := hfmt ()
      cases val with
      | true =>
        have hok := hctx.1 (rpcDescriptor ++ "/default") s1
        simp [hto_eq, hpush_eq, hs, hr, core.result.Result.Insts.CoreOpsTry.branch,
          hec, core.option.Option.ok_or, core.fmt.rt.Argument.new_debug,
          core.fmt.Arguments.new, core.hint.must_use]
        erw [bind_ok, bind_ok]
        simp [hs1, hok]
        exact ⟨hrpc, s, hs_val, hr⟩
      | false =>
        obtain ⟨e, he, hroot⟩ := hctx.2 (error.Error.Km ec) s1
        simp [hto_eq, hpush_eq, hs, hr, core.result.Result.Insts.CoreOpsTry.branch,
          hec, core.option.Option.ok_or, core.fmt.rt.Argument.new_debug,
          core.fmt.Arguments.new, core.hint.must_use]
        erw [bind_ok, bind_ok]
        simp [hs1, he]
        exact Or.inl ⟨Or.inr ⟨rpcDescriptor ++ "/default", hrpc, s, hs_val, hr⟩, hroot⟩
    | Err st =>
      have hst := h_status (rpcDescriptor ++ "/default") hrpc s st hs_val hr
      obtain ⟨e, he, hroot⟩ := hst st
      dsimp [anyhow.Error.Insts.CoreConvertFrom] at he
      simp [hto_eq, hpush_eq, hs, hr, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, he]
      exact Or.inr ⟨rpcDescriptor ++ "/default", hrpc, s, hs_val, ⟨st, hr⟩, hroot⟩
  · have hrpc : rpcInstanceName 2#i32 = some (rpcDescriptor ++ "/strongbox") := by
      simp [rpcInstanceName]
    obtain ⟨hto, hpush, hderef⟩ := h_name (rpcDescriptor ++ "/strongbox") hrpc
    have hsuf_bytes : ExternalsMore.utf8Bytes "/strongbox" = (toStr "/strongbox").val := by
      simp only [ExternalsMore.utf8Bytes, toStr]
      decide +kernel
    have hto_eq := hto (toStr "android.hardware.security.keymint.IRemotelyProvisionedComponent")
      rpcDescriptor hdesc_bytes
    have hpush_eq := hpush rpcDescriptor "/strongbox" (toStr "/strongbox") hsuf_bytes
    have hlen : (ExternalsMore.utf8Bytes (rpcDescriptor ++ "/strongbox")).length ≤ Std.Usize.max := by
      have : (ExternalsMore.utf8Bytes (rpcDescriptor ++ "/strongbox")).length = 73 := by decide
      scalar_tac
    obtain ⟨s, hs, hs_val⟩ := hderef (rpcDescriptor ++ "/strongbox") hlen
    obtain ⟨r, hr, -⟩ :=
      Keystore2Verify.SpecStyle.spec_iff_ok.mp (h_decl (rpcDescriptor ++ "/strongbox") hrpc s hs_val)
    cases r with
    | Ok val =>
      obtain ⟨hec_spec, hfmt, hctx⟩ :=
        h_found (rpcDescriptor ++ "/strongbox") hrpc s val hs_val hr
      obtain ⟨ec, hec, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hec_spec
      obtain ⟨s1, hs1⟩ := hfmt ()
      cases val with
      | true =>
        have hok := hctx.1 (rpcDescriptor ++ "/strongbox") s1
        simp [hto_eq, hpush_eq, hs, hr, core.result.Result.Insts.CoreOpsTry.branch,
          hec, core.option.Option.ok_or, core.fmt.rt.Argument.new_debug,
          core.fmt.Arguments.new, core.hint.must_use]
        erw [bind_ok, bind_ok]
        simp [hs1, hok]
        exact ⟨hrpc, s, hs_val, hr⟩
      | false =>
        obtain ⟨e, he, hroot⟩ := hctx.2 (error.Error.Km ec) s1
        simp [hto_eq, hpush_eq, hs, hr, core.result.Result.Insts.CoreOpsTry.branch,
          hec, core.option.Option.ok_or, core.fmt.rt.Argument.new_debug,
          core.fmt.Arguments.new, core.hint.must_use]
        erw [bind_ok, bind_ok]
        simp [hs1, he]
        exact Or.inl ⟨Or.inr ⟨rpcDescriptor ++ "/strongbox", hrpc, s, hs_val, hr⟩, hroot⟩
    | Err st =>
      have hst := h_status (rpcDescriptor ++ "/strongbox") hrpc s st hs_val hr
      obtain ⟨e, he, hroot⟩ := hst st
      dsimp [anyhow.Error.Insts.CoreConvertFrom] at he
      simp [hto_eq, hpush_eq, hs, hr, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, he]
      exact Or.inr ⟨rpcDescriptor ++ "/strongbox", hrpc, s, hs_val, ⟨st, hr⟩, hroot⟩
  · next h1 h2 =>
    have h1' : security_level ≠ 1#i32 := h1
    have h2' : security_level ≠ 2#i32 := h2
    have hrpc : rpcInstanceName security_level = none := by
      simp [rpcInstanceName, h1', h2']
    obtain ⟨hec_spec, hfmt, hctx⟩ := h_other hrpc
    obtain ⟨ec, hec, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hec_spec
    obtain ⟨s, hs⟩ := hfmt ()
    obtain ⟨e, he, hroot⟩ := hctx.2 (error.Error.Km ec) s
    simp [hec, core.option.Option.ok_or, core.fmt.rt.Argument.new_debug,
      core.fmt.Arguments.new, core.hint.must_use]
    erw [bind_ok, bind_ok]
    simp [hs, he]
    exact Or.inl ⟨Or.inl hrpc, hroot⟩

end keystore2.globals
