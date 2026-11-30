import Keystore2Verify.Specs.Defs.Globals

namespace Keystore2Verify.Globals
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals
open alloc.string.String.Insts
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-! In `get_remotely_provisioned_component_name`, the instance name is the descriptor of
`IRemotelyProvisionedComponent`, then `/default` for the level 1 (`TRUSTED_ENVIRONMENT`) or
`/strongbox` for the level 2 (`STRONGBOX`): `rpcInstanceName`. The translated code builds it with
`str::to_owned` and `String::push_str` (the translation patch of globals.rs:433 and 441 replaces
the two `format!` calls by these, which build the same `String`), so the assumptions about these two
external functions and about `String::deref` give the bytes that `is_declared` gets. Whether the
service is declared is a lookup in the Binder service manager, ambient state that the model does
not represent: each statement pins the name and the outcome of that one lookup (idealisation I3).
The errors are stated by their root cause: the context text of the Rust source is
`keystore2/src/globals.rs:451: Failed to get rpc for sec level ` and the `Debug` text of the
level; it is not specified (idealisation I6). -/

/-- boundary(binder::is_declared): the statement pins the service name that is looked up and the
outcome of the lookup.
conditional: if the level has the name `n` (`rpcInstanceName`: `…/default` for the TEE,
`…/strongbox` for StrongBox) and `is_declared` returns `Ok(true)` for `n`, the function returns
`Ok(n)`. Hypotheses: the assumptions about `to_owned`, `push_str` and `deref` of strings; the
outcome of `is_declared` on the bytes of `n`; the outcome of the constant
`ErrorCode::HARDWARE_TYPE_UNAVAILABLE` (`ec`); the assumption for `format` (the context text) and
for `Result::context` at the call that adds the context to `Ok`.
Intent: the doc comment globals.rs:426 (the service name of the component of the given security
level) and the caller `get_rkpd_attestation_key` (remote_provisioning.rs:155-158), which asks RKPD
for the key of that component. -/
theorem get_remotely_provisioned_component_name_declared (root : anyhow.Error → ErrRoot)
    (hown : ExternalsMore.StrToOwnedSpec) (hpush : ExternalsMore.StringPushStrSpec)
    (hderef : ExternalsMore.StringDerefSpec)
    (hctx : KsCtxSpec root String) (hfmt : AllocFmtFormatSpec) (ec : ErrorCode.ErrorCode)
    (hec : ErrorCode.ErrorCode.HARDWARE_TYPE_UNAVAILABLE = ok ec)
    (sl : SecLevel) (n : String) (hn : rpcInstanceName sl = some n)
    (hdecl : ∀ s1 : Str, s1.val = ExternalsMore.utf8Bytes n →
      binder.is_declared s1 = ok (.Ok true)) :
    globals.get_remotely_provisioned_component_name sl = ok (.Ok n) := by
  sorry

/-- boundary(binder::is_declared): the statement pins the service name that is looked up and the
outcome of the lookup.
conditional: if the level has the name `n` (`rpcInstanceName`) and `is_declared` returns
`Ok(false)` for `n`, the function returns an error whose root cause is `Error::Km(ec)`, where `ec`
is `ErrorCode::HARDWARE_TYPE_UNAVAILABLE`. Hypotheses: the assumptions about `to_owned`,
`push_str` and `deref` of strings; the outcome of `is_declared` on the bytes of `n`; the outcome
of the constant; the assumptions for `format` and for `Result::context` at the call that adds the
context to an `Err`.
Intent: globals.rs:434-437, 442-445, 450 (no declared service gives
`HARDWARE_TYPE_UNAVAILABLE`) and the comment of the caller remote_provisioning.rs:151-154 (a
missing component is a normal case that the caller falls back from). -/
theorem get_remotely_provisioned_component_name_undeclared (root : anyhow.Error → ErrRoot)
    (hown : ExternalsMore.StrToOwnedSpec) (hpush : ExternalsMore.StringPushStrSpec)
    (hderef : ExternalsMore.StringDerefSpec)
    (hctx : KsCtxSpec root String) (hfmt : AllocFmtFormatSpec) (ec : ErrorCode.ErrorCode)
    (hec : ErrorCode.ErrorCode.HARDWARE_TYPE_UNAVAILABLE = ok ec)
    (sl : SecLevel) (n : String) (hn : rpcInstanceName sl = some n)
    (hdecl : ∀ s1 : Str, s1.val = ExternalsMore.utf8Bytes n →
      binder.is_declared s1 = ok (.Ok false)) :
    ∃ e, globals.get_remotely_provisioned_component_name sl = ok (.Err e) ∧
      KmRoot root ec e := by
  sorry

/-- conditional: if the level is neither 1 nor 2 (it can be 0, 100 or any other number), the
function returns an error whose root cause is `Error::Km(ec)`, where `ec` is
`ErrorCode::HARDWARE_TYPE_UNAVAILABLE`. In the Rust source this path returns before `is_declared` is
called. Hypotheses: the assumption for `format`, the outcome of the constant, and the assumption
about `Result::context` at the call that adds the context to an `Err`.
Intent: globals.rs:448-450 (any other level has no component: `HARDWARE_TYPE_UNAVAILABLE`). -/
theorem get_remotely_provisioned_component_name_other_level (root : anyhow.Error → ErrRoot)
    (hctx : KsCtxSpec root String) (hfmt : AllocFmtFormatSpec) (ec : ErrorCode.ErrorCode)
    (hec : ErrorCode.ErrorCode.HARDWARE_TYPE_UNAVAILABLE = ok ec)
    (sl : SecLevel) (h1 : sl ≠ 1#i32) (h2 : sl ≠ 2#i32) :
    ∃ e, globals.get_remotely_provisioned_component_name sl = ok (.Err e) ∧
      KmRoot root ec e := by
  sorry

/-- boundary(binder::is_declared): the statement pins the service name that is looked up and the
outcome of the lookup.
conditional: if the level has the name `n` (`rpcInstanceName`) and `is_declared` returns the
status code `Err(st)` for `n`, the function returns at once an error made from `st`. No
`HARDWARE_TYPE_UNAVAILABLE` and no context are added; the root cause is not a class that the model
knows. Hypotheses: the assumptions about `to_owned`, `push_str` and `deref` of strings; the outcome
of `is_declared` on the bytes of `n`; the assumption for `anyhow::Error::from` at a status code.
Intent: the `?` at globals.rs:434 and 442 (an error of the service manager is passed on). -/
theorem get_remotely_provisioned_component_name_status_error (root : anyhow.Error → ErrRoot)
    (hown : ExternalsMore.StrToOwnedSpec) (hpush : ExternalsMore.StringPushStrSpec)
    (hderef : ExternalsMore.StringDerefSpec) (hfrom : StatusCodeFromSpec root)
    (sl : SecLevel) (n : String) (hn : rpcInstanceName sl = some n) (st : binder.StatusCode)
    (hdecl : ∀ s1 : Str, s1.val = ExternalsMore.utf8Bytes n →
      binder.is_declared s1 = ok (.Err st)) :
    ∃ e, globals.get_remotely_provisioned_component_name sl = ok (.Err e) ∧
      root e = ErrRoot.other := by
  sorry

end Keystore2Verify.Globals
