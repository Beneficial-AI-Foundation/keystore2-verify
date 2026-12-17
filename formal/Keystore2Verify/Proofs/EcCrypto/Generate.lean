/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.EcCrypto
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `ECDHPrivateKey::generate`

Specifications for generating an ephemeral `ECDHPrivateKey`.

Source: "keystore2/src/ec_crypto.rs"
-/

namespace Keystore2Verify.EcCrypto
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

/-- conditional: if `ec_key_generate_key` returns `Ok k`, then `generate` returns `Ok k` (the key is
passed on unchanged). Hypotheses: the shared assumptions for `from_str_nonconst`, `format` and the
`context` of a crypto error (`CryptoCtxSpec`), and the outcome of the call. -/
theorem generate_ok (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : CryptoCtxSpec root ec_crypto.ECDHPrivateKey)
    (k : keystore2_crypto.ECKey)
    (hgen : keystore2_crypto.ec_key_generate_key = ok (.Ok k)) :
    ec_crypto.ECDHPrivateKey.generate = ok (.Ok k) := by
  obtain ⟨a, ha⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:32: generation failed")
  obtain ⟨s, hs⟩ := hfmt a
  unfold ec_crypto.ECDHPrivateKey.generate
  open core.result.Result P.Insts.CoreOpsFunctionFnOnceTupleECKeyECDHPrivateKey in
  simp [hgen, ha, hs, map, core.hint.must_use, ec_crypto.ECDHPrivateKey.constructor,
    call_once, hctx.1]

/-- conditional: if `ec_key_generate_key` returns `Err e`, then `generate` returns an error whose
root cause is the crypto error `e`. Hypotheses: the same assumptions as `generate_ok`, and the
outcome of the call. -/
theorem generate_err (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : CryptoCtxSpec root ec_crypto.ECDHPrivateKey)
    (e : keystore2_crypto.error.Error)
    (hgen : keystore2_crypto.ec_key_generate_key = ok (.Err e)) :
    ∃ e', ec_crypto.ECDHPrivateKey.generate = ok (.Err e') ∧ root e' = ErrRoot.crypto e := by
  obtain ⟨a, ha⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:32: generation failed")
  obtain ⟨s, hs⟩ := hfmt a
  obtain ⟨e', h1, h2⟩ := hctx.2 e s
  refine ⟨e', ?_, h2⟩
  unfold ec_crypto.ECDHPrivateKey.generate
  open core.result.Result P.Insts.CoreOpsFunctionFnOnceTupleECKeyECDHPrivateKey in
  simp [hgen, ha, hs, map, core.hint.must_use, ec_crypto.ECDHPrivateKey.constructor,
    call_once, h1]

end Keystore2Verify.EcCrypto

namespace keystore2.ec_crypto.ECDHPrivateKey
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.EcCrypto Keystore2Verify.SpecStyle
open Keystore2Verify.StepAdapters

/-- **Spec theorem for `keystore2::ec_crypto::ECDHPrivateKey::generate`**

Generates a fresh ECDH key pair by delegating to external `keystore2_crypto::ec_key_generate_key`
(`h_gen`). On `Ok k`, wraps and returns `Ok k` unchanged; on `Err e`, attaches context preserving
`ErrRoot.crypto e` under `CryptoCtxSpec` (`h_ctx`). Formatting uses
`CoreFmtArgumentsFromStrNonconstSpec` (`h_args`) and `AllocFmtFormatSpec` (`h_fmt`).
Intent: ec_crypto.rs:31-33. -/
@[step]
theorem generate_spec (root : anyhow.Error → ErrRoot)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (h_fmt : AllocFmtFormatSpec)
    (h_ctx : CryptoCtxSpec root ec_crypto.ECDHPrivateKey)
    (r0 : core.result.Result keystore2_crypto.ECKey keystore2_crypto.error.Error)
    (h_gen : keystore2_crypto.ec_key_generate_key = ok r0) :
    generate ⦃ (result : core.result.Result ec_crypto.ECDHPrivateKey anyhow.Error) =>
      match r0 with
      | .Ok k => result = .Ok k
      | .Err e => ∃ e', result = .Err e' ∧ root e' = ErrRoot.crypto e ⦄ := by
  unfold generate
  step with of_eq_ok h_gen as ⟨r, hr⟩
  subst hr
  cases r with
  | Ok k =>
    have hmap : core.result.Result.map
        P.Insts.CoreOpsFunctionFnOnceTupleECKeyECDHPrivateKey
        (.Ok k : core.result.Result keystore2_crypto.ECKey keystore2_crypto.error.Error)
        ec_crypto.ECDHPrivateKey.constructor = ok (.Ok k) := by
      simp only [core.result.Result.map,
        P.Insts.CoreOpsFunctionFnOnceTupleECKeyECDHPrivateKey.call_once,
        ec_crypto.ECDHPrivateKey.constructor, bind_tc_ok]
    step with of_eq_ok hmap as ⟨r1, hr1⟩
    subst hr1
    step*
    step with of_eq_ok (h_ctx.1 k s1) as ⟨res, hres⟩
    subst hres
    step*
  | Err e =>
    have hmap : core.result.Result.map
        P.Insts.CoreOpsFunctionFnOnceTupleECKeyECDHPrivateKey (.Err e)
        ec_crypto.ECDHPrivateKey.constructor = ok (.Err e) := rfl
    step with of_eq_ok hmap as ⟨r1, hr1⟩
    subst hr1
    step*
    obtain ⟨e', he', hroot⟩ := h_ctx.2 e s1
    step with of_eq_ok he' as ⟨res, hres⟩
    subst hres
    step*

end keystore2.ec_crypto.ECDHPrivateKey
