/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.EcCrypto
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `ECDHPrivateKey::private_key`

Specifications for serializing an `ECDHPrivateKey` to bytes.

Source: "keystore2/src/ec_crypto.rs"
-/

namespace Keystore2Verify.EcCrypto
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

/-- conditional: if `ec_key_marshal_private_key key` returns `Ok z`, then `private_key key` returns
`Ok z`. Hypotheses: the shared assumptions for `from_str_nonconst`, `format` and the `context` of a
crypto error (`CryptoCtxSpec`), and the outcome of the call. -/
theorem private_key_ok (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (self : ec_crypto.ECDHPrivateKey) (z : keystore2_crypto.zvec.ZVec)
    (hm : keystore2_crypto.ec_key_marshal_private_key self = ok (.Ok z)) :
    ec_crypto.ECDHPrivateKey.private_key self = ok (.Ok z) := by
  obtain ⟨a, ha⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:42: marshalling failed")
  obtain ⟨s, hs⟩ := hfmt a
  unfold ec_crypto.ECDHPrivateKey.private_key
  simp [hm, ha, hs, core.hint.must_use, hctx.1]

/-- conditional: if `ec_key_marshal_private_key key` returns `Ok z`, then `private_key key` returns
`Ok z` and `z` has 73 bytes. Hypotheses: the assumptions of `private_key_ok`, the length assumption
`EcKeyMarshalPrivateKeySpec`, and the outcome of the call. -/
theorem private_key_ok_length (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (hlen : EcKeyMarshalPrivateKeySpec)
    (self : ec_crypto.ECDHPrivateKey) (z : keystore2_crypto.zvec.ZVec)
    (hm : keystore2_crypto.ec_key_marshal_private_key self = ok (.Ok z)) :
    ec_crypto.ECDHPrivateKey.private_key self = ok (.Ok z) ∧
      ∃ s, zvecDeref z = ok s ∧ s.length = 73 := by
  exact ⟨private_key_ok root hargs hfmt hctx self z hm, hlen self z hm⟩

/-- conditional: if `ec_key_marshal_private_key key` returns `Err e`, then `private_key key` returns
an error whose root cause is the crypto error `e`. Hypotheses: the same assumptions as
`private_key_ok`, and the outcome of the call. -/
theorem private_key_err (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (self : ec_crypto.ECDHPrivateKey) (e : keystore2_crypto.error.Error)
    (hm : keystore2_crypto.ec_key_marshal_private_key self = ok (.Err e)) :
    ∃ e', ec_crypto.ECDHPrivateKey.private_key self = ok (.Err e') ∧
      root e' = ErrRoot.crypto e := by
  obtain ⟨a, ha⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:42: marshalling failed")
  obtain ⟨s, hs⟩ := hfmt a
  obtain ⟨e', h1, h2⟩ := hctx.2 e s
  refine ⟨e', ?_, h2⟩
  unfold ec_crypto.ECDHPrivateKey.private_key
  simp [hm, ha, hs, core.hint.must_use, h1]

/-- Length of the private key bytes returned to the caller. -/
theorem private_key_ok_length_of_result (root : anyhow.Error → ErrRoot)
    (hctx : CryptoCtxSpec root keystore2_crypto.zvec.ZVec) (hlen : EcKeyMarshalPrivateKeySpec)
    (self : ec_crypto.ECDHPrivateKey) (z : keystore2_crypto.zvec.ZVec)
    (h : ec_crypto.ECDHPrivateKey.private_key self = ok (.Ok z)) :
    ∃ s, zvecDeref z = ok s ∧ s.length = 73 := by
  unfold ec_crypto.ECDHPrivateKey.private_key at h
  cases hm : keystore2_crypto.ec_key_marshal_private_key self with
  | ret r =>
    open core.fmt.Arguments in
    cases hA : from_str_nonconst (toStr
        "keystore2/src/ec_crypto.rs:42: marshalling failed") with
    | ret a =>
      cases hF : alloc.fmt.format a with
      | ret s =>
        cases r with
        | Ok z' =>
          simp only [hm, hA, hF, core.hint.must_use, hctx.1, bind_ok, ok.injEq,
            core.result.Result.Ok.injEq] at h
          subst h
          exact hlen self _ hm
        | Err e =>
          obtain ⟨e', h1, _⟩ := hctx.2 e s
          simp [hm, hA, hF, core.hint.must_use, h1] at h
      | vis i k => simp [hm, hA, hF] at h
      | div => simp [hm, hA, hF] at h
    | vis i k => simp [hm, hA] at h
    | div => simp [hm, hA] at h
  | vis i k => simp [hm] at h
  | div => simp [hm] at h

end Keystore2Verify.EcCrypto

namespace keystore2.ec_crypto.ECDHPrivateKey
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.EcCrypto Keystore2Verify.SpecStyle
open Keystore2Verify.StepAdapters

/-- **Spec theorem for `keystore2::ec_crypto::ECDHPrivateKey::private_key`**

Serializes `self` into a `ZVec` by delegating to external
`keystore2_crypto::ec_key_marshal_private_key` (`h_marshal`). On `Ok z`, returns `Ok z` with exact
length 73 bytes under `EcKeyMarshalPrivateKeySpec` (`h_len`); on `Err e`, attaches context
preserving `ErrRoot.crypto e` under `CryptoCtxSpec` (`h_ctx`). Formatting uses
`CoreFmtArgumentsFromStrNonconstSpec` (`h_args`) and `AllocFmtFormatSpec` (`h_fmt`).
Intent: ec_crypto.rs:41-43. -/
@[step]
theorem private_key_spec (root : anyhow.Error → ErrRoot)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (h_fmt : AllocFmtFormatSpec)
    (h_ctx : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (h_len : EcKeyMarshalPrivateKeySpec)
    (self : ec_crypto.ECDHPrivateKey)
    (r0 : core.result.Result keystore2_crypto.zvec.ZVec keystore2_crypto.error.Error)
    (h_marshal : keystore2_crypto.ec_key_marshal_private_key self = ok r0) :
    private_key self ⦃ (result : core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) =>
      match r0 with
      | .Ok z =>
        result = .Ok z ∧
        ∃ s, zvecDeref z = ok s ∧ s.length = 73
      | .Err e =>
        ∃ e', result = .Err e' ∧ root e' = ErrRoot.crypto e ⦄ := by
  unfold private_key
  step with of_eq_ok h_marshal as ⟨r, hr⟩
  subst hr
  step*
  cases r with
  | Ok z =>
    step with of_eq_ok (h_ctx.1 z s1) as ⟨res, hres⟩
    subst hres
    step*
    exact h_len self z h_marshal
  | Err e =>
    obtain ⟨e', he', hroot⟩ := h_ctx.2 e s1
    step with of_eq_ok he' as ⟨res, hres⟩
    subst hres
    step*

end keystore2.ec_crypto.ECDHPrivateKey
