/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.EcCrypto
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `ECDHPrivateKey::public_key`

Specifications for serializing the public key of an `ECDHPrivateKey`.

Source: "keystore2/src/ec_crypto.rs"
-/

namespace Keystore2Verify.EcCrypto
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

/-- conditional: if `ec_key_get0_public_key` gives the point `pt`, `get_point` gives `eps` and
`ec_point_point_to_oct eps` returns `Ok v`, then `public_key` returns `Ok v`. Hypotheses: the shared
assumptions for `from_str_nonconst`, `format` and the `context` of a crypto error (`CryptoCtxSpec`),
and the three outcomes. -/
theorem public_key_ok (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : CryptoCtxSpec root (alloc.vec.Vec Std.U8))
    (self : ec_crypto.ECDHPrivateKey) (pt : keystore2_crypto.BorrowedECPoint)
    (eps : keystore2_crypto_bindgen.ec_point_st) (v : alloc.vec.Vec Std.U8)
    (hkey : keystore2_crypto.ec_key_get0_public_key self = ok pt)
    (hpt : keystore2_crypto.BorrowedECPoint.get_point pt = ok eps)
    (hoct : keystore2_crypto.ec_point_point_to_oct eps = ok (.Ok v)) :
    ec_crypto.ECDHPrivateKey.public_key self = ok (.Ok v) := by
  obtain ⟨a, ha⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:48: marshalling failed")
  obtain ⟨s, hs⟩ := hfmt a
  unfold ec_crypto.ECDHPrivateKey.public_key
  simp [hkey, hpt, hoct, ha, hs, core.hint.must_use, hctx.1]

/-- conditional: under the hypotheses of `public_key_ok` and the length assumption
`EcPointPointToOctSpec`, `public_key` returns `Ok v` and `v` has between 1 and 133 bytes. -/
theorem public_key_ok_length (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : CryptoCtxSpec root (alloc.vec.Vec Std.U8)) (hlen : EcPointPointToOctSpec)
    (self : ec_crypto.ECDHPrivateKey) (pt : keystore2_crypto.BorrowedECPoint)
    (eps : keystore2_crypto_bindgen.ec_point_st) (v : alloc.vec.Vec Std.U8)
    (hkey : keystore2_crypto.ec_key_get0_public_key self = ok pt)
    (hpt : keystore2_crypto.BorrowedECPoint.get_point pt = ok eps)
    (hoct : keystore2_crypto.ec_point_point_to_oct eps = ok (.Ok v)) :
    ec_crypto.ECDHPrivateKey.public_key self = ok (.Ok v) ∧
      1 ≤ v.val.length ∧ v.val.length ≤ 133 := by
  exact ⟨public_key_ok root hargs hfmt hctx self pt eps v hkey hpt hoct,
    hlen _ _ hoct⟩

/-- conditional: if `ec_key_get0_public_key` gives the point `pt`, `get_point` gives `eps` and
`ec_point_point_to_oct eps` returns `Err e`, then `public_key` returns an error whose root cause is
the crypto error `e`. Hypotheses: the same assumptions as `public_key_ok`, and the three
outcomes. -/
theorem public_key_err (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : CryptoCtxSpec root (alloc.vec.Vec Std.U8))
    (self : ec_crypto.ECDHPrivateKey) (pt : keystore2_crypto.BorrowedECPoint)
    (eps : keystore2_crypto_bindgen.ec_point_st) (e : keystore2_crypto.error.Error)
    (hkey : keystore2_crypto.ec_key_get0_public_key self = ok pt)
    (hpt : keystore2_crypto.BorrowedECPoint.get_point pt = ok eps)
    (hoct : keystore2_crypto.ec_point_point_to_oct eps = ok (.Err e)) :
    ∃ e', ec_crypto.ECDHPrivateKey.public_key self = ok (.Err e') ∧
      root e' = ErrRoot.crypto e := by
  obtain ⟨a, ha⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:48: marshalling failed")
  obtain ⟨s, hs⟩ := hfmt a
  obtain ⟨e', h1, h2⟩ := hctx.2 e s
  refine ⟨e', ?_, h2⟩
  unfold ec_crypto.ECDHPrivateKey.public_key
  simp [hkey, hpt, hoct, ha, hs, core.hint.must_use, h1]

/-- conditional: if `get_point` returns `fail x` on the point of the key, then
`public_key` returns the same `fail x`. In the Rust source `ec_point_point_to_oct` follows
`get_point`. Hypotheses: the outcomes of `ec_key_get0_public_key` and `get_point`.
No shared assumption is needed.
-/
theorem public_key_fail_get_point (self : ec_crypto.ECDHPrivateKey)
    (pt : keystore2_crypto.BorrowedECPoint) (x : Error)
    (hkey : keystore2_crypto.ec_key_get0_public_key self = ok pt)
    (hpt : keystore2_crypto.BorrowedECPoint.get_point pt = fail x) :
    ec_crypto.ECDHPrivateKey.public_key self = fail x := by
  unfold ec_crypto.ECDHPrivateKey.public_key
  simp [hkey, hpt]

/-- Length bounds on the public key bytes returned to the caller. -/
theorem public_key_ok_length_of_result (root : anyhow.Error → ErrRoot)
    (hctx : CryptoCtxSpec root (alloc.vec.Vec Std.U8)) (hlen : EcPointPointToOctSpec)
    (self : ec_crypto.ECDHPrivateKey) (v : alloc.vec.Vec Std.U8)
    (h : ec_crypto.ECDHPrivateKey.public_key self = ok (.Ok v)) :
    1 ≤ v.val.length ∧ v.val.length ≤ 133 := by
  unfold ec_crypto.ECDHPrivateKey.public_key at h
  cases hk : keystore2_crypto.ec_key_get0_public_key self with
  | ret pt =>
    cases hp : keystore2_crypto.BorrowedECPoint.get_point pt with
    | ret eps =>
      cases ho : keystore2_crypto.ec_point_point_to_oct eps with
      | ret r =>
        open core.fmt.Arguments in
        cases hA : from_str_nonconst (toStr
            "keystore2/src/ec_crypto.rs:48: marshalling failed") with
        | ret a =>
          cases hF : alloc.fmt.format a with
          | ret s =>
            cases r with
            | Ok v' =>
              simp only [hk, hp, ho, hA, hF, core.hint.must_use, hctx.1, bind_ok, ok.injEq,
                core.result.Result.Ok.injEq] at h
              subst h
              exact hlen _ _ ho
            | Err e =>
              obtain ⟨e', h1, _⟩ := hctx.2 e s
              simp [hk, hp, ho, hA, hF, core.hint.must_use, h1] at h
          | vis i k => simp [hk, hp, ho, hA, hF] at h
          | div => simp [hk, hp, ho, hA, hF] at h
        | vis i k => simp [hk, hp, ho, hA] at h
        | div => simp [hk, hp, ho, hA] at h
      | vis i k => simp [hk, hp, ho] at h
      | div => simp [hk, hp, ho] at h
    | vis i k => simp [hk, hp] at h
    | div => simp [hk, hp] at h
  | vis i k => simp [hk] at h
  | div => simp [hk] at h

end Keystore2Verify.EcCrypto

namespace keystore2.ec_crypto.ECDHPrivateKey
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.EcCrypto Keystore2Verify.SpecStyle
open Keystore2Verify.StepAdapters

/-- **Spec theorem for `keystore2::ec_crypto::ECDHPrivateKey::public_key`**

Serializes the public key of `self` by extracting the curve point via external
`keystore2_crypto::ec_key_get0_public_key` (`h_key`) and `BorrowedECPoint::get_point` (`h_pt`),
then encoding it with `keystore2_crypto::ec_point_point_to_oct` (`h_oct`). On `Ok v`, returns
`Ok v` with `1 ≤ v.val.length ≤ 133` under `EcPointPointToOctSpec` (`h_len`); on `Err e`, attaches
context preserving `ErrRoot.crypto e` under `CryptoCtxSpec` (`h_ctx`).
Intent: ec_crypto.rs:46-49. -/
@[step]
theorem public_key_spec (root : anyhow.Error → ErrRoot)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (h_fmt : AllocFmtFormatSpec)
    (h_ctx : CryptoCtxSpec root (alloc.vec.Vec Std.U8))
    (h_len : EcPointPointToOctSpec)
    (self : ec_crypto.ECDHPrivateKey)
    (point : keystore2_crypto.BorrowedECPoint)
    (eps : keystore2_crypto_bindgen.ec_point_st)
    (r0 : core.result.Result (alloc.vec.Vec Std.U8) keystore2_crypto.error.Error)
    (h_key : keystore2_crypto.ec_key_get0_public_key self = ok point)
    (h_pt : keystore2_crypto.BorrowedECPoint.get_point point = ok eps)
    (h_oct : keystore2_crypto.ec_point_point_to_oct eps = ok r0) :
    public_key self ⦃ (result : core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) =>
      match r0 with
      | .Ok v =>
        result = .Ok v ∧
        1 ≤ v.val.length ∧ v.val.length ≤ 133
      | .Err e =>
        ∃ e', result = .Err e' ∧ root e' = ErrRoot.crypto e ⦄ := by
  unfold public_key
  step with of_eq_ok h_key as ⟨pt, hpt⟩
  subst hpt
  step with of_eq_ok h_pt as ⟨ep, hep⟩
  subst hep
  step with of_eq_ok h_oct as ⟨r, hr⟩
  subst hr
  step*
  cases r with
  | Ok v =>
    step with of_eq_ok (h_ctx.1 v s1) as ⟨res, hres⟩
    subst hres
    step*
    exact h_len ep v h_oct
  | Err e =>
    obtain ⟨e', he', hroot⟩ := h_ctx.2 e s1
    step with of_eq_ok he' as ⟨res, hres⟩
    subst hres
    step*

end keystore2.ec_crypto.ECDHPrivateKey
