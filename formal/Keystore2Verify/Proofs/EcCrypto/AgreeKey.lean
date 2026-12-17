/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.EcCrypto
import Keystore2Verify.Proofs.Lemmas.BootLevelKeysBind
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::ec_crypto::agree_key`

Specifications for ECDH key agreement and HKDF derivation.

Source: "keystore2/src/ec_crypto.rs"
-/

namespace Keystore2Verify.EcCrypto
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open core.result.Result.Insts.CoreOpsTry renaming branch → resultBranch
open core.result.Result.Insts.CoreOpsTry_traitFromResidualResult renaming
  from_residual → resultFromResidual

/-- conditional: if the six calls of `agree_key` all return `Ok`, in this order: extract (sender
key, salt), extract (recipient key, first output), `ec_point_oct_to_point other` with `get_point`,
`ecdh_compute_key` (with `version`), extract (secret, second output), expand (32 bytes, info
`aesKeyInfo`), then `agree_key` returns `Ok key`, the output of the last call. Hypotheses: the
shared assumptions for `from_str_nonconst`, `format` and `context` (`CryptoCtxSpec` at `ZVec` and
`OwnedECPoint`), and the outcomes of the calls and of the `deref` of each vector. -/
theorem agree_key_ok (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hz : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (hp : CryptoCtxSpec root keystore2_crypto.OwnedECPoint)
    (self : ec_crypto.ECDHPrivateKey) (salt other sender recipient : Slice Std.U8)
    (version : keystore2_crypto.EcdhComputeKeyVersion)
    (k1 : keystore2_crypto.zvec.ZVec)
    (s1 : Slice Std.U8)
    (k2 : keystore2_crypto.zvec.ZVec)
    (p : keystore2_crypto.OwnedECPoint) (eps : keystore2_crypto_bindgen.ec_point_st)
    (sec : keystore2_crypto.zvec.ZVec)
    (ss s2 : Slice Std.U8) (k3 : keystore2_crypto.zvec.ZVec)
    (s3 : Slice Std.U8) (key : keystore2_crypto.zvec.ZVec)
    (hext1 : keystore2_crypto.hkdf_extract sender salt = ok (.Ok k1))
    (hd1 : zvecDeref k1 = ok s1)
    (hext2 : keystore2_crypto.hkdf_extract recipient s1 = ok (.Ok k2))
    (hoct : keystore2_crypto.ec_point_oct_to_point other = ok (.Ok p))
    (hgp : keystore2_crypto.OwnedECPoint.get_point p = ok eps)
    (hecdh : keystore2_crypto.ecdh_compute_key eps self version = ok (.Ok sec))
    (hds : zvecDeref sec = ok ss) (hd2 : zvecDeref k2 = ok s2)
    (hext3 : keystore2_crypto.hkdf_extract ss s2 = ok (.Ok k3))
    (hd3 : zvecDeref k3 = ok s3)
    (hexp : keystore2_crypto.hkdf_expand keystore2_crypto.AES_256_KEY_LENGTH s3 aesKeyInfo =
      ok (.Ok key)) :
    ec_crypto.ECDHPrivateKey.agree_key self salt other sender recipient version = ok (.Ok key) := by
  obtain ⟨a1, h1⟩ :=
    hargs (toStr "keystore2/src/ec_crypto.rs:63: hkdf_extract on sender_public_key failed")
  obtain ⟨a2, h2⟩ :=
    hargs (toStr "keystore2/src/ec_crypto.rs:65: hkdf_extract on recipient_public_key failed")
  obtain ⟨a3, h3⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:67: ec_point_oct_to_point failed")
  obtain ⟨a4, h4⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:69: ecdh_compute_key failed")
  obtain ⟨a5, h5⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:70: hkdf_extract on secret failed")
  obtain ⟨a6, h6⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:73: hkdf_expand failed")
  obtain ⟨t1, g1⟩ := hfmt a1
  obtain ⟨t2, g2⟩ := hfmt a2
  obtain ⟨t3, g3⟩ := hfmt a3
  obtain ⟨t4, g4⟩ := hfmt a4
  obtain ⟨t5, g5⟩ := hfmt a5
  obtain ⟨t6, g6⟩ := hfmt a6
  have hz1 := hz.1
  have hp1 := hp.1
  unfold aesKeyInfo at hexp
  unfold ec_crypto.ECDHPrivateKey.agree_key
  simp [hext1, hd1, hext2, hoct, hgp, hecdh, hds, hd2, hext3, hd3, hexp, hz1, hp1, lift, h1, g1,
    h2, g2, h3, g3, h4, g4, h5, g5, h6, g6, core.hint.must_use,
    resultBranch]

/-- conditional: under the hypotheses of `agree_key_ok` and the length assumption
`KeystoreCryptoHkdfExpandSpec`, `agree_key` returns `Ok key` and `key` has 32 bytes. -/
theorem agree_key_ok_length (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hz : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (hp : CryptoCtxSpec root keystore2_crypto.OwnedECPoint)
    (self : ec_crypto.ECDHPrivateKey) (salt other sender recipient : Slice Std.U8)
    (version : keystore2_crypto.EcdhComputeKeyVersion)
    (hlen : KeystoreCryptoHkdfExpandSpec)
    (k1 : keystore2_crypto.zvec.ZVec)
    (s1 : Slice Std.U8)
    (k2 : keystore2_crypto.zvec.ZVec)
    (p : keystore2_crypto.OwnedECPoint) (eps : keystore2_crypto_bindgen.ec_point_st)
    (sec : keystore2_crypto.zvec.ZVec)
    (ss s2 : Slice Std.U8) (k3 : keystore2_crypto.zvec.ZVec)
    (s3 : Slice Std.U8) (key : keystore2_crypto.zvec.ZVec)
    (hext1 : keystore2_crypto.hkdf_extract sender salt = ok (.Ok k1))
    (hd1 : zvecDeref k1 = ok s1)
    (hext2 : keystore2_crypto.hkdf_extract recipient s1 = ok (.Ok k2))
    (hoct : keystore2_crypto.ec_point_oct_to_point other = ok (.Ok p))
    (hgp : keystore2_crypto.OwnedECPoint.get_point p = ok eps)
    (hecdh : keystore2_crypto.ecdh_compute_key eps self version = ok (.Ok sec))
    (hds : zvecDeref sec = ok ss) (hd2 : zvecDeref k2 = ok s2)
    (hext3 : keystore2_crypto.hkdf_extract ss s2 = ok (.Ok k3))
    (hd3 : zvecDeref k3 = ok s3)
    (hexp : keystore2_crypto.hkdf_expand keystore2_crypto.AES_256_KEY_LENGTH s3 aesKeyInfo =
      ok (.Ok key)) :
    ec_crypto.ECDHPrivateKey.agree_key self salt other sender recipient version = ok
    (.Ok key) ∧ ∃ s, zvecDeref key = ok s ∧ s.length = 32 := by
  refine ⟨agree_key_ok root hargs hfmt hz hp self salt other sender recipient version k1 s1 k2 p
    eps sec ss s2 k3 s3 key hext1 hd1 hext2 hoct hgp hecdh hds hd2 hext3 hd3 hexp, ?_⟩
  obtain ⟨s, hs, hl⟩ := hlen _ _ _ _ hexp
  exact ⟨s, hs, by simpa [keystore2_crypto.AES_256_KEY_LENGTH] using hl⟩

/-- conditional: if the first extract returns `Err e`, then `agree_key` returns an error whose root
cause is the crypto error `e`. Hypotheses: the shared assumptions for `from_str_nonconst` and
`format`, the `context` assumption `CryptoCtxSpec` at `ZVec`, and the outcome of this call. In the
Rust source the `?` of line 63 returns at this point, before the second extract is called. -/
theorem agree_key_err_sender_extract (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hz : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (self : ec_crypto.ECDHPrivateKey) (salt other sender recipient : Slice Std.U8)
    (version : keystore2_crypto.EcdhComputeKeyVersion)
    (e : keystore2_crypto.error.Error)
    (hext1 : keystore2_crypto.hkdf_extract sender salt = ok (.Err e)) :
    ∃ e', ec_crypto.ECDHPrivateKey.agree_key self salt other sender recipient version = ok
    (.Err e') ∧
      root e' = ErrRoot.crypto e := by
  obtain ⟨a1, h1⟩ :=
    hargs (toStr "keystore2/src/ec_crypto.rs:63: hkdf_extract on sender_public_key failed")
  obtain ⟨t1, g1⟩ := hfmt a1
  obtain ⟨e', hc, hr⟩ := hz.2 e t1
  refine ⟨e', ?_, hr⟩
  unfold ec_crypto.ECDHPrivateKey.agree_key
  simp [hext1, hc, resultFromResidual,
    h1, g1, core.hint.must_use, resultBranch]

/-- conditional: if the first extract returns `Ok` and the second returns `Err e`, then `agree_key`
returns an error whose root cause is `e`. Hypotheses: the shared assumptions for `from_str_nonconst`
and `format`, the `context` assumption `CryptoCtxSpec` at `ZVec`, and the outcomes of the two calls
and of the `deref` of the first output. In the Rust source the `?` of line 65 returns at this point,
before the point is parsed. -/
theorem agree_key_err_recipient_extract (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hz : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (self : ec_crypto.ECDHPrivateKey) (salt other sender recipient : Slice Std.U8)
    (version : keystore2_crypto.EcdhComputeKeyVersion)
    (k1 : keystore2_crypto.zvec.ZVec)
    (s1 : Slice Std.U8)
    (hext1 : keystore2_crypto.hkdf_extract sender salt = ok (.Ok k1))
    (hd1 : zvecDeref k1 = ok s1)
    (e : keystore2_crypto.error.Error)
    (hext2 : keystore2_crypto.hkdf_extract recipient s1 = ok (.Err e)) :
    ∃ e', ec_crypto.ECDHPrivateKey.agree_key self salt other sender recipient version = ok
    (.Err e') ∧
      root e' = ErrRoot.crypto e := by
  obtain ⟨a1, h1⟩ :=
    hargs (toStr "keystore2/src/ec_crypto.rs:63: hkdf_extract on sender_public_key failed")
  obtain ⟨a2, h2⟩ :=
    hargs (toStr "keystore2/src/ec_crypto.rs:65: hkdf_extract on recipient_public_key failed")
  obtain ⟨t1, g1⟩ := hfmt a1
  obtain ⟨t2, g2⟩ := hfmt a2
  have hz1 := hz.1
  obtain ⟨e', hc, hr⟩ := hz.2 e t2
  refine ⟨e', ?_, hr⟩
  unfold ec_crypto.ECDHPrivateKey.agree_key
  simp [hext1, hd1, hext2, hz1, hc,
    resultFromResidual, h1, g1, h2, g2,
    core.hint.must_use, resultBranch]

/-- conditional: if both extracts return `Ok` and `ec_point_oct_to_point other` returns `Err e`,
then `agree_key` returns an error whose root cause is `e`. The statement assumes only that
`ec_point_oct_to_point other` returned `Err e`. In the Rust source `agree_key` returns an error
when `other` does not decode, and the point is parsed after the two extracts. Hypotheses: the
shared assumptions for `from_str_nonconst` and `format`, the `context` assumptions `CryptoCtxSpec`
at `ZVec` and `OwnedECPoint`, and the outcomes of the earlier calls and of this one. Later calls are
not assumed. -/
theorem agree_key_err_oct_to_point (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hz : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (hp : CryptoCtxSpec root keystore2_crypto.OwnedECPoint)
    (self : ec_crypto.ECDHPrivateKey) (salt other sender recipient : Slice Std.U8)
    (version : keystore2_crypto.EcdhComputeKeyVersion)
    (k1 : keystore2_crypto.zvec.ZVec)
    (s1 : Slice Std.U8)
    (k2 : keystore2_crypto.zvec.ZVec)
    (hext1 : keystore2_crypto.hkdf_extract sender salt = ok (.Ok k1))
    (hd1 : zvecDeref k1 = ok s1)
    (hext2 : keystore2_crypto.hkdf_extract recipient s1 = ok (.Ok k2))
    (e : keystore2_crypto.error.Error)
    (hoct : keystore2_crypto.ec_point_oct_to_point other = ok (.Err e)) :
    ∃ e', ec_crypto.ECDHPrivateKey.agree_key self salt other sender recipient version = ok
    (.Err e') ∧
      root e' = ErrRoot.crypto e := by
  obtain ⟨a1, h1⟩ :=
    hargs (toStr "keystore2/src/ec_crypto.rs:63: hkdf_extract on sender_public_key failed")
  obtain ⟨a2, h2⟩ :=
    hargs (toStr "keystore2/src/ec_crypto.rs:65: hkdf_extract on recipient_public_key failed")
  obtain ⟨a3, h3⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:67: ec_point_oct_to_point failed")
  obtain ⟨t1, g1⟩ := hfmt a1
  obtain ⟨t2, g2⟩ := hfmt a2
  obtain ⟨t3, g3⟩ := hfmt a3
  have hz1 := hz.1
  obtain ⟨e', hc, hr⟩ := hp.2 e t3
  refine ⟨e', ?_, hr⟩
  unfold ec_crypto.ECDHPrivateKey.agree_key
  simp [hext1, hd1, hext2, hoct, hz1, hc,
    resultFromResidual, h1, g1, h2, g2,
    h3, g3, core.hint.must_use, resultBranch]

/-- conditional: if the earlier calls return `Ok` and `ecdh_compute_key` returns `Err e`, then
`agree_key` returns an error whose root cause is `e`. Hypotheses: the shared assumptions for
`from_str_nonconst`, `format` and `context`, and the outcomes of the earlier calls and of this one.
Later calls are not assumed. -/
theorem agree_key_err_ecdh (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hz : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (hp : CryptoCtxSpec root keystore2_crypto.OwnedECPoint)
    (self : ec_crypto.ECDHPrivateKey) (salt other sender recipient : Slice Std.U8)
    (version : keystore2_crypto.EcdhComputeKeyVersion)
    (k1 : keystore2_crypto.zvec.ZVec)
    (s1 : Slice Std.U8)
    (k2 : keystore2_crypto.zvec.ZVec)
    (p : keystore2_crypto.OwnedECPoint) (eps : keystore2_crypto_bindgen.ec_point_st)
    (hext1 : keystore2_crypto.hkdf_extract sender salt = ok (.Ok k1))
    (hd1 : zvecDeref k1 = ok s1)
    (hext2 : keystore2_crypto.hkdf_extract recipient s1 = ok (.Ok k2))
    (hoct : keystore2_crypto.ec_point_oct_to_point other = ok (.Ok p))
    (hgp : keystore2_crypto.OwnedECPoint.get_point p = ok eps)
    (e : keystore2_crypto.error.Error)
    (hecdh : keystore2_crypto.ecdh_compute_key eps self version = ok (.Err e)) :
    ∃ e', ec_crypto.ECDHPrivateKey.agree_key self salt other sender recipient version = ok
    (.Err e') ∧
      root e' = ErrRoot.crypto e := by
  obtain ⟨a1, h1⟩ :=
    hargs (toStr "keystore2/src/ec_crypto.rs:63: hkdf_extract on sender_public_key failed")
  obtain ⟨a2, h2⟩ :=
    hargs (toStr "keystore2/src/ec_crypto.rs:65: hkdf_extract on recipient_public_key failed")
  obtain ⟨a3, h3⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:67: ec_point_oct_to_point failed")
  obtain ⟨a4, h4⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:69: ecdh_compute_key failed")
  obtain ⟨t1, g1⟩ := hfmt a1
  obtain ⟨t2, g2⟩ := hfmt a2
  obtain ⟨t3, g3⟩ := hfmt a3
  obtain ⟨t4, g4⟩ := hfmt a4
  have hz1 := hz.1
  have hp1 := hp.1
  obtain ⟨e', hc, hr⟩ := hz.2 e t4
  refine ⟨e', ?_, hr⟩
  unfold ec_crypto.ECDHPrivateKey.agree_key
  simp [hext1, hd1, hext2, hoct, hgp, hecdh, hz1, hp1, hc,
    resultFromResidual, h1, g1, h2, g2,
    h3, g3, h4, g4, core.hint.must_use, resultBranch]

/-- conditional: if the earlier calls return `Ok` and the third extract returns `Err e`, then
`agree_key` returns an error whose root cause is `e`. Hypotheses: the shared assumptions for
`from_str_nonconst`, `format` and `context`, and the outcomes of the earlier calls and of this one.
Later calls are not assumed. -/
theorem agree_key_err_secret_extract (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hz : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (hp : CryptoCtxSpec root keystore2_crypto.OwnedECPoint)
    (self : ec_crypto.ECDHPrivateKey) (salt other sender recipient : Slice Std.U8)
    (version : keystore2_crypto.EcdhComputeKeyVersion)
    (k1 : keystore2_crypto.zvec.ZVec)
    (s1 : Slice Std.U8)
    (k2 : keystore2_crypto.zvec.ZVec)
    (p : keystore2_crypto.OwnedECPoint) (eps : keystore2_crypto_bindgen.ec_point_st)
    (sec : keystore2_crypto.zvec.ZVec)
    (hext1 : keystore2_crypto.hkdf_extract sender salt = ok (.Ok k1))
    (hd1 : zvecDeref k1 = ok s1)
    (hext2 : keystore2_crypto.hkdf_extract recipient s1 = ok (.Ok k2))
    (hoct : keystore2_crypto.ec_point_oct_to_point other = ok (.Ok p))
    (hgp : keystore2_crypto.OwnedECPoint.get_point p = ok eps)
    (hecdh : keystore2_crypto.ecdh_compute_key eps self version = ok (.Ok sec))
    (e : keystore2_crypto.error.Error)
    (ss s2 : Slice Std.U8) (hds : zvecDeref sec = ok ss) (hd2 : zvecDeref k2 = ok s2)
    (hext3 : keystore2_crypto.hkdf_extract ss s2 = ok (.Err e)) :
    ∃ e', ec_crypto.ECDHPrivateKey.agree_key self salt other sender recipient version = ok
    (.Err e') ∧
      root e' = ErrRoot.crypto e := by
  obtain ⟨a1, h1⟩ :=
    hargs (toStr "keystore2/src/ec_crypto.rs:63: hkdf_extract on sender_public_key failed")
  obtain ⟨a2, h2⟩ :=
    hargs (toStr "keystore2/src/ec_crypto.rs:65: hkdf_extract on recipient_public_key failed")
  obtain ⟨a3, h3⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:67: ec_point_oct_to_point failed")
  obtain ⟨a4, h4⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:69: ecdh_compute_key failed")
  obtain ⟨a5, h5⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:70: hkdf_extract on secret failed")
  obtain ⟨t1, g1⟩ := hfmt a1
  obtain ⟨t2, g2⟩ := hfmt a2
  obtain ⟨t3, g3⟩ := hfmt a3
  obtain ⟨t4, g4⟩ := hfmt a4
  obtain ⟨t5, g5⟩ := hfmt a5
  have hz1 := hz.1
  have hp1 := hp.1
  obtain ⟨e', hc, hr⟩ := hz.2 e t5
  refine ⟨e', ?_, hr⟩
  unfold ec_crypto.ECDHPrivateKey.agree_key
  simp [hext1, hd1, hext2, hoct, hgp, hecdh, hds, hd2, hext3, hz1, hp1, hc,
    resultFromResidual, h1, g1, h2, g2,
    h3, g3, h4, g4, h5, g5, core.hint.must_use, resultBranch]

/-- conditional: if the earlier calls return `Ok` and `hkdf_expand` returns `Err e`, then
`agree_key` returns an error whose root cause is `e`. Hypotheses: the shared assumptions for
`from_str_nonconst`, `format` and `context`, and the outcomes of the earlier calls and of this one.
Later calls are not assumed. -/
theorem agree_key_err_expand (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hz : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (hp : CryptoCtxSpec root keystore2_crypto.OwnedECPoint)
    (self : ec_crypto.ECDHPrivateKey) (salt other sender recipient : Slice Std.U8)
    (version : keystore2_crypto.EcdhComputeKeyVersion)
    (k1 : keystore2_crypto.zvec.ZVec)
    (s1 : Slice Std.U8)
    (k2 : keystore2_crypto.zvec.ZVec)
    (p : keystore2_crypto.OwnedECPoint) (eps : keystore2_crypto_bindgen.ec_point_st)
    (sec : keystore2_crypto.zvec.ZVec)
    (ss s2 : Slice Std.U8) (k3 : keystore2_crypto.zvec.ZVec)
    (hext1 : keystore2_crypto.hkdf_extract sender salt = ok (.Ok k1))
    (hd1 : zvecDeref k1 = ok s1)
    (hext2 : keystore2_crypto.hkdf_extract recipient s1 = ok (.Ok k2))
    (hoct : keystore2_crypto.ec_point_oct_to_point other = ok (.Ok p))
    (hgp : keystore2_crypto.OwnedECPoint.get_point p = ok eps)
    (hecdh : keystore2_crypto.ecdh_compute_key eps self version = ok (.Ok sec))
    (hds : zvecDeref sec = ok ss) (hd2 : zvecDeref k2 = ok s2)
    (hext3 : keystore2_crypto.hkdf_extract ss s2 = ok (.Ok k3))
    (e : keystore2_crypto.error.Error)
    (s3 : Slice Std.U8) (hd3 : zvecDeref k3 = ok s3)
    (hexp : keystore2_crypto.hkdf_expand keystore2_crypto.AES_256_KEY_LENGTH s3 aesKeyInfo =
      ok (.Err e)) :
    ∃ e', ec_crypto.ECDHPrivateKey.agree_key self salt other sender recipient version = ok
    (.Err e') ∧
      root e' = ErrRoot.crypto e := by
  obtain ⟨a1, h1⟩ :=
    hargs (toStr "keystore2/src/ec_crypto.rs:63: hkdf_extract on sender_public_key failed")
  obtain ⟨a2, h2⟩ :=
    hargs (toStr "keystore2/src/ec_crypto.rs:65: hkdf_extract on recipient_public_key failed")
  obtain ⟨a3, h3⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:67: ec_point_oct_to_point failed")
  obtain ⟨a4, h4⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:69: ecdh_compute_key failed")
  obtain ⟨a5, h5⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:70: hkdf_extract on secret failed")
  obtain ⟨a6, h6⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:73: hkdf_expand failed")
  obtain ⟨t1, g1⟩ := hfmt a1
  obtain ⟨t2, g2⟩ := hfmt a2
  obtain ⟨t3, g3⟩ := hfmt a3
  obtain ⟨t4, g4⟩ := hfmt a4
  obtain ⟨t5, g5⟩ := hfmt a5
  obtain ⟨t6, g6⟩ := hfmt a6
  have hz1 := hz.1
  have hp1 := hp.1
  obtain ⟨e', hc, hr⟩ := hz.2 e t6
  refine ⟨e', ?_, hr⟩
  unfold aesKeyInfo at hexp
  unfold ec_crypto.ECDHPrivateKey.agree_key
  simp [hext1, hd1, hext2, hoct, hgp, hecdh, hds, hd2, hext3, hd3, hexp, hz1, hp1, hc,
    resultFromResidual, lift, h1, g1, h2,
    g2, h3, g3, h4, g4, h5, g5, h6, g6, core.hint.must_use,
    resultBranch]

/-- A `context` call that returns `ok c'` on `r` either keeps an `Ok` or turns an `Err` into an
`Err`. -/
private theorem ctx_cases {T E Er C : Type} {rootE : E → ErrRoot} {root : Er → ErrRoot}
    {ctx : core.result.Result T E → C → Result (core.result.Result T Er)}
    (hl : ResultContextAssumption rootE root ctx) (r : core.result.Result T E) (c : C)
    (c' : core.result.Result T Er) (h : ctx r c = ok c') :
    (∃ v, r = .Ok v ∧ c' = .Ok v) ∨ (∃ e e', r = .Err e ∧ c' = .Err e') := by
  cases r with
  | Ok v => left; rw [hl.1 v c] at h; simp only [ok.injEq] at h; subst h; exact ⟨v, rfl, rfl⟩
  | Err e =>
    right
    obtain ⟨e', h1, _⟩ := hl.2 e c
    rw [h1] at h; simp only [ok.injEq] at h; subst h; exact ⟨e, _, rfl, rfl⟩

/-- Only the final expand and its context determine the length of an observed success. -/
theorem agree_key_ok_length_of_result (root : anyhow.Error → ErrRoot)
    (hz : CryptoCtxSpec root keystore2_crypto.zvec.ZVec) (hlen : KeystoreCryptoHkdfExpandSpec)
    (self : ec_crypto.ECDHPrivateKey) (salt other sender recipient : Slice Std.U8)
    (version : keystore2_crypto.EcdhComputeKeyVersion) (key : keystore2_crypto.zvec.ZVec)
    (h : ec_crypto.ECDHPrivateKey.agree_key self salt other sender recipient version =
      ok (.Ok key)) : ∃ s, zvecDeref key = ok s ∧ s.length = 32 := by
  unfold ec_crypto.ECDHPrivateKey.agree_key at h
  simp only [Keystore2Verify.BootLevelKeys.bind_eq_ok_iff, core.hint.must_use,
    resultBranch, ok.injEq, exists_eq_left'] at h
  obtain ⟨r, hr, a, ha, t, ht, c, hc, cf, hcf, h⟩ := h
  rcases c with v | e
  swap
  · simp only [ok.injEq] at hcf; subst hcf
    simp [resultFromResidual] at h
  simp only [ok.injEq] at hcf; subst hcf
  simp only [Keystore2Verify.BootLevelKeys.bind_eq_ok_iff, ok.injEq,
    exists_eq_left'] at h
  obtain ⟨s2, hd1, r2, hr2, a2, ha2, t2, ht2, c2, hc2, cf2, hcf2, h⟩ := h
  rcases c2 with v | e
  swap
  · simp only [ok.injEq] at hcf2; subst hcf2
    simp [resultFromResidual] at h
  simp only [ok.injEq] at hcf2; subst hcf2
  simp only [Keystore2Verify.BootLevelKeys.bind_eq_ok_iff, ok.injEq,
    exists_eq_left'] at h
  obtain ⟨r4, hr4, a3, ha3, t3, ht3, c3, hc3, cf3, hcf3, h⟩ := h
  rcases c3 with v | e
  swap
  · simp only [ok.injEq] at hcf3; subst hcf3
    simp [resultFromResidual] at h
  simp only [ok.injEq] at hcf3; subst hcf3
  simp only [Keystore2Verify.BootLevelKeys.bind_eq_ok_iff, ok.injEq,
    exists_eq_left'] at h
  obtain ⟨eps, hg, r6, hr6, a4, ha4, t4, ht4, c4, hc4, cf4, hcf4, h⟩ := h
  rcases c4 with v | e
  swap
  · simp only [ok.injEq] at hcf4; subst hcf4
    simp [resultFromResidual] at h
  simp only [ok.injEq] at hcf4; subst hcf4
  simp only [Keystore2Verify.BootLevelKeys.bind_eq_ok_iff, ok.injEq,
    exists_eq_left'] at h
  obtain ⟨s9, hd4, s10, hd5, r8, hr8, a5, ha5, t5, ht5, c5, hc5, cf5, hcf5, h⟩ := h
  rcases c5 with v | e
  swap
  · simp only [ok.injEq] at hcf5; subst hcf5
    simp [resultFromResidual] at h
  simp only [ok.injEq] at hcf5; subst hcf5
  simp only [Keystore2Verify.BootLevelKeys.bind_eq_ok_iff, ok.injEq,
    exists_eq_left'] at h
  obtain ⟨s13, hd6, s14, hl14, r10, hr10, a6, ha6, t6, ht6, c6, hc6, cf6, hcf6, h⟩ := h
  rcases ctx_cases hz _ _ _ hc6 with ⟨v6, rfl, rfl⟩ | ⟨e, e', rfl, rfl⟩
  swap
  · simp only [ok.injEq] at hcf6; subst hcf6
    simp [resultFromResidual] at h
  simp only [ok.injEq] at hcf6; subst hcf6
  simp only [ok.injEq, core.result.Result.Ok.injEq] at h; subst h
  obtain ⟨s, hs, hl⟩ := hlen _ _ _ _ hr10
  exact ⟨s, hs, by simpa [keystore2_crypto.AES_256_KEY_LENGTH] using hl⟩

end Keystore2Verify.EcCrypto

namespace keystore2.ec_crypto.ECDHPrivateKey
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.EcCrypto Keystore2Verify.SpecStyle
open Keystore2Verify.StepAdapters

private theorem agree_from_residual_err (e : anyhow.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      keystore2_crypto.zvec.ZVec (core.convert.FromSame anyhow.Error) (.Err e) =
      ok (.Err e) := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

/-- **Spec theorem for `keystore2::ec_crypto::ECDHPrivateKey::agree_key`**

Derives a 32-byte AES-256-GCM key via ECDH and HKDF using external `hkdf_extract` (`h_ext`),
`ec_point_oct_to_point` (`h_oct`), `OwnedECPoint::get_point` (`h_gp`), `ecdh_compute_key`
(`h_ecdh`), `hkdf_expand` (`h_exp`), and `ZVec::deref` (`h_deref`). On `Ok key`, guarantees `key`
has exact length 32 bytes under `KeystoreCryptoHkdfExpandSpec` (`h_len`). On `Err e'`, guarantees
`root e' = ErrRoot.crypto ce` for a crypto error `ce` returned by one of the underlying crypto
calls under `CryptoCtxSpec` (`h_hz`, `h_hp`).
Intent: ec_crypto.rs:54-75. -/
@[step]
theorem agree_key_spec (root : anyhow.Error → ErrRoot)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (h_fmt : AllocFmtFormatSpec)
    (h_hz : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (h_hp : CryptoCtxSpec root keystore2_crypto.OwnedECPoint)
    (h_len : KeystoreCryptoHkdfExpandSpec)
    (h_deref : TotalAssumption zvecDeref)
    (h_ext : Total2Assumption keystore2_crypto.hkdf_extract)
    (h_oct : TotalAssumption keystore2_crypto.ec_point_oct_to_point)
    (h_gp : TotalAssumption keystore2_crypto.OwnedECPoint.get_point)
    (self : ec_crypto.ECDHPrivateKey)
    (salt other_public_key sender_public_key recipient_public_key : Slice Std.U8)
    (version : keystore2_crypto.EcdhComputeKeyVersion)
    (h_ecdh : ∀ eps, ∃ r, keystore2_crypto.ecdh_compute_key eps self version = ok r)
    (h_exp : ∀ prk, ∃ r,
      keystore2_crypto.hkdf_expand keystore2_crypto.AES_256_KEY_LENGTH prk aesKeyInfo = ok r) :
    agree_key self salt other_public_key sender_public_key recipient_public_key version
      ⦃ (result : core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) =>
      match result with
      | .Ok key =>
        ∃ s, zvecDeref key = ok s ∧ s.length = 32
      | .Err e' =>
        ∃ ce, root e' = ErrRoot.crypto ce ∧
          ((∃ a b, keystore2_crypto.hkdf_extract a b = ok (.Err ce)) ∨
           keystore2_crypto.ec_point_oct_to_point other_public_key = ok (.Err ce) ∨
           (∃ eps, keystore2_crypto.ecdh_compute_key eps self version = ok (.Err ce)) ∨
           (∃ prk, keystore2_crypto.hkdf_expand keystore2_crypto.AES_256_KEY_LENGTH prk aesKeyInfo =
             ok (.Err ce))) ⦄ := by
  unfold agree_key
  obtain ⟨r0, hr0⟩ := h_ext sender_public_key salt
  step with of_eq_ok hr0 as ⟨r, hr⟩
  subst hr
  step*
  cases r with
  | Err ce =>
    obtain ⟨e', he', hroot⟩ := h_hz.2 ce s1
    step with of_eq_ok he' as ⟨r1, hr1⟩
    subst hr1
    have hbr : core.result.Result.Insts.CoreOpsTry.branch (.Err e' :
        core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) = ok (.Break (.Err e')) := rfl
    step with of_eq_ok hbr as ⟨cf, hcf⟩
    subst hcf
    step with of_eq_ok (agree_from_residual_err e') as ⟨res, hres⟩
    subst hres
    step*
  | Ok k1 =>
    step with of_eq_ok (h_hz.1 k1 s1) as ⟨r1, hr1⟩
    subst hr1
    have hbr : core.result.Result.Insts.CoreOpsTry.branch (.Ok k1 :
        core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) = ok (.Continue k1) := rfl
    step with of_eq_ok hbr as ⟨cf, hcf⟩
    subst hcf
    obtain ⟨s2_0, hs2⟩ := h_deref k1
    step with of_eq_ok hs2 as ⟨s2, hs2'⟩
    subst hs2'
    obtain ⟨r2_0, hr2⟩ := h_ext recipient_public_key s2
    step with of_eq_ok hr2 as ⟨r2, hr2'⟩
    subst hr2'
    step*
    cases r2 with
    | Err ce =>
      obtain ⟨e', he', hroot⟩ := h_hz.2 ce s4
      step with of_eq_ok he' as ⟨r3, hr3⟩
      subst hr3
      have hbr1 : core.result.Result.Insts.CoreOpsTry.branch (.Err e' :
          core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) =
          ok (.Break (.Err e')) := rfl
      step with of_eq_ok hbr1 as ⟨cf1, hcf1⟩
      subst hcf1
      step with of_eq_ok (agree_from_residual_err e') as ⟨res, hres⟩
      subst hres
      step*
    | Ok k2 =>
      step with of_eq_ok (h_hz.1 k2 s4) as ⟨r3, hr3⟩
      subst hr3
      have hbr1 : core.result.Result.Insts.CoreOpsTry.branch (.Ok k2 :
          core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) = ok (.Continue k2) := rfl
      step with of_eq_ok hbr1 as ⟨cf1, hcf1⟩
      subst hcf1
      obtain ⟨r4_0, hr4⟩ := h_oct other_public_key
      step with of_eq_ok hr4 as ⟨r4, hr4'⟩
      subst hr4'
      step*
      cases r4 with
      | Err ce =>
        obtain ⟨e', he', hroot⟩ := h_hp.2 ce s6
        step with of_eq_ok he' as ⟨r5, hr5⟩
        subst hr5
        have hbr2 : core.result.Result.Insts.CoreOpsTry.branch (.Err e' :
            core.result.Result keystore2_crypto.OwnedECPoint anyhow.Error) =
            ok (.Break (.Err e')) := rfl
        step with of_eq_ok hbr2 as ⟨cf2, hcf2⟩
        subst hcf2
        step with of_eq_ok (agree_from_residual_err e') as ⟨res, hres⟩
        subst hres
        step*
      | Ok pt =>
        step with of_eq_ok (h_hp.1 pt s6) as ⟨r5, hr5⟩
        subst hr5
        have hbr2 : core.result.Result.Insts.CoreOpsTry.branch (.Ok pt :
            core.result.Result keystore2_crypto.OwnedECPoint anyhow.Error) =
            ok (.Continue pt) := rfl
        step with of_eq_ok hbr2 as ⟨cf2, hcf2⟩
        subst hcf2
        obtain ⟨eps_0, heps⟩ := h_gp pt
        step with of_eq_ok heps as ⟨eps, heps'⟩
        subst heps'
        obtain ⟨r6_0, hr6⟩ := h_ecdh eps
        step with of_eq_ok hr6 as ⟨r6, hr6'⟩
        subst hr6'
        step*
        cases r6 with
        | Err ce =>
          obtain ⟨e', he', hroot⟩ := h_hz.2 ce s8
          step with of_eq_ok he' as ⟨r7, hr7⟩
          subst hr7
          have hbr3 : core.result.Result.Insts.CoreOpsTry.branch (.Err e' :
              core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) =
              ok (.Break (.Err e')) := rfl
          step with of_eq_ok hbr3 as ⟨cf3, hcf3⟩
          subst hcf3
          step with of_eq_ok (agree_from_residual_err e') as ⟨res, hres⟩
          subst hres
          step*
        | Ok sec =>
          step with of_eq_ok (h_hz.1 sec s8) as ⟨r7, hr7⟩
          subst hr7
          have hbr3 : core.result.Result.Insts.CoreOpsTry.branch (.Ok sec :
              core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) =
              ok (.Continue sec) := rfl
          step with of_eq_ok hbr3 as ⟨cf3, hcf3⟩
          subst hcf3
          obtain ⟨s9_0, hs9⟩ := h_deref sec
          step with of_eq_ok hs9 as ⟨s9, hs9'⟩
          subst hs9'
          obtain ⟨s10_0, hs10⟩ := h_deref k2
          step with of_eq_ok hs10 as ⟨s10, hs10'⟩
          subst hs10'
          obtain ⟨r8_0, hr8⟩ := h_ext s9 s10
          step with of_eq_ok hr8 as ⟨r8, hr8'⟩
          subst hr8'
          step*
          cases r8 with
          | Err ce =>
            obtain ⟨e', he', hroot⟩ := h_hz.2 ce s12
            step with of_eq_ok he' as ⟨r9, hr9⟩
            subst hr9
            have hbr4 : core.result.Result.Insts.CoreOpsTry.branch (.Err e' :
                core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) =
                ok (.Break (.Err e')) := rfl
            step with of_eq_ok hbr4 as ⟨cf4, hcf4⟩
            subst hcf4
            step with of_eq_ok (agree_from_residual_err e') as ⟨res, hres⟩
            subst hres
            step*
          | Ok prk =>
            step with of_eq_ok (h_hz.1 prk s12) as ⟨r9, hr9⟩
            subst hr9
            have hbr4 : core.result.Result.Insts.CoreOpsTry.branch (.Ok prk :
                core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) =
                ok (.Continue prk) := rfl
            step with of_eq_ok hbr4 as ⟨cf4, hcf4⟩
            subst hcf4
            obtain ⟨s13_0, hs13⟩ := h_deref prk
            step with of_eq_ok hs13 as ⟨s13, hs13'⟩
            subst hs13'
            have hlift : lift (Array.to_slice (Array.make 15#usize [
                65#u8, 69#u8, 83#u8, 45#u8, 50#u8, 53#u8, 54#u8, 45#u8,
                71#u8, 67#u8, 77#u8, 32#u8, 107#u8, 101#u8, 121#u8])) = ok aesKeyInfo := rfl
            step with of_eq_ok hlift as ⟨s14, hs14⟩
            subst hs14
            obtain ⟨r10_0, hr10⟩ := h_exp s13
            step with of_eq_ok hr10 as ⟨r10, hr10'⟩
            subst hr10'
            step*
            cases r10 with
            | Err ce =>
              obtain ⟨e', he', hroot⟩ := h_hz.2 ce s16
              step with of_eq_ok he' as ⟨r11, hr11⟩
              subst hr11
              have hbr5 : core.result.Result.Insts.CoreOpsTry.branch (.Err e' :
                  core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) =
                  ok (.Break (.Err e')) := rfl
              step with of_eq_ok hbr5 as ⟨cf5, hcf5⟩
              subst hcf5
              step with of_eq_ok (agree_from_residual_err e') as ⟨res, hres⟩
              subst hres
              step*
            | Ok key =>
              step with of_eq_ok (h_hz.1 key s16) as ⟨r11, hr11⟩
              subst hr11
              have hbr5 : core.result.Result.Insts.CoreOpsTry.branch (.Ok key :
                  core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) =
                  ok (.Continue key) := rfl
              step with of_eq_ok hbr5 as ⟨cf5, hcf5⟩
              subst hcf5
              step*
              obtain ⟨s, hs, hkl⟩ := h_len _ _ _ _ hr10
              refine ⟨s, hs, ?_⟩
              rw [keystore2_crypto.AES_256_KEY_LENGTH] at hkl
              exact hkl

end keystore2.ec_crypto.ECDHPrivateKey
