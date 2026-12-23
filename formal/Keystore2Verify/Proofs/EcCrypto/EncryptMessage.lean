/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.EcCrypto
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Proofs.EcCrypto.PublicKey
import Keystore2Verify.Proofs.EcCrypto.AgreeKey
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::ec_crypto::encrypt_message`

Specifications for ephemeral-key ECDH + AES-GCM message encryption.

Source: "keystore2/src/ec_crypto.rs"
-/

namespace Keystore2Verify.EcCrypto
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open alloc.vec
open core.result.Result.Insts core.convert

/-- Peel the first step off a successful `do` block: the bound computation succeeded. -/
private theorem enc_bind_ok {α β : Type} {c : Result α} {f : α → Result β} {y : β}
    (h : (do let a ← c; f a) = ok y) : ∃ a, c = ok a ∧ f a = ok y := by
  cases c with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-- A `context` call that satisfies the assumption and returns `Ok v` was given `Ok v`. -/
private theorem enc_ctx_ok_of {T E Er C : Type} {rE : E → ErrRoot} {rt : Er → ErrRoot}
    {ctx : core.result.Result T E → C → Result (core.result.Result T Er)}
    (hl : ResultContextAssumption rE rt ctx) (r : core.result.Result T E) (c : C) (v : T)
    (h : ctx r c = ok (.Ok v)) : r = .Ok v := by
  cases r with
  | Ok v' => rw [hl.1] at h; simp only [ok.injEq, core.result.Result.Ok.injEq] at h; rw [h]
  | Err x => obtain ⟨e, he, -⟩ := hl.2 x c; rw [he] at h; simp at h

/-- A walked `context` call that preserves `Err` and returns `Ok v` was given `Ok v`. -/
private theorem enc_walked_ctx_ok_of {T : Type} {walks : anyhow.Error → Prop}
    {root : anyhow.Error → ErrRoot}
    (hl : ExternalsMore.AnyWalkedCtxSpec walks root T)
    (herr : ExternalsMore.AnyCtxPreservesErrSpec T)
    (r : core.result.Result T anyhow.Error) (c : String) (v : T)
    (h : core.result.Result.Insts.AnyhowContext.context
      anyhow.Error.Insts.AnyhowContextExtStdError
      alloc.string.String.Insts.CoreFmtDisplay r c = ok (.Ok v)) : r = .Ok v := by
  cases r with
  | Ok v' =>
    rw [hl.1 (Or.inl rfl)] at h
    simp only [ok.injEq, core.result.Result.Ok.injEq] at h
    rw [h]
  | Err x => exact absurd h (herr x c v)

/-- conditional: if `generate`, `public_key`, `generate_salt`, `agree_key` and `aes_gcm_encrypt` all
return `Ok`, in this order, then `encrypt_message` returns `Ok (spk, salt, iv, ciphertext, tag)`:
the sender public key, the salt, the IV, the ciphertext and the tag. The key derivation uses the
salt, the recipient key as the other key, `spk` as the sender key, the recipient key again as the
recipient key, and the version `Current`. Hypotheses: the shared assumptions for
`from_str_nonconst`, `format` and `context` (at the five calls of lines 82, 83, 84, 93 and 95), and
the outcomes of the calls. -/
theorem encrypt_message_ok (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hc82 : ExternalsMore.AnyWalkedCtxSpec walks root ec_crypto.ECDHPrivateKey)
    (hc83 : ExternalsMore.AnyWalkedCtxSpec walks root (alloc.vec.Vec Std.U8))
    (hc84 : CryptoCtxSpec root (alloc.vec.Vec Std.U8))
    (hc93 : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (hc95 : CryptoCtxSpec root
      (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8))
    (recipient message : Slice Std.U8)
    (k : ec_crypto.ECDHPrivateKey)
    (spk : alloc.vec.Vec Std.U8)
    (salt : alloc.vec.Vec Std.U8)
    (key : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8) (ct iv tag : alloc.vec.Vec Std.U8)
    (hg : ec_crypto.ECDHPrivateKey.generate = ok (.Ok k))
    (hpk : ec_crypto.ECDHPrivateKey.public_key k = ok (.Ok spk))
    (hs : keystore2_crypto.generate_salt = ok (.Ok salt))
    (ha : ec_crypto.ECDHPrivateKey.agree_key k (Vec.deref salt) recipient
      (Vec.deref spk) recipient keystore2_crypto.EcdhComputeKeyVersion.Current =
      ok (.Ok key))
    (hd : zvecDeref key = ok ks)
    (he : keystore2_crypto.aes_gcm_encrypt message ks = ok (.Ok (ct, iv, tag))) :
    ec_crypto.ECDHPrivateKey.encrypt_message recipient message = ok
    (.Ok (spk, salt, iv, ct, tag)) := by
  obtain ⟨a82, h82⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:82: generate failed")
  obtain ⟨s82, f82⟩ := hfmt a82
  obtain ⟨a83, h83⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:83: public_key failed")
  obtain ⟨s83, f83⟩ := hfmt a83
  obtain ⟨a84, h84⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:84: generate_salt failed")
  obtain ⟨s84, f84⟩ := hfmt a84
  obtain ⟨a93, h93⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:93: agree_key failed")
  obtain ⟨s93, f93⟩ := hfmt a93
  obtain ⟨a95, h95⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:95: aes_gcm_encrypt failed")
  obtain ⟨s95, f95⟩ := hfmt a95
  unfold ec_crypto.ECDHPrivateKey.encrypt_message
  simp [hg, hpk, hs, ha, hd, he, h82, f82, h83, f83, h84, f84, h93, f93, h95, f95,
    core.hint.must_use, CoreOpsTry.branch,
    CoreOpsTry_traitFromResidualResult.from_residual,
    FromSame.from, hc82.1, hc83.1, hc84.1, hc93.1, hc95.1]

/-- conditional: under the hypotheses of `encrypt_message_ok` and the length assumptions
`KeystoreCryptoGenerateSaltSpec` and `AesGcmEncryptSpec`, the result of `encrypt_message` has a salt
of 16 bytes, an IV of 12 bytes, a tag of 16 bytes and a ciphertext as long as `message`. -/
theorem encrypt_message_ok_lengths (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hc82 : ExternalsMore.AnyWalkedCtxSpec walks root ec_crypto.ECDHPrivateKey)
    (hc83 : ExternalsMore.AnyWalkedCtxSpec walks root (alloc.vec.Vec Std.U8))
    (hc84 : CryptoCtxSpec root (alloc.vec.Vec Std.U8))
    (hc93 : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (hc95 : CryptoCtxSpec root
      (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8))
    (recipient message : Slice Std.U8)
    (hsalt : KeystoreCryptoGenerateSaltSpec) (haes : AesGcmEncryptSpec)
    (k : ec_crypto.ECDHPrivateKey)
    (spk : alloc.vec.Vec Std.U8)
    (salt : alloc.vec.Vec Std.U8)
    (key : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8) (ct iv tag : alloc.vec.Vec Std.U8)
    (hg : ec_crypto.ECDHPrivateKey.generate = ok (.Ok k))
    (hpk : ec_crypto.ECDHPrivateKey.public_key k = ok (.Ok spk))
    (hs : keystore2_crypto.generate_salt = ok (.Ok salt))
    (ha : ec_crypto.ECDHPrivateKey.agree_key k (Vec.deref salt) recipient
      (Vec.deref spk) recipient keystore2_crypto.EcdhComputeKeyVersion.Current =
      ok (.Ok key))
    (hd : zvecDeref key = ok ks)
    (he : keystore2_crypto.aes_gcm_encrypt message ks = ok (.Ok (ct, iv, tag))) :
    ec_crypto.ECDHPrivateKey.encrypt_message recipient message =
      ok (.Ok (spk, salt, iv, ct, tag)) ∧
      salt.val.length = 16 ∧ iv.val.length = 12 ∧ tag.val.length = 16 ∧
      ct.val.length = message.length := by
  have h := encrypt_message_ok walks root hargs hfmt hc82 hc83 hc84 hc93 hc95 recipient message k
    spk salt key ks ct iv tag hg hpk hs ha hd he
  obtain ⟨hct, hiv, htag⟩ := haes _ _ _ _ _ he
  exact ⟨h, hsalt _ hs, hiv, htag, hct⟩

/-- conditional: if `encrypt_message` returns `Ok (spk, salt, iv, ct, tag)`, then `spk` has between
1 and 133 bytes, `salt` has 16 bytes, `iv` has 12 bytes, `tag` has 16 bytes and `ct` is as long as
`message`. The hypothesis is the returned value; the outcomes of the calls inside are not assumed.
Hypotheses: the `context` assumptions `AnyWalkedCtxSpec` and `AnyCtxPreservesErrSpec` at line 83 and
`CryptoCtxSpec` at line 95, the vector-valued `CryptoCtxSpec`, which covers both the salt `context`
(line 84) and the `context` inside `public_key` (these assumptions let an `Ok` after `context`
come only from an `Ok` before it), the length assumptions `EcPointPointToOctSpec`,
`KeystoreCryptoGenerateSaltSpec` and `AesGcmEncryptSpec`, and the returned value. -/
theorem encrypt_message_ok_lengths_of_result (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hc83 : ExternalsMore.AnyWalkedCtxSpec walks root (alloc.vec.Vec Std.U8))
    (herr83 : ExternalsMore.AnyCtxPreservesErrSpec (alloc.vec.Vec Std.U8))
    (hc84 : CryptoCtxSpec root (alloc.vec.Vec Std.U8))
    (hc95 : CryptoCtxSpec root
      (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8))
    (hoct : EcPointPointToOctSpec) (hsalt : KeystoreCryptoGenerateSaltSpec)
    (haes : AesGcmEncryptSpec)
    (recipient message : Slice Std.U8)
    (spk salt iv ct tag : alloc.vec.Vec Std.U8)
    (h : ec_crypto.ECDHPrivateKey.encrypt_message recipient message =
      ok (.Ok (spk, salt, iv, ct, tag))) :
    (1 ≤ spk.val.length ∧ spk.val.length ≤ 133) ∧
      salt.val.length = 16 ∧ iv.val.length = 12 ∧ tag.val.length = 16 ∧
      ct.val.length = message.length := by
  unfold ec_crypto.ECDHPrivateKey.encrypt_message at h
  obtain ⟨r, -, h⟩ := enc_bind_ok h
  obtain ⟨a, -, h⟩ := enc_bind_ok h
  obtain ⟨s, -, h⟩ := enc_bind_ok h
  obtain ⟨s1, -, h⟩ := enc_bind_ok h
  obtain ⟨r1, -, h⟩ := enc_bind_ok h
  rcases r1 with k | e
  swap
  · simp [CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from] at h
  obtain ⟨cf, hcf, h⟩ := enc_bind_ok h
  simp only [CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  dsimp only at h
  obtain ⟨r2, hpk, h⟩ := enc_bind_ok h
  obtain ⟨a1, -, h⟩ := enc_bind_ok h
  obtain ⟨s2, -, h⟩ := enc_bind_ok h
  obtain ⟨s3, -, h⟩ := enc_bind_ok h
  obtain ⟨r3, hr3, h⟩ := enc_bind_ok h
  rcases r3 with spk1 | e
  swap
  · simp [CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from] at h
  obtain ⟨cf, hcf, h⟩ := enc_bind_ok h
  simp only [CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  dsimp only at h
  rw [enc_walked_ctx_ok_of hc83 herr83 _ _ _ hr3] at hpk
  obtain ⟨r4, hs4, h⟩ := enc_bind_ok h
  obtain ⟨a2, -, h⟩ := enc_bind_ok h
  obtain ⟨s4, -, h⟩ := enc_bind_ok h
  obtain ⟨s5, -, h⟩ := enc_bind_ok h
  obtain ⟨r5, hr5, h⟩ := enc_bind_ok h
  rcases r5 with salt1 | e
  swap
  · simp [CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from] at h
  obtain ⟨cf, hcf, h⟩ := enc_bind_ok h
  simp only [CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  dsimp only at h
  rw [enc_ctx_ok_of hc84 _ _ _ hr5] at hs4
  obtain ⟨r6, -, h⟩ := enc_bind_ok h
  obtain ⟨a3, -, h⟩ := enc_bind_ok h
  obtain ⟨s8, -, h⟩ := enc_bind_ok h
  obtain ⟨s9, -, h⟩ := enc_bind_ok h
  obtain ⟨r7, -, h⟩ := enc_bind_ok h
  rcases r7 with key | e
  swap
  · simp [CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from] at h
  obtain ⟨cf, hcf, h⟩ := enc_bind_ok h
  simp only [CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  dsimp only at h
  obtain ⟨s10, -, h⟩ := enc_bind_ok h
  obtain ⟨r8, hr8, h⟩ := enc_bind_ok h
  obtain ⟨a4, -, h⟩ := enc_bind_ok h
  obtain ⟨s11, -, h⟩ := enc_bind_ok h
  obtain ⟨s12, -, h⟩ := enc_bind_ok h
  obtain ⟨r9, hr9, h⟩ := enc_bind_ok h
  rcases r9 with ⟨ct1, iv1, tag1⟩ | e
  swap
  · simp [CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from] at h
  obtain ⟨cf, hcf, h⟩ := enc_bind_ok h
  simp only [CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  dsimp only at h
  rw [enc_ctx_ok_of hc95 _ _ _ hr9] at hr8
  simp only [uncurry_apply_pair, ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨hct, hiv, htag⟩ := haes _ _ _ _ _ hr8
  exact ⟨public_key_ok_length_of_result root hc84 hoct _ _ hpk, hsalt _ hs4, hiv, htag, hct⟩

/-- conditional: if `generate` returns `Err e`, then `encrypt_message` returns an error with the
same root cause as `e`. Hypotheses: the shared assumptions for `from_str_nonconst` and `format`, the
`context` assumption at line 82, and the outcome of `generate`. In the Rust source the `?` of line
82 returns at this point, before `public_key` is called, so the statement takes no assumption for
the later calls. -/
theorem encrypt_message_err_generate (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hc82 : ExternalsMore.AnyWalkedCtxSpec walks root ec_crypto.ECDHPrivateKey)
    (recipient message : Slice Std.U8)
    (e : anyhow.Error) (hwe : walks e)
    (hg : ec_crypto.ECDHPrivateKey.generate = ok (.Err e)) :
    ∃ e', ec_crypto.ECDHPrivateKey.encrypt_message recipient message = ok (.Err e') ∧
      root e' = root e := by
  obtain ⟨a82, h82⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:82: generate failed")
  obtain ⟨s82, f82⟩ := hfmt a82
  obtain ⟨e', h1, h2⟩ := hc82.2 e s82 hwe
  refine ⟨e', ?_, h2⟩
  unfold ec_crypto.ECDHPrivateKey.encrypt_message
  simp [hg, h82, f82,
    core.hint.must_use, CoreOpsTry.branch,
    CoreOpsTry_traitFromResidualResult.from_residual,
    FromSame.from, h1]

/-- conditional: if `generate` returns `Ok` and `public_key` returns `Err e`, then `encrypt_message`
returns an error with the same root cause as `e`. Hypotheses: the shared assumptions for
`from_str_nonconst` and `format`, the `context` assumptions at lines 82 and 83, and the outcomes of
the two calls. In the Rust source the `?` of line 83 returns at this point, before `generate_salt`
is called. -/
theorem encrypt_message_err_public_key (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hc82 : ExternalsMore.AnyWalkedCtxSpec walks root ec_crypto.ECDHPrivateKey)
    (hc83 : ExternalsMore.AnyWalkedCtxSpec walks root (alloc.vec.Vec Std.U8))
    (recipient message : Slice Std.U8)
    (k : ec_crypto.ECDHPrivateKey)
    (hg : ec_crypto.ECDHPrivateKey.generate = ok (.Ok k))
    (e : anyhow.Error) (hwe : walks e)
    (hpk : ec_crypto.ECDHPrivateKey.public_key k = ok (.Err e)) :
    ∃ e', ec_crypto.ECDHPrivateKey.encrypt_message recipient message = ok (.Err e') ∧
      root e' = root e := by
  obtain ⟨a82, h82⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:82: generate failed")
  obtain ⟨s82, f82⟩ := hfmt a82
  obtain ⟨a83, h83⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:83: public_key failed")
  obtain ⟨s83, f83⟩ := hfmt a83
  obtain ⟨e', h1, h2⟩ := hc83.2 e s83 hwe
  refine ⟨e', ?_, h2⟩
  unfold ec_crypto.ECDHPrivateKey.encrypt_message
  simp [hg, hpk, h82, f82, h83, f83,
    core.hint.must_use, CoreOpsTry.branch,
    CoreOpsTry_traitFromResidualResult.from_residual,
    FromSame.from, hc82.1, h1]

/-- conditional: if `generate` and `public_key` return `Ok` and `generate_salt` returns `Err e`,
then `encrypt_message` returns an error whose root cause is the crypto error `e`. Hypotheses: the
shared assumptions for `from_str_nonconst` and `format`, the `context` assumptions at lines 82, 83
and 84, and the outcomes of the three calls. In the Rust source the `?` of line 84 returns at this
point, before `agree_key` is called. -/
theorem encrypt_message_err_generate_salt (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hc82 : ExternalsMore.AnyWalkedCtxSpec walks root ec_crypto.ECDHPrivateKey)
    (hc83 : ExternalsMore.AnyWalkedCtxSpec walks root (alloc.vec.Vec Std.U8))
    (hc84 : CryptoCtxSpec root (alloc.vec.Vec Std.U8))
    (recipient message : Slice Std.U8)
    (k : ec_crypto.ECDHPrivateKey)
    (spk : alloc.vec.Vec Std.U8)
    (hg : ec_crypto.ECDHPrivateKey.generate = ok (.Ok k))
    (hpk : ec_crypto.ECDHPrivateKey.public_key k = ok (.Ok spk))
    (e : keystore2_crypto.error.Error)
    (hs : keystore2_crypto.generate_salt = ok (.Err e)) :
    ∃ e', ec_crypto.ECDHPrivateKey.encrypt_message recipient message = ok (.Err e') ∧
      root e' = ErrRoot.crypto e := by
  obtain ⟨a82, h82⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:82: generate failed")
  obtain ⟨s82, f82⟩ := hfmt a82
  obtain ⟨a83, h83⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:83: public_key failed")
  obtain ⟨s83, f83⟩ := hfmt a83
  obtain ⟨a84, h84⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:84: generate_salt failed")
  obtain ⟨s84, f84⟩ := hfmt a84
  obtain ⟨e', h1, h2⟩ := hc84.2 e s84
  refine ⟨e', ?_, h2⟩
  unfold ec_crypto.ECDHPrivateKey.encrypt_message
  simp [hg, hpk, hs, h82, f82, h83, f83, h84, f84,
    core.hint.must_use, CoreOpsTry.branch,
    CoreOpsTry_traitFromResidualResult.from_residual,
    FromSame.from, hc82.1, hc83.1, h1]

/-- conditional: if the first three steps return `Ok` and `agree_key` returns `Err e`, then
`encrypt_message` returns an error with the same root cause as `e`. The statement assumes only that
`agree_key` returned `Err e`. In the Rust source `agree_key` returns an error when
`recipient_public_key` does not decode, and the `?` of line 93 returns at this point, before
`aes_gcm_encrypt` is called. Hypotheses: the shared assumptions for `from_str_nonconst` and
`format`, the `context` assumptions at lines 82, 83, 84 and 93, and the outcomes of the calls. -/
theorem encrypt_message_err_agree_key (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hc82 : ExternalsMore.AnyWalkedCtxSpec walks root ec_crypto.ECDHPrivateKey)
    (hc83 : ExternalsMore.AnyWalkedCtxSpec walks root (alloc.vec.Vec Std.U8))
    (hc84 : CryptoCtxSpec root (alloc.vec.Vec Std.U8))
    (hc93 : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (recipient message : Slice Std.U8)
    (k : ec_crypto.ECDHPrivateKey)
    (spk : alloc.vec.Vec Std.U8)
    (salt : alloc.vec.Vec Std.U8)
    (hg : ec_crypto.ECDHPrivateKey.generate = ok (.Ok k))
    (hpk : ec_crypto.ECDHPrivateKey.public_key k = ok (.Ok spk))
    (hs : keystore2_crypto.generate_salt = ok (.Ok salt))
    (e : anyhow.Error) (hwe : walks e)
    (ha : ec_crypto.ECDHPrivateKey.agree_key k (Vec.deref salt) recipient
      (Vec.deref spk) recipient keystore2_crypto.EcdhComputeKeyVersion.Current =
      ok (.Err e)) :
    ∃ e', ec_crypto.ECDHPrivateKey.encrypt_message recipient message = ok (.Err e') ∧
      root e' = root e := by
  obtain ⟨a82, h82⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:82: generate failed")
  obtain ⟨s82, f82⟩ := hfmt a82
  obtain ⟨a83, h83⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:83: public_key failed")
  obtain ⟨s83, f83⟩ := hfmt a83
  obtain ⟨a84, h84⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:84: generate_salt failed")
  obtain ⟨s84, f84⟩ := hfmt a84
  obtain ⟨a93, h93⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:93: agree_key failed")
  obtain ⟨s93, f93⟩ := hfmt a93
  obtain ⟨e', h1, h2⟩ := hc93.2 e s93 hwe
  refine ⟨e', ?_, h2⟩
  unfold ec_crypto.ECDHPrivateKey.encrypt_message
  simp [hg, hpk, hs, ha, h82, f82, h83, f83, h84, f84, h93, f93,
    core.hint.must_use, CoreOpsTry.branch,
    CoreOpsTry_traitFromResidualResult.from_residual,
    FromSame.from, hc82.1, hc83.1, hc84.1, h1]

/-- conditional: if the first four steps return `Ok` and `aes_gcm_encrypt` returns `Err e`, then
`encrypt_message` returns an error whose root cause is the crypto error `e`. Hypotheses: the shared
assumptions for `from_str_nonconst` and `format`, the `context` assumptions at the five calls of
lines 82, 83, 84, 93 and 95, and the outcomes of the calls. -/
theorem encrypt_message_err_aes_gcm_encrypt (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hc82 : ExternalsMore.AnyWalkedCtxSpec walks root ec_crypto.ECDHPrivateKey)
    (hc83 : ExternalsMore.AnyWalkedCtxSpec walks root (alloc.vec.Vec Std.U8))
    (hc84 : CryptoCtxSpec root (alloc.vec.Vec Std.U8))
    (hc93 : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (hc95 : CryptoCtxSpec root
      (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8))
    (recipient message : Slice Std.U8)
    (k : ec_crypto.ECDHPrivateKey)
    (spk : alloc.vec.Vec Std.U8)
    (salt : alloc.vec.Vec Std.U8)
    (key : keystore2_crypto.zvec.ZVec)
    (hg : ec_crypto.ECDHPrivateKey.generate = ok (.Ok k))
    (hpk : ec_crypto.ECDHPrivateKey.public_key k = ok (.Ok spk))
    (hs : keystore2_crypto.generate_salt = ok (.Ok salt))
    (ha : ec_crypto.ECDHPrivateKey.agree_key k (Vec.deref salt) recipient
      (Vec.deref spk) recipient keystore2_crypto.EcdhComputeKeyVersion.Current =
      ok (.Ok key))
    (e : keystore2_crypto.error.Error)
    (ks : Slice Std.U8)
    (hd : zvecDeref key = ok ks)
    (he : keystore2_crypto.aes_gcm_encrypt message ks = ok (.Err e)) :
    ∃ e', ec_crypto.ECDHPrivateKey.encrypt_message recipient message = ok (.Err e') ∧
      root e' = ErrRoot.crypto e := by
  obtain ⟨a82, h82⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:82: generate failed")
  obtain ⟨s82, f82⟩ := hfmt a82
  obtain ⟨a83, h83⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:83: public_key failed")
  obtain ⟨s83, f83⟩ := hfmt a83
  obtain ⟨a84, h84⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:84: generate_salt failed")
  obtain ⟨s84, f84⟩ := hfmt a84
  obtain ⟨a93, h93⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:93: agree_key failed")
  obtain ⟨s93, f93⟩ := hfmt a93
  obtain ⟨a95, h95⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:95: aes_gcm_encrypt failed")
  obtain ⟨s95, f95⟩ := hfmt a95
  obtain ⟨e', h1, h2⟩ := hc95.2 e s95
  refine ⟨e', ?_, h2⟩
  unfold ec_crypto.ECDHPrivateKey.encrypt_message
  simp [hg, hpk, hs, ha, hd, he, h82, f82, h83, f83, h84, f84, h93, f93, h95, f95,
    core.hint.must_use, CoreOpsTry.branch,
    CoreOpsTry_traitFromResidualResult.from_residual,
    FromSame.from, hc82.1, hc83.1, hc84.1, hc93.1, h1]

end Keystore2Verify.EcCrypto

namespace keystore2.ec_crypto.ECDHPrivateKey
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.EcCrypto Keystore2Verify.SpecStyle
open Keystore2Verify.StepAdapters

private abbrev EncOut :=
  alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 ×
    alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8

private theorem enc_from_residual_err (e : anyhow.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      EncOut (core.convert.FromSame anyhow.Error) (.Err e) = ok (.Err e) := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

/-- **Spec theorem for `keystore2::ec_crypto::ECDHPrivateKey::encrypt_message`**

Encrypts `message` for `recipient_public_key` using an ephemeral sender key (`generate`), its
public key (`public_key`), a fresh salt (`generate_salt`), `agree_key` with `Current`, and
`aes_gcm_encrypt` under reachability-guarded call hypotheses. On `Ok (spk, salt, iv, ct, tag)`,
pins every output component to the exact callee outputs and guarantees the five length bounds.
On `Err e'`, traces `root e'` to the first failing callee in execution order.
Intent: ec_crypto.rs:78-97. -/
@[step]
theorem encrypt_message_spec (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (h_fmt : AllocFmtFormatSpec)
    (h_c82 : ExternalsMore.AnyWalkedCtxSpec walks root ec_crypto.ECDHPrivateKey)
    (h_c83 : ExternalsMore.AnyWalkedCtxSpec walks root (alloc.vec.Vec Std.U8))
    (h_c84 : CryptoCtxSpec root (alloc.vec.Vec Std.U8))
    (h_c93 : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (h_c95 : CryptoCtxSpec root
      (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8))
    (h_oct : EcPointPointToOctSpec)
    (h_salt_len : KeystoreCryptoGenerateSaltSpec)
    (h_aes_len : AesGcmEncryptSpec)
    (recipient_public_key message : Slice Std.U8)
    (h_gen : ∃ r, generate = ok r ∧ ∀ e, r = .Err e → walks e)
    (h_pk : ∀ k, generate = ok (.Ok k) →
      ∃ r, public_key k = ok r ∧ ∀ e, r = .Err e → walks e)
    (h_salt : ∀ k spk, generate = ok (.Ok k) → public_key k = ok (.Ok spk) →
      ∃ r, keystore2_crypto.generate_salt = ok r)
    (h_agree : ∀ k spk salt, generate = ok (.Ok k) → public_key k = ok (.Ok spk) →
      keystore2_crypto.generate_salt = ok (.Ok salt) →
      ∃ r, agree_key k (alloc.vec.Vec.deref salt) recipient_public_key
        (alloc.vec.Vec.deref spk) recipient_public_key
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok r ∧
        ∀ e, r = .Err e → walks e)
    (h_aes : ∀ k spk salt key, generate = ok (.Ok k) → public_key k = ok (.Ok spk) →
      keystore2_crypto.generate_salt = ok (.Ok salt) →
      agree_key k (alloc.vec.Vec.deref salt) recipient_public_key
        (alloc.vec.Vec.deref spk) recipient_public_key
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) →
      ∃ ks r,
        zvecDeref key = ok ks ∧ keystore2_crypto.aes_gcm_encrypt message ks = ok r) :
    encrypt_message recipient_public_key message
      ⦃ (result : core.result.Result
          (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 ×
            alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8) anyhow.Error) =>
      match result with
      | .Ok (spk, salt, iv, ct, tag) =>
        (∃ k key ks,
          generate = ok (.Ok k) ∧
          public_key k = ok (.Ok spk) ∧
          keystore2_crypto.generate_salt = ok (.Ok salt) ∧
          agree_key k (alloc.vec.Vec.deref salt) recipient_public_key
            (alloc.vec.Vec.deref spk) recipient_public_key
            keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) ∧
          zvecDeref key = ok ks ∧
          keystore2_crypto.aes_gcm_encrypt message ks = ok (.Ok (ct, iv, tag))) ∧
        1 ≤ spk.val.length ∧ spk.val.length ≤ 133 ∧
        salt.val.length = 16 ∧
        iv.val.length = 12 ∧
        tag.val.length = 16 ∧
        ct.val.length = message.length
      | .Err e' =>
        (∃ e, generate = ok (.Err e) ∧ root e' = root e) ∨
        (∃ k e, generate = ok (.Ok k) ∧ public_key k = ok (.Err e) ∧ root e' = root e) ∨
        (∃ k spk ce, generate = ok (.Ok k) ∧ public_key k = ok (.Ok spk) ∧
          keystore2_crypto.generate_salt = ok (.Err ce) ∧ root e' = ErrRoot.crypto ce) ∨
        (∃ k spk salt e, generate = ok (.Ok k) ∧ public_key k = ok (.Ok spk) ∧
          keystore2_crypto.generate_salt = ok (.Ok salt) ∧
          agree_key k (alloc.vec.Vec.deref salt) recipient_public_key
            (alloc.vec.Vec.deref spk) recipient_public_key
            keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Err e) ∧
          root e' = root e) ∨
        (∃ k spk salt key ks ce, generate = ok (.Ok k) ∧ public_key k = ok (.Ok spk) ∧
          keystore2_crypto.generate_salt = ok (.Ok salt) ∧
          agree_key k (alloc.vec.Vec.deref salt) recipient_public_key
            (alloc.vec.Vec.deref spk) recipient_public_key
            keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) ∧
          zvecDeref key = ok ks ∧
          keystore2_crypto.aes_gcm_encrypt message ks = ok (.Err ce) ∧
          root e' = ErrRoot.crypto ce) ⦄ := by
  unfold encrypt_message
  obtain ⟨r0, hr0, hw0⟩ := h_gen
  step with of_eq_ok hr0 as ⟨r, hr⟩
  subst hr
  step*
  cases r with
  | Err e =>
    obtain ⟨e', he', hroot⟩ := h_c82.2 e s1 (hw0 e rfl)
    step with of_eq_ok he' as ⟨r1, hr1⟩
    subst hr1
    have hbr : core.result.Result.Insts.CoreOpsTry.branch (.Err e' :
        core.result.Result ec_crypto.ECDHPrivateKey anyhow.Error) = ok (.Break (.Err e')) := rfl
    step with of_eq_ok hbr as ⟨cf, hcf⟩
    subst hcf
    step with of_eq_ok (enc_from_residual_err e') as ⟨res, hres⟩
    subst hres
    exact Or.inl ⟨e, hr0, hroot⟩
  | Ok k =>
    step with of_eq_ok (h_c82.1 (Or.inl rfl) k s1) as ⟨r1, hr1⟩
    subst hr1
    have hbr : core.result.Result.Insts.CoreOpsTry.branch (.Ok k :
        core.result.Result ec_crypto.ECDHPrivateKey anyhow.Error) = ok (.Continue k) := rfl
    step with of_eq_ok hbr as ⟨cf, hcf⟩
    subst hcf
    obtain ⟨r2, hr2, hw2⟩ := h_pk k hr0
    step with of_eq_ok hr2 as ⟨r2', hr2'⟩
    subst hr2'
    step*
    cases r2' with
    | Err e =>
      obtain ⟨e', he', hroot⟩ := h_c83.2 e s3 (hw2 e rfl)
      step with of_eq_ok he' as ⟨r3, hr3⟩
      subst hr3
      have hbr1 : core.result.Result.Insts.CoreOpsTry.branch (.Err e' :
          core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) = ok (.Break (.Err e')) := rfl
      step with of_eq_ok hbr1 as ⟨cf1, hcf1⟩
      subst hcf1
      step with of_eq_ok (enc_from_residual_err e') as ⟨res, hres⟩
      subst hres
      exact Or.inr (Or.inl ⟨k, e, hr0, hr2, hroot⟩)
    | Ok spk =>
      step with of_eq_ok (h_c83.1 (Or.inl rfl) spk s3) as ⟨r3, hr3⟩
      subst hr3
      have hbr1 : core.result.Result.Insts.CoreOpsTry.branch (.Ok spk :
          core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) = ok (.Continue spk) := rfl
      step with of_eq_ok hbr1 as ⟨cf1, hcf1⟩
      subst hcf1
      obtain ⟨r4, hr4⟩ := h_salt k spk hr0 hr2
      step with of_eq_ok hr4 as ⟨r4', hr4'⟩
      subst hr4'
      step*
      cases r4' with
      | Err ce =>
        obtain ⟨e', he', hroot⟩ := h_c84.2 ce s5
        step with of_eq_ok he' as ⟨r5, hr5⟩
        subst hr5
        have hbr2 : core.result.Result.Insts.CoreOpsTry.branch (.Err e' :
            core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) =
            ok (.Break (.Err e')) := rfl
        step with of_eq_ok hbr2 as ⟨cf2, hcf2⟩
        subst hcf2
        step with of_eq_ok (enc_from_residual_err e') as ⟨res, hres⟩
        subst hres
        exact Or.inr (Or.inr (Or.inl ⟨k, spk, ce, hr0, hr2, hr4, hroot⟩))
      | Ok salt =>
        step with of_eq_ok (h_c84.1 salt s5) as ⟨r5, hr5⟩
        subst hr5
        have hbr2 : core.result.Result.Insts.CoreOpsTry.branch (.Ok salt :
            core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) = ok (.Continue salt) := rfl
        step with of_eq_ok hbr2 as ⟨cf2, hcf2⟩
        subst hcf2
        obtain ⟨r6, hr6, hw6⟩ := h_agree k spk salt hr0 hr2 hr4
        step with of_eq_ok hr6 as ⟨r6', hr6'⟩
        subst hr6'
        step*
        cases r6' with
        | Err e =>
          obtain ⟨e', he', hroot⟩ := h_c93.2 e s9 (hw6 e rfl)
          step with of_eq_ok he' as ⟨r7, hr7⟩
          subst hr7
          have hbr3 : core.result.Result.Insts.CoreOpsTry.branch (.Err e' :
              core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) =
              ok (.Break (.Err e')) := rfl
          step with of_eq_ok hbr3 as ⟨cf3, hcf3⟩
          subst hcf3
          step with of_eq_ok (enc_from_residual_err e') as ⟨res, hres⟩
          subst hres
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, spk, salt, e, hr0, hr2, hr4, hr6, hroot⟩)))
        | Ok key =>
          step with of_eq_ok (h_c93.1 (Or.inl rfl) key s9) as ⟨r7, hr7⟩
          subst hr7
          have hbr3 : core.result.Result.Insts.CoreOpsTry.branch (.Ok key :
              core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) =
              ok (.Continue key) := rfl
          step with of_eq_ok hbr3 as ⟨cf3, hcf3⟩
          subst hcf3
          obtain ⟨ks_0, r8_0, hks, hr8⟩ := h_aes k spk salt key hr0 hr2 hr4 hr6
          step with of_eq_ok hks as ⟨ks, hs10⟩
          subst hs10
          step with of_eq_ok hr8 as ⟨r8, hr8'⟩
          subst hr8'
          step*
          cases r8 with
          | Err ce =>
            obtain ⟨e', he', hroot⟩ := h_c95.2 ce s12
            step with of_eq_ok he' as ⟨r9, hr9⟩
            subst hr9
            have hbr4 : core.result.Result.Insts.CoreOpsTry.branch (.Err e' :
                core.result.Result
                  (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8)
                  anyhow.Error) = ok (.Break (.Err e')) := rfl
            step with of_eq_ok hbr4 as ⟨cf4, hcf4⟩
            subst hcf4
            step with of_eq_ok (enc_from_residual_err e') as ⟨res, hres⟩
            subst hres
            exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨k, spk, salt, key, ks, ce, hr0, hr2, hr4, hr6, hks, hr8, hroot⟩)))
          | Ok enc =>
            rcases enc with ⟨ct, iv, tag⟩
            step with of_eq_ok (h_c95.1 (ct, iv, tag) s12) as ⟨r9, hr9⟩
            subst hr9
            have hbr4 : core.result.Result.Insts.CoreOpsTry.branch (.Ok (ct, iv, tag) :
                core.result.Result
                  (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8)
                  anyhow.Error) = ok (.Continue (ct, iv, tag)) := rfl
            step with of_eq_ok hbr4 as ⟨cf4, hcf4⟩
            subst hcf4
            obtain ⟨hpk_lo, hpk_hi⟩ := public_key_ok_length_of_result root h_c84 h_oct k spk hr2
            obtain ⟨hct, hiv, htag⟩ := h_aes_len message ks ct iv tag hr8
            step*
            exact ⟨⟨k, key, ks, hr0, hr2, hr4, hr6, hks, hr8⟩,
              hpk_lo, hpk_hi, h_salt_len salt hr4, hiv, htag, hct⟩

end keystore2.ec_crypto.ECDHPrivateKey
