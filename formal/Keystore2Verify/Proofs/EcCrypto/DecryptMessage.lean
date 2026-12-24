/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.EcCrypto
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Proofs.EcCrypto.AgreeKey
import Keystore2Verify.Proofs.EcCrypto.PublicKey
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Statements about `ECDHPrivateKey::decrypt_message`

`decrypt_message` derives the AES key with `agree_key` (version `Current`) and decrypts. If the
decryption returns an `Err`, the closure of `or_else` derives a second key (version
`LegacyTruncated`) and decrypts again.

In the Lean model every external call is a pure function, so two calls with equal arguments are one
value. In the Rust source each call of `agree_key` runs `hkdf_extract` on the sender key and on the
recipient key and parses the point of `other_public_key` before it uses the version, and each such
call allocates a new secret vector (`ZVec::new`, `mlock`). The second call can therefore fail at a
step that the first call passed. The theorems about the fallback cover a legacy error at a step that
depends on the version (`ecdh_compute_key` and the steps after it). A run in which one of the shared
steps (the two `hkdf_extract` calls and the point conversion) gives different outcomes in the two
attempts is outside the model. The same holds for the two `aes_gcm_decrypt` calls: if the two keys
are equal slices, the model makes the two decryptions one value, so a statement that assumes `Err`
for the first and `Ok` for the second has no instance for equal keys. The statements do not force
the keys to be equal.
-/

namespace Keystore2Verify.EcCrypto
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open alloc.vec
open core.result.Result.Insts core.convert core.result
open ec_crypto.ECDHPrivateKey.decrypt_message
open closure.Insts.CoreOpsFunctionFnOnceTupleErrorResultZVecError renaming
  call_once → closureCallOnce

/-- Peel the first step off a successful `do` block: the bound computation succeeded. -/
private theorem dec_bind_ok {α β : Type} {c : Result α} {f : α → Result β} {y : β}
    (h : (do let a ← c; f a) = ok y) : ∃ a, c = ok a ∧ f a = ok y := by
  cases c with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-- A `context` call that satisfies the assumption and returns `Ok v` was given `Ok v`. -/
private theorem dec_ctx_ok_of {T E Er C : Type} {rE : E → ErrRoot} {rt : Er → ErrRoot}
    {ctx : core.result.Result T E → C → Result (core.result.Result T Er)}
    (hl : ResultContextAssumption rE rt ctx) (r : core.result.Result T E) (c : C) (v : T)
    (h : ctx r c = ok (.Ok v)) : r = .Ok v := by
  cases r with
  | Ok v' => rw [hl.1] at h; simp only [ok.injEq, core.result.Result.Ok.injEq] at h; rw [h]
  | Err x => obtain ⟨e, he, -⟩ := hl.2 x c; rw [he] at h; simp at h

/-- conditional: if `public_key`, `agree_key` (version `Current`) and the first `aes_gcm_decrypt`
return `Ok`, then `decrypt_message` returns `Ok p`, the plaintext of that decryption. In the Rust
source `or_else` does not call its closure when the decryption returns `Ok`, so the statement takes
no assumption for the closure. Hypotheses: the shared assumptions for `from_str_nonconst` and
`format`, the `context` assumption `AnyWalkedCtxSpec` at line 117, and the outcomes of the calls. -/
theorem decrypt_message_ok (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hc : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (self : ec_crypto.ECDHPrivateKey) (sender salt iv ct tag : Slice Std.U8)
    (rpk : alloc.vec.Vec Std.U8)
    (key : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8)
    (hpk : ec_crypto.ECDHPrivateKey.public_key self = ok (.Ok rpk))
    (ha : ec_crypto.ECDHPrivateKey.agree_key self salt sender sender
      (Vec.deref rpk) keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key))
    (hd : zvecDeref key = ok ks)
    (p : keystore2_crypto.zvec.ZVec)
    (hdec : keystore2_crypto.aes_gcm_decrypt ct iv tag ks = ok (.Ok p)) :
    ec_crypto.ECDHPrivateKey.decrypt_message self sender salt iv ct tag = ok (.Ok p) := by
  obtain ⟨a1, h1⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:117: agree_key failed")
  obtain ⟨s1, f1⟩ := hfmt a1
  unfold ec_crypto.ECDHPrivateKey.decrypt_message
  simp [hpk, ha, hd, hdec, h1, f1, hc.1,
    core.hint.must_use, CoreOpsTry.branch,
    CoreOpsTry_traitFromResidualResult.from_residual,
    FromSame.from,
    Result.or_else]

/-- conditional: under the hypotheses of `decrypt_message_ok` and the length assumption
`AesGcmDecryptSpec`, the plaintext returned by `decrypt_message` is as long as `ct`. This statement
starts from a successful first attempt; `decrypt_message_ok_length_of_result` starts from the
returned value. -/
theorem decrypt_message_ok_length (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hc : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (self : ec_crypto.ECDHPrivateKey) (sender salt iv ct tag : Slice Std.U8)
    (hlen : AesGcmDecryptSpec)
    (rpk : alloc.vec.Vec Std.U8)
    (key : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8)
    (hpk : ec_crypto.ECDHPrivateKey.public_key self = ok (.Ok rpk))
    (ha : ec_crypto.ECDHPrivateKey.agree_key self salt sender sender
      (Vec.deref rpk) keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key))
    (hd : zvecDeref key = ok ks)
    (p : keystore2_crypto.zvec.ZVec)
    (hdec : keystore2_crypto.aes_gcm_decrypt ct iv tag ks = ok (.Ok p)) :
    ec_crypto.ECDHPrivateKey.decrypt_message self sender salt iv ct tag = ok
    (.Ok p) ∧ ∃ s, zvecDeref p = ok s ∧ s.length = ct.length := by
  exact ⟨decrypt_message_ok walks root hargs hfmt hc self sender salt iv ct tag rpk key ks hpk ha
    hd p hdec, hlen _ _ _ _ _ hdec⟩

/-- conditional: if `decrypt_message` returns `Ok p`, then `p` is as long as `ct`, whichever attempt
returned the plaintext. The hypothesis is the returned value; the outcomes of `public_key`,
`agree_key` and the two decryptions are not assumed. Hypotheses: the `context` assumption
`CryptoCtxSpec` at line 131, the length assumption `AesGcmDecryptSpec`, and the returned value. -/
theorem decrypt_message_ok_length_of_result (root : anyhow.Error → ErrRoot)
    (hc131 : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (hlen : AesGcmDecryptSpec)
    (self : ec_crypto.ECDHPrivateKey) (sender salt iv ct tag : Slice Std.U8)
    (p : keystore2_crypto.zvec.ZVec)
    (h : ec_crypto.ECDHPrivateKey.decrypt_message self sender salt iv ct tag = ok (.Ok p)) :
    ∃ s, zvecDeref p = ok s ∧ s.length = ct.length := by
  unfold ec_crypto.ECDHPrivateKey.decrypt_message at h
  obtain ⟨r, -, h⟩ := dec_bind_ok h
  rcases r with val | e
  swap
  · simp [CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from] at h
  obtain ⟨cf, hcf, h⟩ := dec_bind_ok h
  simp only [CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  dsimp only at h
  obtain ⟨r1, -, h⟩ := dec_bind_ok h
  obtain ⟨a, -, h⟩ := dec_bind_ok h
  obtain ⟨s1, -, h⟩ := dec_bind_ok h
  obtain ⟨s2, -, h⟩ := dec_bind_ok h
  obtain ⟨r2, -, h⟩ := dec_bind_ok h
  rcases r2 with val1 | e
  swap
  · simp [CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from] at h
  obtain ⟨cf, hcf, h⟩ := dec_bind_ok h
  simp only [CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  dsimp only at h
  obtain ⟨s3, -, h⟩ := dec_bind_ok h
  obtain ⟨r3, hr3, h⟩ := dec_bind_ok h
  rcases r3 with p' | e1
  · simp only [Result.or_else, ite_self, bind_ok, uncurry_apply_pair, ok.injEq,
      core.result.Result.Ok.injEq] at h
    subst h
    exact hlen _ _ _ _ _ hr3
  simp only [Result.or_else, closureCallOnce, uncurry_apply_pair, Std.bind_assoc, ite_self,
    bind_ok, Std.bind_pure] at h
  obtain ⟨r, -, h⟩ := dec_bind_ok h
  obtain ⟨a, -, h⟩ := dec_bind_ok h
  obtain ⟨s6, -, h⟩ := dec_bind_ok h
  obtain ⟨s7, -, h⟩ := dec_bind_ok h
  obtain ⟨r1, -, h⟩ := dec_bind_ok h
  rcases r1 with k2 | e
  swap
  · simp [CoreOpsTry.branch,
      CoreOpsTry_traitFromResidualResult.from_residual,
      FromSame.from] at h
  obtain ⟨cf, hcf, h⟩ := dec_bind_ok h
  simp only [CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  dsimp only at h
  obtain ⟨s8, -, h⟩ := dec_bind_ok h
  obtain ⟨r2, hr2, h⟩ := dec_bind_ok h
  obtain ⟨a1, -, h⟩ := dec_bind_ok h
  obtain ⟨s9, -, h⟩ := dec_bind_ok h
  obtain ⟨s10, -, h⟩ := dec_bind_ok h
  rw [dec_ctx_ok_of hc131 _ _ _ h] at hr2
  exact hlen _ _ _ _ _ hr2

/-- conditional: if `public_key` and `agree_key` (version `Current`) return `Ok`, the first
`aes_gcm_decrypt` returns `Err e1`, whatever `e1` is, `agree_key` with the version `LegacyTruncated`
returns `Ok`, and the second `aes_gcm_decrypt` returns `Ok p`, then `decrypt_message` returns `Ok
p`. Hypotheses: the shared assumptions for `from_str_nonconst` and `format`, the `context`
assumptions `AnyWalkedCtxSpec` at lines 117 and 129 and `CryptoCtxSpec` at line 131, and the
outcomes of the calls. Model limit: the two `agree_key` calls run the same `hkdf_extract` and
point-conversion steps before the version is used. A run in which one of these shared steps gives
different outcomes in the two calls is outside the model. -/
theorem decrypt_message_ok_legacy (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hc : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (hc131 : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (self : ec_crypto.ECDHPrivateKey) (sender salt iv ct tag : Slice Std.U8)
    (rpk : alloc.vec.Vec Std.U8)
    (key : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8)
    (e1 : keystore2_crypto.error.Error)
    (key2 : keystore2_crypto.zvec.ZVec)
    (ks2 : Slice Std.U8)
    (hpk : ec_crypto.ECDHPrivateKey.public_key self = ok (.Ok rpk))
    (ha : ec_crypto.ECDHPrivateKey.agree_key self salt sender sender
      (Vec.deref rpk) keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key))
    (hd : zvecDeref key = ok ks)
    (hdec1 : keystore2_crypto.aes_gcm_decrypt ct iv tag ks = ok (.Err e1))
    (ha2 : ec_crypto.ECDHPrivateKey.agree_key self salt sender sender
      (Vec.deref rpk) keystore2_crypto.EcdhComputeKeyVersion.LegacyTruncated = ok
      (.Ok key2))
    (hd2 : zvecDeref key2 = ok ks2)
    (p : keystore2_crypto.zvec.ZVec)
    (hdec2 : keystore2_crypto.aes_gcm_decrypt ct iv tag ks2 = ok (.Ok p)) :
    ec_crypto.ECDHPrivateKey.decrypt_message self sender salt iv ct tag = ok (.Ok p) := by
  obtain ⟨a1, h1⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:117: agree_key failed")
  obtain ⟨s1, f1⟩ := hfmt a1
  obtain ⟨a2, h2⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:129: agree_key failed")
  obtain ⟨s2, f2⟩ := hfmt a2
  obtain ⟨a3, h3⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:131: aes_gcm_decrypt failed")
  obtain ⟨s3, f3⟩ := hfmt a3
  unfold ec_crypto.ECDHPrivateKey.decrypt_message
  simp [hpk, ha, hd, hdec1, ha2, hd2, hdec2, h1, f1, h2, f2, h3, f3, hc.1, hc131.1,
    closureCallOnce,
    core.hint.must_use, CoreOpsTry.branch,
    CoreOpsTry_traitFromResidualResult.from_residual,
    FromSame.from,
    Result.or_else]

/-- conditional: if `public_key` returns `Err e`, then `decrypt_message` returns the same error `e`
(the error value is passed through unchanged). In the Rust source the `?` returns at this point,
before `agree_key` is called. Hypothesis: the outcome of the call.
No shared assumption is needed. -/
theorem decrypt_message_err_public_key
    (self : ec_crypto.ECDHPrivateKey) (sender salt iv ct tag : Slice Std.U8)
    (e : anyhow.Error)
    (hpk : ec_crypto.ECDHPrivateKey.public_key self = ok (.Err e)) :
    ec_crypto.ECDHPrivateKey.decrypt_message self sender salt iv ct tag = ok (.Err e) := by
  unfold ec_crypto.ECDHPrivateKey.decrypt_message
  simp [hpk,
    core.hint.must_use, CoreOpsTry.branch,
    CoreOpsTry_traitFromResidualResult.from_residual,
    FromSame.from,
    Result.or_else]

/-- conditional: if `public_key` returns `Ok` and `agree_key` (version `Current`) returns `Err e`,
then `decrypt_message` returns an error with the same root cause as `e`. The statement assumes only
that `agree_key` returned `Err e`. In the Rust source `agree_key` returns an error when `sender`
does not decode, and the `?` of line 117 returns at this point, before `aes_gcm_decrypt` is called.
Hypotheses: the shared assumptions for `from_str_nonconst` and `format`, the
`context` assumption `AnyWalkedCtxSpec` at line 117, and the outcomes of the calls. -/
theorem decrypt_message_err_agree_key (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hc : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (self : ec_crypto.ECDHPrivateKey) (sender salt iv ct tag : Slice Std.U8)
    (rpk : alloc.vec.Vec Std.U8)
    (hpk : ec_crypto.ECDHPrivateKey.public_key self = ok (.Ok rpk))
    (e : anyhow.Error) (hwe : walks e)
    (ha : ec_crypto.ECDHPrivateKey.agree_key self salt sender sender
      (Vec.deref rpk) keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Err e)) :
    ∃ e', ec_crypto.ECDHPrivateKey.decrypt_message self sender salt iv ct tag = ok
    (.Err e') ∧ root e' = root e := by
  obtain ⟨a1, h1⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:117: agree_key failed")
  obtain ⟨s1, f1⟩ := hfmt a1
  obtain ⟨e', he, hr⟩ := hc.2 e s1 hwe
  refine ⟨e', ?_, hr⟩
  unfold ec_crypto.ECDHPrivateKey.decrypt_message
  simp [hpk, ha, h1, f1, he,
    core.hint.must_use, CoreOpsTry.branch,
    CoreOpsTry_traitFromResidualResult.from_residual,
    FromSame.from,
    Result.or_else]

/-- conditional: if the first `aes_gcm_decrypt` returns `Err e1`, and the legacy `agree_key` returns
`Err e`, then `decrypt_message` returns an error with the same root cause as `e`. The first error
`e1` does not matter. In the Rust source the `?` of line 129 returns at this point, before the
second `aes_gcm_decrypt` is called. Hypotheses: the shared assumptions for `from_str_nonconst` and
`format`, the `context` assumption `AnyWalkedCtxSpec` at lines 117 and 129, and the outcomes of
the calls. The statement covers an error of the legacy `agree_key` at a step that depends on the
version. Model limit: the two `agree_key` calls run the same `hkdf_extract` and point-conversion
steps before the version is used. A run in which one of these shared steps gives different outcomes
in the two calls is outside the model. -/
theorem decrypt_message_err_legacy_agree_key (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hc : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (self : ec_crypto.ECDHPrivateKey) (sender salt iv ct tag : Slice Std.U8)
    (rpk : alloc.vec.Vec Std.U8)
    (key : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8)
    (e1 : keystore2_crypto.error.Error)
    (hpk : ec_crypto.ECDHPrivateKey.public_key self = ok (.Ok rpk))
    (ha : ec_crypto.ECDHPrivateKey.agree_key self salt sender sender
      (Vec.deref rpk) keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key))
    (hd : zvecDeref key = ok ks)
    (hdec1 : keystore2_crypto.aes_gcm_decrypt ct iv tag ks = ok (.Err e1))
    (e : anyhow.Error) (hwe : walks e)
    (ha2 : ec_crypto.ECDHPrivateKey.agree_key self salt sender sender
      (Vec.deref rpk) keystore2_crypto.EcdhComputeKeyVersion.LegacyTruncated = ok
      (.Err e)) :
    ∃ e', ec_crypto.ECDHPrivateKey.decrypt_message self sender salt iv ct tag = ok
    (.Err e') ∧ root e' = root e := by
  obtain ⟨a1, h1⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:117: agree_key failed")
  obtain ⟨s1, f1⟩ := hfmt a1
  obtain ⟨a2, h2⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:129: agree_key failed")
  obtain ⟨s2, f2⟩ := hfmt a2
  obtain ⟨e', he, hr⟩ := hc.2 e s2 hwe
  refine ⟨e', ?_, hr⟩
  unfold ec_crypto.ECDHPrivateKey.decrypt_message
  simp [hpk, ha, hd, hdec1, ha2, h1, f1, h2, f2, he, hc.1,
    closureCallOnce,
    core.hint.must_use, CoreOpsTry.branch,
    CoreOpsTry_traitFromResidualResult.from_residual,
    FromSame.from,
    Result.or_else]

/-- conditional: if the first `aes_gcm_decrypt` returns `Err e1` and the second one, with the legacy
key, returns `Err e`, then `decrypt_message` returns an error whose root cause is the crypto error
`e` of the second call. The first error `e1` is dropped, whatever it is. Hypotheses: the shared
assumptions for `from_str_nonconst` and `format`, the `context` assumptions `AnyWalkedCtxSpec` at
lines 117 and 129 and `CryptoCtxSpec` at line 131, and the outcomes of the calls. Model limit: the
two `agree_key` calls run the same `hkdf_extract` and point-conversion steps before the version is
used. A run in which one of these shared steps gives different outcomes in the two calls is outside
the model. -/
theorem decrypt_message_err_legacy_decrypt (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hc : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (hc131 : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (self : ec_crypto.ECDHPrivateKey) (sender salt iv ct tag : Slice Std.U8)
    (rpk : alloc.vec.Vec Std.U8)
    (key : keystore2_crypto.zvec.ZVec)
    (ks : Slice Std.U8)
    (e1 : keystore2_crypto.error.Error)
    (key2 : keystore2_crypto.zvec.ZVec)
    (ks2 : Slice Std.U8)
    (hpk : ec_crypto.ECDHPrivateKey.public_key self = ok (.Ok rpk))
    (ha : ec_crypto.ECDHPrivateKey.agree_key self salt sender sender
      (Vec.deref rpk) keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key))
    (hd : zvecDeref key = ok ks)
    (hdec1 : keystore2_crypto.aes_gcm_decrypt ct iv tag ks = ok (.Err e1))
    (ha2 : ec_crypto.ECDHPrivateKey.agree_key self salt sender sender
      (Vec.deref rpk) keystore2_crypto.EcdhComputeKeyVersion.LegacyTruncated = ok
      (.Ok key2))
    (hd2 : zvecDeref key2 = ok ks2)
    (e : keystore2_crypto.error.Error)
    (hdec2 : keystore2_crypto.aes_gcm_decrypt ct iv tag ks2 = ok (.Err e)) :
    ∃ e', ec_crypto.ECDHPrivateKey.decrypt_message self sender salt iv ct tag = ok
    (.Err e') ∧ root e' = ErrRoot.crypto e := by
  obtain ⟨a1, h1⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:117: agree_key failed")
  obtain ⟨s1, f1⟩ := hfmt a1
  obtain ⟨a2, h2⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:129: agree_key failed")
  obtain ⟨s2, f2⟩ := hfmt a2
  obtain ⟨a3, h3⟩ := hargs (toStr "keystore2/src/ec_crypto.rs:131: aes_gcm_decrypt failed")
  obtain ⟨s3, f3⟩ := hfmt a3
  obtain ⟨e', he, hr⟩ := hc131.2 e s3
  refine ⟨e', ?_, hr⟩
  unfold ec_crypto.ECDHPrivateKey.decrypt_message
  simp [hpk, ha, hd, hdec1, ha2, hd2, hdec2, h1, f1, h2, f2, h3, f3, he, hc.1,
    closureCallOnce,
    core.hint.must_use, CoreOpsTry.branch,
    CoreOpsTry_traitFromResidualResult.from_residual,
    FromSame.from,
    Result.or_else]

/-- conditional: if `public_key` fails, then `decrypt_message` returns the same `fail x`.
Hypothesis: the outcome of the call. No shared assumption is needed. -/
theorem decrypt_message_fail_public_key (self : ec_crypto.ECDHPrivateKey)
    (sender salt iv ct tag : Slice Std.U8)
    (x : Error) (hpk : ec_crypto.ECDHPrivateKey.public_key self = fail x) :
    ec_crypto.ECDHPrivateKey.decrypt_message self sender salt iv ct tag = fail x := by
  unfold ec_crypto.ECDHPrivateKey.decrypt_message
  simp [hpk,
    core.hint.must_use, CoreOpsTry.branch,
    CoreOpsTry_traitFromResidualResult.from_residual,
    FromSame.from,
    Result.or_else]

/-- exact: the fallback closure of `decrypt_message` does not look at the error of the first
decryption. Its result is the same for every error value. -/
theorem decrypt_message_closure_ignores_error
    (c : closure)
    (e1 e2 : keystore2_crypto.error.Error) :
    closureCallOnce c e1 = closureCallOnce c e2 := by
  rfl

end Keystore2Verify.EcCrypto

namespace keystore2.ec_crypto.ECDHPrivateKey
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.EcCrypto Keystore2Verify.SpecStyle
open Keystore2Verify.StepAdapters

private theorem dec_from_residual_err (e : anyhow.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      keystore2_crypto.zvec.ZVec (core.convert.FromSame anyhow.Error) (.Err e) =
      ok (.Err e) := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

/-- **Spec theorem for `keystore2::ec_crypto::ECDHPrivateKey::decrypt_message`**

Decrypts `(ciphertext, iv, tag)` from `sender_public_key` using `self` under reachability-guarded
call hypotheses: tries `agree_key` (`Current`) and `aes_gcm_decrypt`, falling back on decryption
failure to `agree_key` (`LegacyTruncated`) and a second `aes_gcm_decrypt`. On `Ok p`, pins `p` to
the succeeding `Current` or fallback `LegacyTruncated` decryption output and guarantees
`p.length = ciphertext.length` under `AesGcmDecryptSpec`. On `Err e'`, traces `e'` to the first
failing step in execution order.
Intent: ec_crypto.rs:100-133. -/
@[step]
theorem decrypt_message_spec (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (h_fmt : AllocFmtFormatSpec)
    (h_c : ExternalsMore.AnyWalkedCtxSpec walks root keystore2_crypto.zvec.ZVec)
    (h_c131 : CryptoCtxSpec root keystore2_crypto.zvec.ZVec)
    (h_len : AesGcmDecryptSpec)
    (self : ec_crypto.ECDHPrivateKey)
    (sender_public_key salt iv ciphertext tag : Slice Std.U8)
    (h_pk : ∃ r, public_key self = ok r)
    (h_agree_cur : ∀ rpk, public_key self = ok (.Ok rpk) →
      ∃ r, agree_key self salt sender_public_key sender_public_key (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok r ∧
        ∀ e, r = .Err e → walks e)
    (h_dec_cur : ∀ rpk key, public_key self = ok (.Ok rpk) →
      agree_key self salt sender_public_key sender_public_key (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) →
      ∃ ks r, zvecDeref key = ok ks ∧
        keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = ok r)
    (h_agree_leg : ∀ rpk key ks e1, public_key self = ok (.Ok rpk) →
      agree_key self salt sender_public_key sender_public_key (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) →
      zvecDeref key = ok ks →
      keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = ok (.Err e1) →
      ∃ r, agree_key self salt sender_public_key sender_public_key (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.LegacyTruncated = ok r ∧
        ∀ e, r = .Err e → walks e)
    (h_dec_leg : ∀ rpk key ks e1 key2, public_key self = ok (.Ok rpk) →
      agree_key self salt sender_public_key sender_public_key (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) →
      zvecDeref key = ok ks →
      keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = ok (.Err e1) →
      agree_key self salt sender_public_key sender_public_key (alloc.vec.Vec.deref rpk)
        keystore2_crypto.EcdhComputeKeyVersion.LegacyTruncated = ok (.Ok key2) →
      ∃ ks2 r, zvecDeref key2 = ok ks2 ∧
        keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks2 = ok r) :
    decrypt_message self sender_public_key salt iv ciphertext tag
      ⦃ (result : core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) =>
      match result with
      | .Ok p =>
        ((∃ rpk key ks,
            public_key self = ok (.Ok rpk) ∧
            agree_key self salt sender_public_key sender_public_key (alloc.vec.Vec.deref rpk)
              keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) ∧
            zvecDeref key = ok ks ∧
            keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = ok (.Ok p)) ∨
          (∃ rpk key ks e1 key2 ks2,
            public_key self = ok (.Ok rpk) ∧
            agree_key self salt sender_public_key sender_public_key (alloc.vec.Vec.deref rpk)
              keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) ∧
            zvecDeref key = ok ks ∧
            keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = ok (.Err e1) ∧
            agree_key self salt sender_public_key sender_public_key (alloc.vec.Vec.deref rpk)
              keystore2_crypto.EcdhComputeKeyVersion.LegacyTruncated = ok (.Ok key2) ∧
            zvecDeref key2 = ok ks2 ∧
            keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks2 = ok (.Ok p))) ∧
        ∃ s, zvecDeref p = ok s ∧ s.length = ciphertext.length
      | .Err e' =>
        public_key self = ok (.Err e') ∨
        (∃ rpk e, public_key self = ok (.Ok rpk) ∧
          agree_key self salt sender_public_key sender_public_key (alloc.vec.Vec.deref rpk)
            keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Err e) ∧
          root e' = root e) ∨
        (∃ rpk key ks e1 e, public_key self = ok (.Ok rpk) ∧
          agree_key self salt sender_public_key sender_public_key (alloc.vec.Vec.deref rpk)
            keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) ∧
          zvecDeref key = ok ks ∧
          keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = ok (.Err e1) ∧
          agree_key self salt sender_public_key sender_public_key (alloc.vec.Vec.deref rpk)
            keystore2_crypto.EcdhComputeKeyVersion.LegacyTruncated = ok (.Err e) ∧
          root e' = root e) ∨
        (∃ rpk key ks e1 key2 ks2 ce, public_key self = ok (.Ok rpk) ∧
          agree_key self salt sender_public_key sender_public_key (alloc.vec.Vec.deref rpk)
            keystore2_crypto.EcdhComputeKeyVersion.Current = ok (.Ok key) ∧
          zvecDeref key = ok ks ∧
          keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks = ok (.Err e1) ∧
          agree_key self salt sender_public_key sender_public_key (alloc.vec.Vec.deref rpk)
            keystore2_crypto.EcdhComputeKeyVersion.LegacyTruncated = ok (.Ok key2) ∧
          zvecDeref key2 = ok ks2 ∧
          keystore2_crypto.aes_gcm_decrypt ciphertext iv tag ks2 = ok (.Err ce) ∧
          root e' = ErrRoot.crypto ce) ⦄ := by
  unfold decrypt_message
  obtain ⟨r0, hr0⟩ := h_pk
  step with of_eq_ok hr0 as ⟨r, hr⟩
  subst hr
  cases r with
  | Err e =>
    have hbr : core.result.Result.Insts.CoreOpsTry.branch (.Err e :
        core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) = ok (.Break (.Err e)) := rfl
    step with of_eq_ok hbr as ⟨cf, hcf⟩
    subst hcf
    step with of_eq_ok (dec_from_residual_err e) as ⟨res, hres⟩
    subst hres
    exact Or.inl hr0
  | Ok rpk =>
    have hbr : core.result.Result.Insts.CoreOpsTry.branch (.Ok rpk :
        core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) = ok (.Continue rpk) := rfl
    step with of_eq_ok hbr as ⟨cf, hcf⟩
    subst hcf
    obtain ⟨r1, hr1, hw1⟩ := h_agree_cur rpk hr0
    step with of_eq_ok hr1 as ⟨r1', hr1'⟩
    subst hr1'
    step*
    cases r1' with
    | Err e =>
      obtain ⟨e', he', hroot⟩ := h_c.2 e s2 (hw1 e rfl)
      step with of_eq_ok he' as ⟨r2, hr2⟩
      subst hr2
      have hbr1 : core.result.Result.Insts.CoreOpsTry.branch (.Err e' :
          core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) =
          ok (.Break (.Err e')) := rfl
      step with of_eq_ok hbr1 as ⟨cf1, hcf1⟩
      subst hcf1
      step with of_eq_ok (dec_from_residual_err e') as ⟨res, hres⟩
      subst hres
      exact Or.inr (Or.inl ⟨rpk, e, hr0, hr1, hroot⟩)
    | Ok key =>
      step with of_eq_ok (h_c.1 (Or.inl rfl) key s2) as ⟨r2, hr2⟩
      subst hr2
      have hbr1 : core.result.Result.Insts.CoreOpsTry.branch (.Ok key :
          core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) = ok (.Continue key) := rfl
      step with of_eq_ok hbr1 as ⟨cf1, hcf1⟩
      subst hcf1
      obtain ⟨ks_0, r3_0, hks, hr3⟩ := h_dec_cur rpk key hr0 hr1
      step with of_eq_ok hks as ⟨ks, hs3⟩
      subst hs3
      step with of_eq_ok hr3 as ⟨r3, hr3'⟩
      subst hr3'
      cases r3 with
      | Ok p =>
        have hor : core.result.Result.or_else
            decrypt_message.closure.Insts.CoreOpsFunctionFnOnceTupleErrorResultZVecError
            (.Ok p) (self, salt, sender_public_key, rpk, ciphertext, iv, tag) = ok (.Ok p) := by
          simp only [core.result.Result.or_else, bind_ok]
          rfl
        step with of_eq_ok hor as ⟨res, hres⟩
        subst hres
        exact ⟨Or.inl ⟨rpk, key, ks, hr0, hr1, hks, hr3⟩,
          h_len ciphertext iv tag ks p hr3⟩
      | Err e1 =>
        have hor_spec : ∀ {P : core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error → Prop},
            decrypt_message.closure.Insts.CoreOpsFunctionFnOnceTupleErrorResultZVecError.call_once
              (self, salt, sender_public_key, rpk, ciphertext, iv, tag) e1 ⦃ P ⦄ →
            core.result.Result.or_else
              decrypt_message.closure.Insts.CoreOpsFunctionFnOnceTupleErrorResultZVecError
              (.Err e1) (self, salt, sender_public_key, rpk, ciphertext, iv, tag) ⦃ P ⦄ := by
          intro P hP
          obtain ⟨v, hv, hp⟩ := spec_iff_ok.mp hP
          apply spec_of_ok _ hp
          simp only [core.result.Result.or_else, hv, bind_ok]
          rfl
        apply hor_spec
        unfold
          decrypt_message.closure.Insts.CoreOpsFunctionFnOnceTupleErrorResultZVecError.call_once
        dsimp only
        obtain ⟨rl_0, hrl, hwl⟩ := h_agree_leg rpk key ks e1 hr0 hr1 hks hr3
        step with of_eq_ok hrl as ⟨rl, hrl'⟩
        subst hrl'
        step*
        cases rl with
        | Err e =>
          obtain ⟨e', he', hroot⟩ := h_c.2 e s7 (hwl e rfl)
          step with of_eq_ok he' as ⟨rl1, hrl1⟩
          subst hrl1
          have hbr2 : core.result.Result.Insts.CoreOpsTry.branch (.Err e' :
              core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) =
              ok (.Break (.Err e')) := rfl
          step with of_eq_ok hbr2 as ⟨cf2, hcf2⟩
          subst hcf2
          step with of_eq_ok (dec_from_residual_err e') as ⟨res, hres⟩
          subst hres
          exact Or.inr (Or.inr (Or.inl ⟨rpk, key, ks, e1, e, hr0, hr1, hks, hr3, hrl, hroot⟩))
        | Ok key2 =>
          step with of_eq_ok (h_c.1 (Or.inl rfl) key2 s7) as ⟨rl1, hrl1⟩
          subst hrl1
          have hbr2 : core.result.Result.Insts.CoreOpsTry.branch (.Ok key2 :
              core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) =
              ok (.Continue key2) := rfl
          step with of_eq_ok hbr2 as ⟨cf2, hcf2⟩
          subst hcf2
          obtain ⟨ks2_0, rd2_0, hks2, hrd2⟩ := h_dec_leg rpk key ks e1 key2 hr0 hr1 hks hr3 hrl
          step with of_eq_ok hks2 as ⟨ks2, hs8⟩
          subst hs8
          step with of_eq_ok hrd2 as ⟨rd2, hrd2'⟩
          subst hrd2'
          step*
          cases rd2 with
          | Ok p =>
            step with of_eq_ok (h_c131.1 p s10) as ⟨res, hres⟩
            subst hres
            exact ⟨Or.inr ⟨rpk, key, ks, e1, key2, ks2, hr0, hr1, hks, hr3, hrl, hks2, hrd2⟩,
              h_len ciphertext iv tag ks2 p hrd2⟩
          | Err ce =>
            obtain ⟨e', he', hroot⟩ := h_c131.2 ce s10
            step with of_eq_ok he' as ⟨res, hres⟩
            subst hres
            exact Or.inr (Or.inr (Or.inr
              ⟨rpk, key, ks, e1, key2, ks2, ce, hr0, hr1, hks, hr3, hrl, hks2, hrd2, hroot⟩))

end keystore2.ec_crypto.ECDHPrivateKey
