/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Entropy
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `keystore2::entropy::get_entropy`

`get_entropy size` returns `size` random bytes from `generate_random_data`, and turns a failure of
the generator into an error whose root cause is `RandomNumberGenerationFailed`.

Source: "keystore2/src/entropy.rs"
-/

namespace keystore2.entropy
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Entropy

/-- **Spec theorem for `keystore2::entropy::get_entropy`**

boundary(keystore2_crypto::generate_random_data): the statement pins the size and relates the
result to the outcome of the call; the bytes come from the random number generator, whose state
the model does not represent (one call per statement, idealisation I3).
conditional: if `generate_random_data size` returns `Ok v`, `get_entropy size` returns `Ok v`, and
`v` has exactly `size` bytes. If it returns an error, that error is `RandomNumberGenerationFailed`
and `get_entropy size` returns an error whose root cause is `RandomNumberGenerationFailed`.
Hypotheses: the assumption about `generate_random_data`; the call of `generate_random_data`
returns; the assumption about `context` for a crypto error with a `&str` message
(`CryptoStrCtxAssumption`).
Intent: the test `test_entropy_size` (entropy.rs:100-105: `size` bytes for each size),
keystore2/src/crypto/lib.rs:72-81 (a failure of the generator is `RandomNumberGenerationFailed`)
and the caller `register_feeder` (entropy.rs:64-80), which cuts the result into chunks of
`ENTROPY_SIZE` bytes, one for each device, and on an error logs it and feeds no device. -/
@[step]
theorem get_entropy_spec (root : anyhow.Error → ErrRoot) (hgen : GenerateRandomDataSpec)
    (hctx : CryptoStrCtxAssumption root (alloc.vec.Vec Std.U8))
    (size : Std.Usize)
    (h : keystore2_crypto.generate_random_data size ⦃ fun _ => True ⦄) :
    get_entropy size ⦃ (result : core.result.Result (alloc.vec.Vec U8) anyhow.Error) =>
      match result with
      | .Ok v =>
          keystore2_crypto.generate_random_data size = ok (.Ok v) ∧ v.val.length = size.val
      | .Err e =>
          keystore2_crypto.generate_random_data size =
            ok (.Err keystore2_crypto.error.Error.RandomNumberGenerationFailed) ∧
          root e = .crypto keystore2_crypto.error.Error.RandomNumberGenerationFailed ⦄ := by
  obtain ⟨r, hr, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp h
  have hgen' := hgen size r hr
  unfold get_entropy
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hr as ⟨r', hr'⟩
  subst hr'
  cases r' with
  | Ok v =>
    have hc := hctx.1 v (toStr "Retrieving entropy for KeyMint device")
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hc as ⟨y, hy⟩
    subst hy
    exact ⟨hr, hgen'.1 v rfl⟩
  | Err x =>
    obtain ⟨e, he, hroot⟩ := hctx.2 x (toStr "Retrieving entropy for KeyMint device")
    have hx := hgen'.2 x rfl
    subst hx
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr he as ⟨y, hy⟩
    subst hy
    exact ⟨hr, hroot⟩

end keystore2.entropy
