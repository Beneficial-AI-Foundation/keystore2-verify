import Keystore2Verify.Specs.Defs.Entropy

namespace Keystore2Verify.Entropy
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open keystore2_crypto.error.Error.Insts

/-- boundary(keystore2_crypto::generate_random_data): the statement pins the size and the outcome
of the call; the bytes come from the random number generator, whose state the model does not
represent (one call per statement, idealisation I3).
conditional: if `generate_random_data size` returns `Ok v`, `get_entropy size` returns `Ok v`,
and `v` has exactly `size` bytes. Hypotheses: the assumption about `generate_random_data`; the
outcome of the call; the assumption about `context` for a crypto error with a `&str` message
(`CryptoStrCtxAssumption`).
Intent: the test `test_entropy_size` (entropy.rs:100-105: `size` bytes for each size) and the
caller `register_feeder` (entropy.rs:64-80), which cuts the result into chunks of `ENTROPY_SIZE`
bytes, one for each device. -/
theorem get_entropy_ok (root : anyhow.Error → ErrRoot) (hgen : GenerateRandomDataSpec)
    (hctx : CryptoStrCtxAssumption root (alloc.vec.Vec Std.U8))
    (size : Std.Usize) (v : alloc.vec.Vec Std.U8)
    (h : keystore2_crypto.generate_random_data size = ok (.Ok v)) :
    entropy.get_entropy size = ok (.Ok v) ∧ v.val.length = size.val := by
  sorry

/-- boundary(keystore2_crypto::generate_random_data): the statement pins the size and the outcome
of the call.
conditional: if `generate_random_data size` returns an error `ce`, `get_entropy size` returns an
error whose root cause is `RandomNumberGenerationFailed`. Hypotheses: the assumption about
`generate_random_data`; the outcome of the call; `CryptoStrCtxAssumption`.
Intent: keystore2/src/crypto/lib.rs:72-81 (a failure of the generator is
`RandomNumberGenerationFailed`) and the caller `register_feeder` (entropy.rs:64-74), which logs the
error and feeds no device. -/
theorem get_entropy_err (root : anyhow.Error → ErrRoot) (hgen : GenerateRandomDataSpec)
    (hctx : CryptoStrCtxAssumption root (alloc.vec.Vec Std.U8))
    (size : Std.Usize) (ce : keystore2_crypto.error.Error)
    (h : keystore2_crypto.generate_random_data size = ok (.Err ce)) :
    ∃ e, entropy.get_entropy size = ok (.Err e) ∧
      root e = ErrRoot.crypto keystore2_crypto.error.Error.RandomNumberGenerationFailed := by
  sorry
