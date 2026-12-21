/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals

/-!
# Definitions for the statements about `entropy.rs`

The `context` call of `get_entropy` is the shared assumption `ResultContextAssumption` at one
instance. Nothing here is an axiom.
-/

namespace Keystore2Verify.Entropy
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open core.result.Result.Insts.AnyhowContext
open anyhow.context.ext.StdError
open keystore2_crypto.error.Error.Insts

/-- The `context` assumption at the call `result.context("..")` where `result` holds a crypto
error and a value of type `T`, and the message is a `&str` constant. The root cause of the new
error is that crypto error.
Record `ks2-ext-core-result-result-insts-anyhowcontext-context`.
Domain: every crypto error (none has a source) and every `&str` context, every `T`;
call sites: all translated uses (not restricted). -/
abbrev CryptoStrCtxAssumption (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ResultContextAssumption (fun x => ErrRoot.crypto x) root
    (context (T := T) (Blanket CoreErrorError)
      (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay))

/-- The shape of an assumption about an external function, over the generator `gen`: when the call
returns, an `Ok(v)` has exactly `size` bytes, and an error is `RandomNumberGenerationFailed`.
Nothing is said about the bytes: each call draws them from the random number generator. In the
model an external call is a function of its arguments, so two calls with the same size have the
same outcome; no statement relates two calls (idealisation I3). A size whose buffer cannot be
allocated aborts the process (idealisation I5).
Domain: the closed instance; call sites: entropy.rs:91 (through `GenerateRandomDataSpec`). -/
def GenerateRandomDataAssumption
    (gen : Std.Usize → Result (core.result.Result (alloc.vec.Vec Std.U8)
      keystore2_crypto.error.Error)) : Prop :=
  ∀ size r, gen size = ok r →
    (∀ v, r = .Ok v → v.val.length = size.val) ∧
    (∀ e, r = .Err e → e = keystore2_crypto.error.Error.RandomNumberGenerationFailed)

/-- Assumption about an external function: `keystore2_crypto::generate_random_data` (record
`ks2-ext-keystore2-crypto-generate-random-data`). It is `GenerateRandomDataAssumption` at the
extracted symbol. Source: keystore2/src/crypto/lib.rs:72-81 (a buffer `vec![0; size]` filled by
`randomBytes`, returned whole on success, `Error::RandomNumberGenerationFailed` otherwise).
Domain: every size; call sites: entropy.rs:91. -/
def GenerateRandomDataSpec : Prop :=
  GenerateRandomDataAssumption keystore2_crypto.generate_random_data

end Keystore2Verify.Entropy
