/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Entropy.FeederInfo
import Keystore2Verify.Proofs.Entropy.GetEntropy

/-!
# Exported statements for `Entropy`

The statements of `Proofs/Entropy/`, restated with `recall`.
-/

namespace keystore2.entropy.FeederInfo.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

recall default_spec
    (ents : std.collections.hash.map.HashMap SecurityLevel.SecurityLevel std.time.Instant
      std.hash.random.RandomState alloc.alloc.Global →
      List (SecurityLevel.SecurityLevel × std.time.Instant))
    (hdef : Globals.HashMapDefaultEmptySpec SecurityLevel.SecurityLevel std.time.Instant ents)
    (hseed : ExternalsMore.HasherSeeded) :
    default ⦃ (result : FeederInfo) =>
      ∃ hm, result = { last_feed := hm } ∧ ents hm = [] ⦄

/-- info: 'keystore2.entropy.FeederInfo.Insts.CoreDefaultDefault.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.time.Instant,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.hash.random.RandomState.Insts.CoreDefaultDefault.default,
 std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] -/
#guard_msgs (whitespace := lax) in
#print axioms default_spec

end keystore2.entropy.FeederInfo.Insts.CoreDefaultDefault

namespace keystore2.entropy
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.Entropy

recall get_entropy_spec (root : anyhow.Error → ErrRoot) (hgen : GenerateRandomDataSpec)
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
          root e = .crypto keystore2_crypto.error.Error.RandomNumberGenerationFailed ⦄

/-- info: 'keystore2.entropy.get_entropy_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_crypto.generate_random_data,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms get_entropy_spec

end keystore2.entropy
