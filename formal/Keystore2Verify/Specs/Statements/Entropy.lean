import Keystore2Verify.Proofs.Entropy.FeederInfo
import Keystore2Verify.Proofs.Entropy.GetEntropy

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

end keystore2.entropy
