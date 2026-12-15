import Keystore2Verify.Specs.Defs.KeyParameter
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorem for `KeyParameterValue::clone`

The derived `Clone` of `KeyParameterValue` returns a value of the same variant with a clone of
the payload, which is an equal value. Each assumption about the clone of an AIDL enum is taken
only when the value holds that enum, because only that path clones it.

Source: "keystore2/src/key_parameter.rs"
-/

namespace keystore2.key_parameter.KeyParameterValue.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open Keystore2Verify Keystore2Verify.KeyParameter

private lemma cloneByteVec (v : alloc.vec.Vec Std.U8) :
    alloc.vec.CloneVec.clone core.clone.CloneU8 v = ok v := by
  have hs := Slice.clone_spec
    (s := v.slice) (clone := core.clone.CloneU8.clone) (by intros; rfl)
  obtain ⟨s, hs, he⟩ := SpecStyle.spec_iff_ok.mp hs
  subst s
  cases v
  rw [alloc.vec.CloneVec.clone, hs]
  rw [bind_tc_ok]

/-- **Spec theorem for
`keystore2::key_parameter::{impl core::clone::Clone for keystore2::key_parameter::KeyParameterValue}::clone`**

`clone` never fails and returns the same value. This covers the variants without payload, the
variants with an `i32` or an `i64` payload (`IsI32Ctor`, `IsI64Ctor`), the variants with a
`Vec<u8>` payload (`IsVecCtor`), whose clone has the same bytes, and the variants that hold an
AIDL enum. Hypotheses: the assumption about the traits of each AIDL enum (`KeyPurpose`,
`Algorithm`, `BlockMode`, `Digest` for the `Digest` and `RsaOaepMgfDigest` variants,
`PaddingMode`, `EcCurve`, `MlDsaVariant`, `HardwareAuthenticatorType`, `KeyOrigin`), each taken
only when the value is of the variant that holds it.
Intent: the derived `Clone` of `KeyParameterValue` (key_parameter.rs:825) and of the AIDL enum
(fvs-harness/binder/src/lib.rs:471): a clone is an equal value. -/
@[step]
theorem clone_spec (self : KeyParameterValue)
    (hKeyPurpose : ∀ a, self = .KeyPurpose a → KeyPurposeTraitsSpec)
    (hAlgorithm : ∀ a, self = .Algorithm a → AlgorithmTraitsSpec)
    (hBlockMode : ∀ a, self = .BlockMode a → BlockModeTraitsSpec)
    (hDigest : ∀ a, self = .Digest a → DigestTraitsSpec)
    (hRsaOaepMgfDigest : ∀ a, self = .RsaOaepMgfDigest a → DigestTraitsSpec)
    (hPaddingMode : ∀ a, self = .PaddingMode a → PaddingModeTraitsSpec)
    (hEcCurve : ∀ a, self = .EcCurve a → EcCurveTraitsSpec)
    (hMlDsaVariant : ∀ a, self = .MlDsaVariant a → MlDsaVariantTraitsSpec)
    (hHardwareAuthenticatorType : ∀ a, self = .HardwareAuthenticatorType a →
      ExternalsMore.HardwareAuthenticatorTypeTraitsSpec)
    (hKeyOrigin : ∀ a, self = .KeyOrigin a → KeyOriginTraitsSpec) :
    clone self ⦃ (result : KeyParameterValue) =>
      result = self ⦄ := by
  apply SpecStyle.spec_eq_iff_ok.mpr
  cases self <;> simp only [clone]
  all_goals first
    | rw [cloneByteVec, bind_ok]
    | rename_i a
      change Std.bind (ok a) _ = _
      rw [bind_ok]
    | rename_i a
      first
        | rw [(hKeyPurpose a rfl).2.1 a, bind_ok]
        | rw [(hAlgorithm a rfl).2.1 a, bind_ok]
        | rw [(hBlockMode a rfl).2.1 a, bind_ok]
        | rw [(hDigest a rfl).2.1 a, bind_ok]
        | rw [(hRsaOaepMgfDigest a rfl).2.1 a, bind_ok]
        | rw [(hPaddingMode a rfl).2.1 a, bind_ok]
        | rw [(hEcCurve a rfl).2.1 a, bind_ok]
        | rw [(hMlDsaVariant a rfl).2.1 a, bind_ok]
        | rw [(hHardwareAuthenticatorType a rfl).1 a, bind_ok]
        | rw [(hKeyOrigin a rfl).2.1 a, bind_ok]

end keystore2.key_parameter.KeyParameterValue.Insts.CoreCloneClone
