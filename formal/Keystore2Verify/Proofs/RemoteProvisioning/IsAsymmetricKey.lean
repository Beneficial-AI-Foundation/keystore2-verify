import Keystore2Verify.Specs.Defs.RemoteProvisioning

/-!
# Spec theorem for `keystore2::remote_provisioning::RemProvState::is_asymmetric_key`

`is_asymmetric_key` says whether a list of key parameters asks for an asymmetric key: it returns
`true` exactly when some parameter is `Tag::ALGORITHM` with the algorithm RSA, EC or ML_DSA.

Source: "keystore2/src/remote_provisioning.rs"
-/

namespace keystore2.remote_provisioning.RemProvState
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open Keystore2Verify.RemoteProvisioning (CoreSliceIterAnySpec IsAsymParam)
open keystore2.remote_provisioning.RemProvState.is_asymmetric_key.closure.Insts
  renaming CoreOpsFunctionFnMutTupleShared0KeyParameterBool → asymClosure

/-- **Spec theorem for `keystore2::remote_provisioning::{keystore2::remote_provisioning::RemProvState}::is_asymmetric_key`**

conditional: `is_asymmetric_key` returns `true` exactly when some parameter is
`Tag::ALGORITHM` with an algorithm value of RSA, EC or ML_DSA (`IsAsymParam`). For the empty
slice, an `ALGORITHM` tag with another value type, another algorithm (such as AES), or such a
value under another tag, it returns `false`. Hypothesis: the assumption about `Iter::any`
(`CoreSliceIterAnySpec`) for the closure of this function.
Intent: the body remote_provisioning.rs:75-91 (`params.iter().any(..)` with a `matches!` on
`Tag::ALGORITHM` and the algorithms RSA, EC and ML_DSA). -/
@[step]
theorem is_asymmetric_key_spec (self : RemProvState) (params : Slice KeyParameter.KeyParameter)
    (hany : CoreSliceIterAnySpec asymClosure) :
    is_asymmetric_key self params ⦃ (result : Bool) =>
      (result = true ↔ ∃ p ∈ params.val, IsAsymParam p) ⦄ := by
  sorry

end keystore2.remote_provisioning.RemProvState
