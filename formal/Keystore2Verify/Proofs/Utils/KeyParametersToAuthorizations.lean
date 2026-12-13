import Keystore2Verify.Specs.Defs.Utils
import Keystore2Verify.Specs.Defs.KeyParameter

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open utils.key_parameters_to_authorizations
open closure.Insts renaming CoreOpsFunctionFnMutTupleKeyParameterAuthorization → authFnMut
open core.convert renaming IntoFrom.into → intoFrom
open core.iter.adapters
open alloc.vec
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open KeyParameter.KeyParameter.Insts renaming CoreConvertFromKeyParameterValue → kpFromValue

/-- conditional: `key_parameters_to_authorizations` returns one authorization for each parameter,
in the order of the parameters. The authorization of a parameter `p` has the security level of `p`
and the KeyMint key parameter with the tag of the value of `p` (`tagNum`) and its union arm
(`kmArm`). The result has as many elements as the input vector, so it needs no bound of its own.
Hypotheses: the assumptions about external functions `MapDefaultSpec` and `MapNextSpec` for the
closure, with the observations `src` and `fn` of the adapter `Map`; the contract for the conversion
`From<KeyParameterValue>` for the KeyMint `KeyParameter`, which the extraction leaves opaque.
Intent: the doc comment of `into_authorization` (key_parameter.rs:1110-1112: an internal parameter
becomes the `Authorization` wire type with its security level) and the expansion of the conversion
documented at key_parameter.rs:557-570. -/
theorem key_parameters_to_authorizations_map
    (src : map.Map (into_iter.IntoIter key_parameter.KeyParameter) closure →
      into_iter.IntoIter key_parameter.KeyParameter)
    (fn : map.Map (into_iter.IntoIter key_parameter.KeyParameter) closure → closure)
    (hdef : MapDefaultSpec authFnMut src fn) (hnext : MapNextSpec authFnMut src fn)
    (parameters : Vec key_parameter.KeyParameter)
    (hconv : Keystore2Verify.KeyParameter.KmParamFromValueContract) :
    ∃ out, utils.key_parameters_to_authorizations parameters = ok out ∧
      List.Forall₂ (fun p a =>
        a.keyParameter =
            { tag := Keystore2Verify.KeyParameter.tagNum p.value,
              value := Keystore2Verify.KeyParameter.kmArm p.value } ∧
          a.securityLevel = p.security_level) parameters.val out.val := by
  sorry

end Keystore2Verify.Utils
