import Keystore2Verify.Specs.Defs.KeyParameter
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.KeyParameter.GetTag

/-!
# Spec theorems for the methods of `KeyParameter`

`KeyParameter::new`, `key_parameter_value`, `security_level`, `into_key_parameter` and
`into_authorization` read or convert the two fields of a `KeyParameter`, a value and a security
level. `get_tag` is the tag of the value.

Source: "keystore2/src/key_parameter.rs"
-/

namespace keystore2.key_parameter.KeyParameter
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open keystore2.android_system_keystore2.aidl.android.system.keystore2
open Keystore2Verify.KeyParameter

/-- **Spec theorem for
`keystore2::key_parameter::{keystore2::key_parameter::KeyParameter}::new`**

`KeyParameter::new` returns the parameter with the given value and security level.
Intent: the doc comment key_parameter.rs:1068 (an instance of `KeyParameter` from the value and
the security level) and the body key_parameter.rs:1070. -/
@[step]
theorem new_spec (value : key_parameter.KeyParameterValue)
    (security_level : SecurityLevel.SecurityLevel) :
    new value security_level ⦃ (result : key_parameter.KeyParameter) =>
      result = { value := value, security_level := security_level } ⦄ := by
  exact Keystore2Verify.SpecStyle.spec_of_ok rfl rfl

/-- **Spec theorem for
`keystore2::key_parameter::{keystore2::key_parameter::KeyParameter}::key_parameter_value`**

`key_parameter_value` returns the value of the parameter.
Intent: the doc comment key_parameter.rs:1095 (returns the key parameter value) and the body
key_parameter.rs:1097. -/
@[step]
theorem key_parameter_value_spec (self : key_parameter.KeyParameter) :
    key_parameter_value self ⦃ (result : key_parameter.KeyParameterValue) =>
      result = self.value ⦄ := by
  exact Keystore2Verify.SpecStyle.spec_of_ok rfl rfl

/-- **Spec theorem for
`keystore2::key_parameter::{keystore2::key_parameter::KeyParameter}::into_key_parameter`**

`into_key_parameter` converts the value of the parameter and drops the security level: the result
is the KeyMint parameter with the tag of the value (`tagNum`) and its union arm (`kmArm`).
Because the macro-generated `From<KeyParameterValue> for KmKeyParameter` conversion is left opaque
by extraction, the converted `tag`/`value` result comes directly from its contract
(`KmParamFromValueContract`); the extracted `into_key_parameter` only forwards `self.value` to that
conversion and drops `self.security_level`.
Hypothesis: the contract `KmParamFromValueContract` for opaque
`From<KeyParameterValue> for KmKeyParameter`.
Intent: the doc comment key_parameter.rs:1105 (the KeyMint wire type of the parameter) and the
expansion of the conversion documented at key_parameter.rs:557-570; the tests
`test_convert_to_wire_*` (key_parameter/wire_tests.rs:26-78). -/
@[step]
theorem into_key_parameter_spec (self : key_parameter.KeyParameter)
    (h : KmParamFromValueContract) :
    into_key_parameter self ⦃ (result : KeyParameter.KeyParameter) =>
      result = { tag := tagNum self.value, value := kmArm self.value } ⦄ := by
  apply Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr
  exact h self.value

/-- **Spec theorem for
`keystore2::key_parameter::{keystore2::key_parameter::KeyParameter}::into_authorization`**

`into_authorization` returns the authorization with the security level of the parameter and the
converted value: the KeyMint parameter with the tag of the value (`tagNum`) and its union arm
(`kmArm`). Because `From<KeyParameterValue> for KmKeyParameter` is left opaque by extraction, the
converted `keyParameter` field comes directly from its contract (`KmParamFromValueContract`), while
the extracted `into_authorization` proves the pairing with `self.security_level`.
Hypothesis: `KmParamFromValueContract`, the contract for opaque
`From<KeyParameterValue> for KmKeyParameter`.
Intent: the doc comment key_parameter.rs:1110-1112 (an internal parameter becomes the
`Authorization` wire type with its security level) and key_parameter.rs:557-570. -/
@[step]
theorem into_authorization_spec (self : key_parameter.KeyParameter)
    (h : KmParamFromValueContract) :
    into_authorization self ⦃ (result : Authorization.Authorization) =>
      result = { securityLevel := self.security_level,
                 keyParameter := { tag := tagNum self.value, value := kmArm self.value } } ⦄ := by
  apply Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr
  unfold into_authorization
  change Std.bind
    (KeyParameter.KeyParameter.Insts.CoreConvertFromKeyParameterValue.from self.value)
    (fun kp => ok ({ securityLevel := self.security_level, keyParameter := kp } :
      Authorization.Authorization)) = _
  rw [h self.value, bind_ok]

/-- **Spec theorem for
`keystore2::key_parameter::{keystore2::key_parameter::KeyParameter}::get_tag`**

`get_tag` returns the KeyMint tag number of the parameter's value (`tagNum self.value`),
delegating directly to `KeyParameterValue::get_tag` and ignoring `self.security_level`.
Hypothesis: `TagConstantsSpec` for the 61 opaque AIDL `Tag` constants, taken only when
`self.value` is neither `Algorithm` nor `EcCurve` (whose tag numbers are plain constants).
Intent: key_parameter.rs:1090-1093 (returns the KeyMint `Tag` of this key parameter). -/
@[step]
theorem get_tag_spec (self : key_parameter.KeyParameter)
    (h : (∀ a, self.value ≠ .Algorithm a) → (∀ c, self.value ≠ .EcCurve c) → TagConstantsSpec) :
    get_tag self ⦃ (result : Tag.Tag) =>
      result = tagNum self.value ⦄ := by
  unfold get_tag
  step with KeyParameterValue.get_tag_spec self.value h
  exact result_post

end keystore2.key_parameter.KeyParameter

namespace keystore2.key_parameter.KeyParameter.impl
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for
`keystore2::key_parameter::{keystore2::key_parameter::KeyParameter}::security_level`**

`security_level` returns the security level of the parameter.
Intent: the doc comment key_parameter.rs:1100 (returns the security level of this key parameter)
and the body key_parameter.rs:1102. -/
@[step]
theorem security_level_spec (self : key_parameter.KeyParameter) :
    security_level self ⦃ (result : SecurityLevel.SecurityLevel) =>
      result = self.security_level ⦄ := by
  exact Keystore2Verify.SpecStyle.spec_of_ok rfl rfl

end keystore2.key_parameter.KeyParameter.impl

namespace Keystore2Verify.KeyParameter
open Aeneas Aeneas.Std Result keystore2
open key_parameter.KeyParameterValue renaming get_tag → valueGetTag
open key_parameter.KeyParameter renaming get_tag → paramGetTag

/-- exact: the tag of a parameter is the tag of its value. -/
theorem key_parameter_get_tag (p : key_parameter.KeyParameter) :
    paramGetTag p = valueGetTag p.value := by
  rfl

end Keystore2Verify.KeyParameter
