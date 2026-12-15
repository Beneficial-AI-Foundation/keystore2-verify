import Keystore2Verify.Specs.Defs.KeyParameter

/-!
# Spec theorem for `KeyParameterValue::get_tag`

`get_tag` returns the KeyMint tag of a `KeyParameterValue`: the number that the
`#[key_param(tag = ...)]` attribute of its variant gives, whatever the payload is.

Source: "keystore2/src/key_parameter.rs"
-/

namespace keystore2.key_parameter.KeyParameterValue
open Aeneas Aeneas.Std Result
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open Keystore2Verify.KeyParameter

/-- **Spec theorem for
`keystore2::key_parameter::{keystore2::key_parameter::KeyParameterValue}::get_tag`**

`get_tag` never fails and returns the number of the tag that the `tag = ...` attribute of the
variant gives (`tagNum`), whatever the payload is. For the `Algorithm` variant this is the tag
number `0x10000002` (`268435458`) and for the `EcCurve` variant `0x1000000a` (`268435466`).
Hypothesis: the assumption about the values of the 61 `Tag` constants that are not plain numbers
in the translation, taken only when the variant is neither `Algorithm` nor `EcCurve`, because only
those two variants return a plain number.
Intent: the `#[key_param(tag = ...)]` attributes of `KeyParameterValue` (key_parameter.rs:825
on) and the test `key_parameter_value_field_matches_tag_type`
(key_parameter/generated_key_parameter_tests.rs:86-89), which checks each tag against its
variant. -/
@[step]
theorem get_tag_spec (self : KeyParameterValue)
    (h : (∀ a, self ≠ .Algorithm a) → (∀ c, self ≠ .EcCurve c) → TagConstantsSpec) :
    get_tag self ⦃ (result : Tag.Tag) =>
      result = tagNum self ⦄ := by
  sorry

end keystore2.key_parameter.KeyParameterValue
