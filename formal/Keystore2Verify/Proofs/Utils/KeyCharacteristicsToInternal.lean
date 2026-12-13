import Keystore2Verify.Specs.Defs.Utils
import Keystore2Verify.Specs.Defs.KeyParameter

/-!
# Spec theorems for `keystore2::utils::key_characteristics_to_internal`

`key_characteristics_to_internal` converts the key characteristics that KeyMint returns into the
internal representation: the parameters of all the entries, each tagged with the security level
of its entry. The statements give the flattened result, and the outer closure of its `flat_map`.

Source: "keystore2/src/utils.rs"
-/

namespace keystore2.utils
open Aeneas Aeneas.Std Result
open Keystore2Verify.Utils
open utils.key_characteristics_to_internal
open core.iter.adapters
open alloc.vec
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open closure.closure.Insts renaming CoreOpsFunctionFnMutTupleKeyParameterKeyParameter → innerFnMut

/-- **Spec theorem for `keystore2::utils::key_characteristics_to_internal`**

conditional: `key_characteristics_to_internal` returns the parameters of all the entries of
`key_characteristics`, entry by entry in order and, within an entry, in the order of its
`authorizations`. The parameter made from an authorization `kp` of an entry `kc` has the security
level of `kc` and the value that `kp` decodes to (`DecodesTo`): the variant whose tag and union
arm `kp` carries, or `Invalid` when no variant of keystore2 fits `kp`. An empty input gives an
empty result.
Hypotheses: the assumptions about external functions `MapDefaultSpec`, `MapNextSpec` (inner
`map`, with the observations `srcI` and `fnI`), `FlatMapDefaultSpec` and `FlatMapNextSpec`
(`flat_map`, with the observations `src`, `fn` and `front`, and the predicate `valid` of
forward-iteration states); the contract for the conversion `From<KeyParameter>` for
`KeyParameterValue`, which the extraction leaves opaque; and that, with `sz` the size of a
`KeyParameter` (`size_of`, not zero:
the type is not zero-sized), room for `max 4 (2 * n)` parameters fits in `isize::MAX` bytes, for
the number `n` of authorizations of all the entries (`hbound`): `collect` starts with room for at
least 4 parameters and grows to at least double its capacity, so it never asks for more, and above
`isize::MAX` bytes Rust panics with a capacity overflow, which the model does not represent
(idealisation I5). The assumptions about `flat_map` and its `next` are those of this call, with its
outer closure and its inner iterator.
Intent: the doc comment of `key_characteristics_to_internal` (utils.rs:243-244: it converts the key
characteristics returned by KeyMint into the internal representation), with every parameter
tagged by the security level of its entry (security_level.rs:174); the conversion of each
authorization with the tag mapping and the `Invalid` fallback of key_parameter.rs:545-555. -/
@[step]
theorem key_characteristics_to_internal_spec
    (key_characteristics : Vec KeyCharacteristics.KeyCharacteristics)
    (srcI : map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure →
      into_iter.IntoIter KeyParameter.KeyParameter)
    (fnI : map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure →
      closure.closure)
    (src : flatten.FlatMap (into_iter.IntoIter KeyCharacteristics.KeyCharacteristics)
      (map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure) closure
      key_parameter.KeyParameter
      (map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure) →
      into_iter.IntoIter KeyCharacteristics.KeyCharacteristics)
    (fn : flatten.FlatMap (into_iter.IntoIter KeyCharacteristics.KeyCharacteristics)
      (map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure) closure
      key_parameter.KeyParameter
      (map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure) → closure)
    (front : flatten.FlatMap (into_iter.IntoIter KeyCharacteristics.KeyCharacteristics)
      (map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure) closure
      key_parameter.KeyParameter
      (map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure) →
      Option (map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure))
    (valid : flatten.FlatMap (into_iter.IntoIter KeyCharacteristics.KeyCharacteristics)
      (map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure) closure
      key_parameter.KeyParameter
      (map.Map (into_iter.IntoIter KeyParameter.KeyParameter) closure.closure) → Prop)
    (hmapDef : MapDefaultSpec innerFnMut srcI fnI) (hmapNext : MapNextSpec innerFnMut srcI fnI)
    (hflatDef : FlatMapDefaultSpec src fn front valid)
    (hflatNext : FlatMapNextSpec src fn front valid)
    (hconv : Keystore2Verify.KeyParameter.ValueFromKmParamContract)
    (sz : Std.Usize) (hsz : core.mem.size_of key_parameter.KeyParameter = ok sz) (hpos : 0 < sz.val)
    (hbound :
      max 4 (2 * (key_characteristics.val.flatMap (fun kc => kc.authorizations.val)).length) *
        sz.val ≤ Std.Isize.max) :
    key_characteristics_to_internal key_characteristics
      ⦃ (result : Vec key_parameter.KeyParameter) =>
      List.Forall₂ (fun (ckp : KeyCharacteristics.KeyCharacteristics × KeyParameter.KeyParameter)
          (r : key_parameter.KeyParameter) =>
        Keystore2Verify.KeyParameter.DecodesTo ckp.2 r.value ∧
          r.security_level = ckp.1.securityLevel)
        (key_characteristics.val.flatMap
          (fun kc => (kc.authorizations).val.map (fun kp => (kc, kp)))) result.val ⦄ := by
  sorry

end keystore2.utils

namespace keystore2.utils.key_characteristics_to_internal.closure.Insts.CoreOpsFunctionFnMutTupleKeyCharacteristicsMapIntoIterKeyParameterGlobalclosure
open Aeneas Aeneas.Std Result
open Keystore2Verify.Utils
open core.iter.adapters
open alloc.vec
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open utils.key_characteristics_to_internal.closure.closure.Insts renaming
  CoreOpsFunctionFnMutTupleKeyParameterKeyParameter → innerFnMut

/-- **Spec theorem for `keystore2::utils::key_characteristics_to_internal::{impl core::ops::function::FnMut<(android_hardware_security_keymint::aidl::android::hardware::security::keymint::KeyCharacteristics::KeyCharacteristics,), core::iter::adapters::map::Map<alloc::vec::into_iter::IntoIter<android_hardware_security_keymint::aidl::android::hardware::security::keymint::KeyParameter::KeyParameter, alloc::alloc::Global>, keystore2::utils::key_characteristics_to_internal::{closure}::{closure}>> for keystore2::utils::key_characteristics_to_internal::{closure}}::call_mut`**

conditional: the outer closure of `key_characteristics_to_internal` (utils.rs:250-256), called
on an entry `kc`, returns the `map` adapter over the iterator of the authorizations of `kc` whose
closure holds the security level of `kc`, and keeps its own state `()` (it captures nothing). The
iterator of a vector is the vector itself in the model. Hypothesis: the assumption about
`Iterator::map` (`MapDefaultSpec`, with the observations `srcI` and `fnI`).
Intent: the code utils.rs:251-255 (`sec_level` is the security level of the entry, and each
authorization of the entry is mapped by the inner closure, which captures `sec_level`) and the doc
comment utils.rs:243-244 (the key characteristics returned by KeyMint in the internal
representation). -/
@[step]
theorem call_mut_spec (kc : KeyCharacteristics.KeyCharacteristics)
    (srcI : map.Map (into_iter.IntoIter KeyParameter.KeyParameter)
        utils.key_characteristics_to_internal.closure.closure →
      into_iter.IntoIter KeyParameter.KeyParameter)
    (fnI : map.Map (into_iter.IntoIter KeyParameter.KeyParameter)
        utils.key_characteristics_to_internal.closure.closure →
      utils.key_characteristics_to_internal.closure.closure)
    (hmapDef : MapDefaultSpec innerFnMut srcI fnI) :
    call_mut () kc
      ⦃ (result : map.Map (into_iter.IntoIter KeyParameter.KeyParameter)
          utils.key_characteristics_to_internal.closure.closure ×
          utils.key_characteristics_to_internal.closure) =>
      ∃ m, result = (m, ()) ∧ srcI m = kc.authorizations ∧ fnI m = kc.securityLevel ⦄ := by
  sorry

end keystore2.utils.key_characteristics_to_internal.closure.Insts.CoreOpsFunctionFnMutTupleKeyCharacteristicsMapIntoIterKeyParameterGlobalclosure
