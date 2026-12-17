import Keystore2Verify.Specs.Defs.KeyParameter
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.KeyParameter.ValueClone
import Keystore2Verify.Proofs.KeyParameter.ValueCmp
import Keystore2Verify.Proofs.KeyParameter.ValueEq

/-!
# Spec theorems for the derived traits of `KeyParameter`

The derived `PartialEq`, `Clone`, `Ord` and `PartialOrd` of `KeyParameter` compare and copy the
value first and then the security level. Each statement is about the outcome of the call on the
values, and the assumption about the traits of `SecurityLevel` is taken only on the paths that
reach a call on the security levels.

Source: "keystore2/src/key_parameter.rs"
-/

namespace keystore2.key_parameter.KeyParameter.Insts.CoreCmpPartialEqKeyParameter
open Aeneas Aeneas.Std Result
open keystore2.key_parameter.KeyParameterValue.Insts.CoreCmpPartialEqKeyParameterValue
  renaming eq → valueEq
open Keystore2Verify.KeyParameter

/-- **Spec theorem for
`keystore2::key_parameter::{impl core::cmp::PartialEq<keystore2::key_parameter::KeyParameter> for keystore2::key_parameter::KeyParameter}::eq`**

`eq` returns `true` exactly when the values of the two parameters are equal and their security
levels are equal. If the values are not equal, the result is `false` and, in the Rust source, the
security levels are not compared. When the two values are equal, two key parameters are equal
exactly when their security levels are equal. Hypotheses: the equality of the values returns; the
assumption about the traits of `SecurityLevel`, taken only when the values are equal, because only
that path compares the security levels.
Intent: the derived traits of `KeyParameter` (key_parameter.rs:1059), field by field in order. -/
@[step]
theorem eq_spec (self other : key_parameter.KeyParameter)
    (hValue : valueEq self.value other.value ⦃ fun _ => True ⦄)
    (hLevel : valueEq self.value other.value = ok true → SecurityLevelTraitsSpec) :
    eq self other ⦃ (result : Bool) =>
      ∃ b, valueEq self.value other.value = ok b ∧
        (result = true ↔ b = true ∧ self.security_level = other.security_level) ⦄ := by
  obtain ⟨b, hb, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hValue
  cases b with
  | false =>
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := false) ?_ ⟨false, hb, by simp⟩
    unfold eq
    simp only [hb, bind_ok, Bool.false_eq_true, ite_false]
  | true =>
    obtain ⟨r, hr, hEq⟩ := (hLevel hb).1 self.security_level other.security_level
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := r) ?_ ⟨true, hb, by simpa using hEq⟩
    unfold eq
    simpa only [hb, bind_ok, ite_true] using hr

end keystore2.key_parameter.KeyParameter.Insts.CoreCmpPartialEqKeyParameter

namespace keystore2.key_parameter.KeyParameter.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open keystore2.key_parameter.KeyParameterValue.Insts.CoreCloneClone renaming clone → valueClone
open Keystore2Verify.KeyParameter

/-- **Spec theorem for
`keystore2::key_parameter::{impl core::clone::Clone for keystore2::key_parameter::KeyParameter}::clone`**

If the clone of the value returns `v`, the clone of the key parameter is the parameter with the
value `v` and the same security level. Hypotheses: the clone of the value returns; the assumption
about the traits of `SecurityLevel`.
Intent: the derived traits of `KeyParameter` (key_parameter.rs:1059), field by field in order. -/
@[step]
theorem clone_spec (self : key_parameter.KeyParameter)
    (hValue : valueClone self.value ⦃ fun _ => True ⦄)
    (hLevel : SecurityLevelTraitsSpec) :
    clone self ⦃ (result : key_parameter.KeyParameter) =>
      ∃ v, valueClone self.value = ok v ∧
        result = { value := v, security_level := self.security_level } ⦄ := by
  obtain ⟨v, hv, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hValue
  refine Keystore2Verify.SpecStyle.spec_of_ok
    (v := { value := v, security_level := self.security_level }) ?_ ⟨v, hv, rfl⟩
  unfold clone
  rw [hv, bind_ok, hLevel.2.1 self.security_level, bind_ok]

end keystore2.key_parameter.KeyParameter.Insts.CoreCloneClone

namespace keystore2.key_parameter.KeyParameter.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open keystore2.key_parameter.KeyParameterValue.Insts.CoreCmpOrd renaming cmp → valueCmp
open Keystore2Verify.KeyParameter

/-- **Spec theorem for
`keystore2::key_parameter::{impl core::cmp::Ord for keystore2::key_parameter::KeyParameter}::cmp`**

`cmp` returns the lexicographic order of the values and the signed order of the security levels.
If the values of two parameters are ordered `lt` or `gt`, so are the parameters and, in the Rust
source, the security levels are not compared. When the two values compare equal, two key
parameters are ordered by the signed order of their security levels. Hypotheses: the comparison
of the values returns; the assumption about the traits of `SecurityLevel`, taken only when the
values compare equal, because only that path compares the security levels.
Intent: the derived traits of `KeyParameter` (key_parameter.rs:1059), field by field in order. -/
@[step]
theorem cmp_spec (self other : key_parameter.KeyParameter)
    (hValue : valueCmp self.value other.value ⦃ fun _ => True ⦄)
    (hLevel : valueCmp self.value other.value = ok Ordering.eq → SecurityLevelTraitsSpec) :
    cmp self other ⦃ (result : Ordering) =>
      ∃ o, valueCmp self.value other.value = ok o ∧
        result = o.then (compare (self.security_level : Std.I32).val
          (other.security_level : Std.I32).val) ⦄ := by
  obtain ⟨o, ho, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hValue
  refine Keystore2Verify.SpecStyle.spec_of_ok
    (v := o.then (compare (self.security_level : Std.I32).val
      (other.security_level : Std.I32).val)) ?_ ⟨o, ho, rfl⟩
  unfold cmp
  rw [ho, bind_ok]
  cases o with
  | lt => rfl
  | eq => exact (hLevel ho).2.2 self.security_level other.security_level
  | gt => rfl

end keystore2.key_parameter.KeyParameter.Insts.CoreCmpOrd

namespace keystore2.key_parameter.KeyParameter.Insts.CoreCmpPartialOrdKeyParameter
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::key_parameter::{impl core::cmp::PartialOrd<keystore2::key_parameter::KeyParameter> for keystore2::key_parameter::KeyParameter}::partial_cmp`**

`partial_cmp` of two parameters is always `Some`, and it holds the result of `cmp`. Hypothesis:
the call of `cmp` returns. If `cmp` fails, so does `partial_cmp`.
Intent: the derived `PartialOrd` of `KeyParameter` (key_parameter.rs:1059), which agrees with the
derived `Ord`. -/
@[step]
theorem partial_cmp_spec (self other : key_parameter.KeyParameter)
    (h : CoreCmpOrd.cmp self other ⦃ fun _ => True ⦄) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      ∃ o, CoreCmpOrd.cmp self other = ok o ∧ result = some o ⦄ := by
  obtain ⟨o, ho, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp h
  refine Keystore2Verify.SpecStyle.spec_of_ok (v := some o) ?_ ⟨o, ho, rfl⟩
  unfold partial_cmp
  rw [ho, bind_ok]

end keystore2.key_parameter.KeyParameter.Insts.CoreCmpPartialOrdKeyParameter
