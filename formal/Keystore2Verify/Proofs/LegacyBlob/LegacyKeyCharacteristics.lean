import Keystore2Verify.Specs.Defs.LegacyBlob

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyKeyCharacteristics`

The derived `Clone`, `PartialEq`, `Ord` and `PartialOrd` implementations of
`LegacyKeyCharacteristics`, an enum with the variants `Cache` and `File`, each holding a vector of
key parameters. The variants are ordered `Cache` before `File`; values of one variant compare as
their vectors.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCloneClone.clone → kpClone

/-- **Spec theorem for `keystore2::legacy_blob::{impl core::clone::Clone for keystore2::legacy_blob::LegacyKeyCharacteristics}::clone`**

conditional: if cloning a `KeyParameter` always returns an equal value, the clone of a
`LegacyKeyCharacteristics` returns an equal value. Hypothesis: the clone of `KeyParameter`
(keystore2's own translated function) returns its argument for every `KeyParameter`, taken only
when the vector is not empty, because the clone of an empty vector clones no element. -/
@[step]
theorem clone_spec (self : legacy_blob.LegacyKeyCharacteristics)
    (hkp : lkcList self ≠ [] → ∀ x, kpClone x = ok x) :
    clone self ⦃ (result : legacy_blob.LegacyKeyCharacteristics) =>
      result = self ⦄ := by
  sorry

end keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCloneClone

namespace keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpPartialEqLegacyKeyCharacteristics
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCmpPartialEqKeyParameter → kpEqInst

/-- **Spec theorem for `keystore2::legacy_blob::{impl core::cmp::PartialEq<keystore2::legacy_blob::LegacyKeyCharacteristics> for keystore2::legacy_blob::LegacyKeyCharacteristics}::eq`**

exact: a `Cache` and a `File` are never equal: the comparison returns `false` and looks at no
element.
conditional: two values of the same variant are equal exactly when their vectors are equal.
Hypothesis: comparing two key parameters returns `true` exactly when they are equal (a statement
about the translated comparison of `KeyParameter`, which rests on external comparisons of
the AIDL enums), taken only when the two values are of the same variant and their vectors have
the same length and are not empty, because only that path compares elements: the comparison of
vectors of different lengths returns `false`, and that of two empty vectors `true`, without
comparing an element. -/
@[step]
theorem eq_spec (self other : legacy_blob.LegacyKeyCharacteristics)
    (hkp : characteristicsIndex self = characteristicsIndex other →
      (lkcList self).length = (lkcList other).length → lkcList self ≠ [] →
      ∀ x y, ∃ r, kpEqInst.eq x y = ok r ∧ (r = true ↔ x = y)) :
    eq self other ⦃ (result : Bool) =>
      (characteristicsIndex self ≠ characteristicsIndex other → result = false) ∧
      (characteristicsIndex self = characteristicsIndex other →
        (result = true ↔ lkcList self = lkcList other)) ⦄ := by
  sorry

end keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpPartialEqLegacyKeyCharacteristics

namespace keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCmpOrd → kpOrdInst

/-- **Spec theorem for `keystore2::legacy_blob::{impl core::cmp::Ord for keystore2::legacy_blob::LegacyKeyCharacteristics}::cmp`**

exact: a `Cache` is smaller than a `File`, and a `File` is greater than a `Cache`. The
comparison looks at no element.
conditional: the comparison of two values is `lkcOrder c`: `Cache` before `File`, and two
values of one variant ordered as their vectors, element by element, a proper prefix being
smaller (so two empty vectors are equal). The comparison of the vectors is reached only when the
two values are of the same variant. Hypotheses: when both vectors are not empty, comparing two key
parameters returns `c x y`, and the assumption about the comparison of vectors, an external
function (`VecCmpSpec`); when one of the vectors is empty, the comparison of the vectors compares
no element, and the hypothesis `hnil` is the observed outcome of that call, the lexicographic order
`lexOrd c` of the two lists (`VecCmpSpec` states that outcome only for an order `c` of every
pair of key parameters). -/
@[step]
theorem cmp_spec (self other : legacy_blob.LegacyKeyCharacteristics)
    (c : key_parameter.KeyParameter → key_parameter.KeyParameter → Ordering)
    (hc : characteristicsIndex self = characteristicsIndex other → lkcList self ≠ [] →
      lkcList other ≠ [] → ∀ x y, kpOrdInst.cmp x y = ok (c x y))
    (hv : characteristicsIndex self = characteristicsIndex other → lkcList self ≠ [] →
      lkcList other ≠ [] → VecCmpSpec c)
    (hnil : ∀ a b, (self = .Cache a ∧ other = .Cache b ∨ self = .File a ∧ other = .File b) →
      a.val = [] ∨ b.val = [] →
      alloc.vec.Vec.Insts.CoreCmpOrd.cmp alloc.alloc.Global kpOrdInst a b =
        ok (lexOrd c a.val b.val)) :
    cmp self other ⦃ (result : Ordering) =>
      result = lkcOrder c self other ⦄ := by
  sorry

end keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpOrd

namespace keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpPartialOrdLegacyKeyCharacteristics
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCmpOrd → kpOrdInst

/-- **Spec theorem for `keystore2::legacy_blob::{impl core::cmp::PartialOrd<keystore2::legacy_blob::LegacyKeyCharacteristics> for keystore2::legacy_blob::LegacyKeyCharacteristics}::partial_cmp`**

conditional: `partial_cmp` returns `Some` of `lkcOrder c`. Hypotheses: those of
`CoreCmpOrd.cmp_spec`, guarded in the same way. -/
@[step]
theorem partial_cmp_spec (self other : legacy_blob.LegacyKeyCharacteristics)
    (c : key_parameter.KeyParameter → key_parameter.KeyParameter → Ordering)
    (hc : characteristicsIndex self = characteristicsIndex other → lkcList self ≠ [] →
      lkcList other ≠ [] → ∀ x y, kpOrdInst.cmp x y = ok (c x y))
    (hv : characteristicsIndex self = characteristicsIndex other → lkcList self ≠ [] →
      lkcList other ≠ [] → VecCmpSpec c)
    (hnil : ∀ a b, (self = .Cache a ∧ other = .Cache b ∨ self = .File a ∧ other = .File b) →
      a.val = [] ∨ b.val = [] →
      alloc.vec.Vec.Insts.CoreCmpOrd.cmp alloc.alloc.Global kpOrdInst a b =
        ok (lexOrd c a.val b.val)) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (lkcOrder c self other) ⦄ := by
  sorry

end keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpPartialOrdLegacyKeyCharacteristics

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open legacy_blob.LegacyKeyCharacteristics.Insts
open alloc.vec.CloneVec renaming clone → vecClone
open alloc.vec.partial_eq.PartialEqVec renaming eq → vecEq
open alloc.vec.Vec.Insts.CoreCmpOrd renaming cmp → vecCmp
open CoreCloneClone renaming clone → lkcClone
open CoreCmpPartialEqLegacyKeyCharacteristics renaming eq → lkcEq
open CoreCmpOrd renaming cmp → lkcCmp
open CoreCmpPartialOrdLegacyKeyCharacteristics renaming partial_cmp → lkcPartialCmp
open key_parameter.KeyParameter.Insts renaming CoreCloneClone → kpCloneInst
open key_parameter.KeyParameter.Insts renaming CoreCmpOrd → kpOrdInst
open key_parameter.KeyParameter.Insts renaming CoreCmpPartialEqKeyParameter → kpEqInst

/-- exact: the clone of `Cache v` is a `Cache` of the element-wise clone of `v`, and it returns
exactly when that clone does. -/
theorem lkc_clone_cache (v : alloc.vec.Vec key_parameter.KeyParameter)
    (r : legacy_blob.LegacyKeyCharacteristics) :
    lkcClone (.Cache v) = ok r ↔ ∃ v', vecClone kpCloneInst v = ok v' ∧
      r = .Cache v' := by
  sorry

/-- exact: the clone of `File v` is a `File` of the element-wise clone of `v`, and it returns
exactly when that clone does. -/
theorem lkc_clone_file (v : alloc.vec.Vec key_parameter.KeyParameter)
    (r : legacy_blob.LegacyKeyCharacteristics) :
    lkcClone (.File v) = ok r ↔ ∃ v', vecClone kpCloneInst v = ok v' ∧
      r = .File v' := by
  sorry

/-- exact: two `Cache` values are equal when the two vectors are: the vectors have the same
length and the elements are equal pairwise, as the generated comparison of `KeyParameter` says. -/
theorem lkc_eq_cache (a b : alloc.vec.Vec key_parameter.KeyParameter) :
    lkcEq (.Cache a) (.Cache b) =
      vecEq kpEqInst a b := by
  sorry

/-- exact: two `File` values are equal when the two vectors are, as for `Cache`. -/
theorem lkc_eq_file (a b : alloc.vec.Vec key_parameter.KeyParameter) :
    lkcEq (.File a) (.File b) =
      vecEq kpEqInst a b := by
  sorry

/-- exact: two `Cache` values are compared as their vectors: element by element, a shorter
prefix being smaller. The comparison of vectors is an external function, so this statement says
nothing about its result. -/
theorem lkc_cmp_cache (a b : alloc.vec.Vec key_parameter.KeyParameter) :
    lkcCmp (.Cache a) (.Cache b) =
      vecCmp alloc.alloc.Global kpOrdInst a b := by
  sorry

/-- exact: two `File` values are compared as their vectors, as for `Cache`. -/
theorem lkc_cmp_file (a b : alloc.vec.Vec key_parameter.KeyParameter) :
    lkcCmp (.File a) (.File b) =
      vecCmp alloc.alloc.Global kpOrdInst a b := by
  sorry

/-- exact: `partial_cmp` never returns `None`. It returns `Some o` exactly when `cmp` returns
`o`, and it fails exactly when `cmp` fails. -/
theorem lkc_partial_cmp (a b : legacy_blob.LegacyKeyCharacteristics)
    (r : Option Ordering) :
    lkcPartialCmp a b = ok r ↔ ∃ o, lkcCmp a b = ok o ∧ r = some o := by
  sorry

end Keystore2Verify.LegacyBlob
