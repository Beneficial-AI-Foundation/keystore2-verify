import Keystore2Verify.Specs.Defs.LegacyImporter

/-!
# Spec theorem for `augment_legacy_characteristics_file_with_key_characteristics`

The function appends to `from_km` those parameters of `legacy` whose value (the security level is
ignored) is not already in the result, in order. A parameter that repeats a value is skipped.

Source: "keystore2/src/legacy_importer.rs"
-/

namespace keystore2.legacy_importer
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter Keystore2Verify.RemoteProvisioning
open key_parameter.KeyParameterValue.Insts
  renaming CoreCmpPartialEqKeyParameterValue → valueEqInst
open augment_legacy_characteristics_file_with_key_characteristics.closure.Insts
  renaming CoreOpsFunctionFnMutTupleShared0KeyParameterBool → augClosure

/-- **Spec theorem for `keystore2::legacy_importer::augment_legacy_characteristics_file_with_key_characteristics`**

conditional: the result is `from_km` followed by those parameters of `legacy`, in order, whose
value is not equal (`eqv`) to the value of any element already in the vector, including a
parameter pushed earlier in the same call (`augmentList`). Only the value is compared, not the
security level. A parameter that repeats a value is skipped, and for an empty `legacy` the result
is `from_km`. `legacy` is a vector of key parameters, the one type that keystore2 passes (the
parameters of a characteristics file, legacy_importer.rs:488-489, 577-578), iterated by the
`IntoIterator` of `Vec`. Hypotheses: `eqv` is the result of the equality of two parameter values,
which never fails; the assumption about `Iter::any` (`CoreSliceIterAnySpec`) for the closure of
this function; and a byte bound for each push that must grow the buffer. At such a push the
capacity equals the current length. Doubling it or reserving the minimum for the first allocation
requires at most `max 4 (2 * (augmentList eqv from_km.val legacy.val).length)` elements of
`sz` bytes. A vector with spare capacity can retain a larger allocation. The bound excludes the
capacity-overflow panic above `isize::MAX` bytes (idealisation I5).
Intent: the doc comment legacy_importer.rs:890-895 ("augments the former with entries from the
latter only if no equivalent entry is present ignoring the security level of enforcement"). -/
@[step]
theorem augment_legacy_characteristics_file_with_key_characteristics_spec
    (eqv : key_parameter.KeyParameterValue → key_parameter.KeyParameterValue → Bool)
    (heq : ∀ a b, valueEqInst.eq a b = ok (eqv a b))
    (hany : CoreSliceIterAnySpec
      (augClosure (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter)))
    (from_km legacy : alloc.vec.Vec key_parameter.KeyParameter)
    (sz : Std.Usize) (hsz : core.mem.size_of key_parameter.KeyParameter = ok sz)
    (hpos : 0 < sz.val)
    (hcap : max 4 (2 * (augmentList eqv from_km.val legacy.val).length) * sz.val ≤
      Std.Isize.max) :
    augment_legacy_characteristics_file_with_key_characteristics
        (core.iter.traits.collect.IntoIteratorVec key_parameter.KeyParameter) from_km legacy
      ⦃ (result : alloc.vec.Vec key_parameter.KeyParameter) =>
      result.val = augmentList eqv from_km.val legacy.val ⦄ := by
  sorry

end keystore2.legacy_importer
