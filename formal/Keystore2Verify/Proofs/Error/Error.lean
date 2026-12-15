import Keystore2Verify.Specs.Defs.Error

/-!
# Spec theorems for `keystore2::error::Error` (`eq` and `BinderTransaction`)

`Error::eq` is the derived equality of the keystore2 `Error` enum: two errors of different variants
are unequal, and two errors of the same variant are equal when the wrapped values are. The
constructor function `Error::BinderTransaction` wraps a Binder status code.

Source: "keystore2/src/error.rs"
-/

namespace keystore2.error.Error.Insts.CoreCmpPartialEqError
open Aeneas Aeneas.Std Result
open Keystore2Verify.Error

/-- **Spec theorem for `keystore2::error::{impl core::cmp::PartialEq<keystore2::error::Error> for keystore2::error::Error}::eq`**

conditional: `Error::eq` returns `true` exactly when the two errors are equal: the same variant
with equal wrapped values. Two values of different variants are unequal; in the Rust source neither
wrapped field is compared on this path. Two `Rc` values are compared with `ResponseCode::eq`, two
`Km` values with `ErrorCode::eq`, and two `BinderTransaction` values with `StatusCode::eq`. Two
`Binder` values are compared on their numbers first: different numbers give `false` before the
exception codes are compared, and equal numbers give the result of `ExceptionCode::eq`.
Hypotheses: only when both values are `Rc`: the assumption about `ResponseCode::eq`; only when both
are `Km`: the assumption about `ErrorCode::eq`; only when both are `Binder` with the same number:
the assumption about `ExceptionCode::eq`; only when both are `BinderTransaction`: the assumption
about `StatusCode::eq`. -/
@[step]
theorem eq_spec (self other : error.Error)
    (hrc : ∀ a b, self = .Rc a → other = .Rc b → ResponseCodeEqSpec)
    (hec : ∀ a b, self = .Km a → other = .Km b → ErrorCodeEqSpec)
    (hex : ∀ c c' n, self = .Binder c n → other = .Binder c' n → ExceptionCodeEqSpec)
    (hsc : ∀ s s', self = .BinderTransaction s → other = .BinderTransaction s' →
      StatusCodeEqSpec) :
    eq self other ⦃ (result : Bool) =>
      (result = true ↔ self = other) ⦄ := by
  unfold eq
  cases self <;> cases other <;> try (simp [read_discriminant]; done)
  · rename_i a b
    obtain ⟨r, hr, hiff⟩ := hrc a b rfl rfl a b
    simp [read_discriminant, hr, hiff]
  · rename_i a b
    obtain ⟨r, hr, hiff⟩ := hec a b rfl rfl a b
    simp [read_discriminant, hr, hiff]
  · rename_i c n c' n'
    by_cases hn : n = n'
    · subst hn
      obtain ⟨r, hr, hiff⟩ := hex c c' n rfl rfl c c'
      simp [read_discriminant, core.cmp.impls.PartialEqI32.eq, lift, hr, hiff]
    · simp [read_discriminant, core.cmp.impls.PartialEqI32.eq, lift, hn]
  · rename_i s s'
    obtain ⟨r, hr, hiff⟩ := hsc s s' rfl rfl s s'
    simp [read_discriminant, hr, hiff]

end keystore2.error.Error.Insts.CoreCmpPartialEqError

namespace keystore2.error.Error.BinderTransaction
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::error::Error::BinderTransaction`**

exact: the constructor function `Error::BinderTransaction` returns the variant that wraps
its argument. -/
@[step]
theorem constructor_spec (sc : binder.StatusCode) :
    error.Error.BinderTransaction.constructor sc ⦃ (result : error.Error) =>
      result = error.Error.BinderTransaction sc ⦄ := by
  unfold error.Error.BinderTransaction.constructor
  simp

end keystore2.error.Error.BinderTransaction
