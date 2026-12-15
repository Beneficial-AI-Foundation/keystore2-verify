import Keystore2Verify.Specs.Defs.SharedSecretNegotiation
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorems for `SharedSecretParticipant`

The derived `Clone`, `PartialEq`, `PartialOrd` and `Ord` instances of `SharedSecretParticipant`, the
shared-secret negotiation peer, which is either an `Aidl` participant (named by a `String`) or a
`Hidl` participant (a flag and a `(major, minor)` pair of numbers). The statements say what `clone`,
`eq`, `cmp` and `partial_cmp` return: variants in declaration order, then fields in order. Each
assumption about a called function is taken only for the participants that reach the call.

Source: "keystore2/src/shared_secret_negotiation.rs"
-/

namespace keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter

/-- **Spec theorem for `keystore2::shared_secret_negotiation::{impl core::clone::Clone for keystore2::shared_secret_negotiation::SharedSecretParticipant}::clone`**

exact: `clone` of a `Hidl` participant returns an equal participant (the flag and the pair of
numbers are copied).
conditional: `clone self` returns a copy of `self`: the same variant with the same fields.
Hypothesis: the assumption about `String::clone` (`StringCloneSpec`), taken only when `self` is an
`Aidl` participant, because only that path clones the name.
Intent: the derived `Clone` of `SharedSecretParticipant` (shared_secret_negotiation.rs:57). -/
@[step]
theorem clone_spec (self : SharedSecretParticipant)
    (hs : ∀ s, self = .Aidl s → StringCloneSpec) :
    clone self ⦃ (result : SharedSecretParticipant) =>
      result = self ⦄ := by
  cases self with
  | Aidl a =>
    have h := hs a rfl a
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := .Aidl a) ?_ rfl
    unfold clone
    simp [h]
  | Hidl b p =>
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := .Hidl b p) ?_ rfl
    unfold clone
    simp [lift, BuiltinClone, core.clone.impls.CloneBool.clone]

end keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCloneClone

namespace keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCmpPartialEqSharedSecretParticipant
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter Keystore2Verify.SharedSecretNegotiation

/-- **Spec theorem for `keystore2::shared_secret_negotiation::{impl core::cmp::PartialEq<keystore2::shared_secret_negotiation::SharedSecretParticipant> for keystore2::shared_secret_negotiation::SharedSecretParticipant}::eq`**

exact: participants of different variants are not equal, and two `Hidl` participants whose flags
differ are not equal: `eq` returns `false`.
conditional: `eq self other` returns `true` exactly when `self` and `other` are the same variant
with equal fields. It never fails. Hypotheses: the assumption about `String::eq` (`StringEqSpec`),
taken only when both are `Aidl` participants, and the assumption about the equality of pairs of
`usize` (`PairEqSpec`), taken only when both are `Hidl` participants with the same flag, because
only those paths call them. -/
@[step]
theorem eq_spec (self other : SharedSecretParticipant)
    (hs : ∀ s t, self = .Aidl s → other = .Aidl t → StringEqSpec)
    (hp : ∀ b p q, self = .Hidl b p → other = .Hidl b q → PairEqSpec) :
    eq self other ⦃ (result : Bool) =>
      (result = true ↔ self = other) ⦄ := by
  unfold eq
  cases self with
  | Aidl a =>
    cases other with
    | Aidl c =>
      have h := hs a c rfl rfl a c
      simp [shared_secret_negotiation.SharedSecretParticipant.read_discriminant, h]
    | Hidl c q => simp [shared_secret_negotiation.SharedSecretParticipant.read_discriminant]
  | Hidl b p =>
    cases other with
    | Aidl c => simp [shared_secret_negotiation.SharedSecretParticipant.read_discriminant]
    | Hidl c q =>
      by_cases hbc : b = c
      · subst hbc
        have hpe := hp b p q rfl rfl p q
        simp [shared_secret_negotiation.SharedSecretParticipant.read_discriminant,
          core.cmp.impls.PartialEqBool.eq, hpe, core.cmp.PartialEqUsize, Prod.ext_iff]
        by_cases h1 : p.1 = q.1
        · simp only [h1, ↓reduceIte]
          exact Keystore2Verify.SpecStyle.spec_of_ok rfl (by simp)
        · simp only [h1, ↓reduceIte]
          exact Keystore2Verify.SpecStyle.spec_of_ok rfl (by simp)
      · simp [shared_secret_negotiation.SharedSecretParticipant.read_discriminant,
          core.cmp.impls.PartialEqBool.eq, hbc]

end keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCmpPartialEqSharedSecretParticipant

namespace keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter Keystore2Verify.SharedSecretNegotiation

/-- **Spec theorem for `keystore2::shared_secret_negotiation::{impl core::cmp::Ord for keystore2::shared_secret_negotiation::SharedSecretParticipant}::cmp`**

exact: an `Aidl` participant is less than a `Hidl` participant (the variants are ordered by
declaration), and the other way round is greater.
conditional: `cmp self other` is the lexicographic order: `Aidl` before `Hidl`, and then the fields
in order (`participantOrd`). For two `Hidl` participants whose flags differ it is the order of the
flags (`false` before `true`), whatever the pairs. It never fails. Hypotheses: the assumption about
`String::cmp` (`StringCmpSpec`), taken only when both are `Aidl` participants; the assumption about
`bool::cmp` (`BoolCmpSpec`), taken only when both are `Hidl` participants; and the assumption about
the order of pairs of `usize` (`PairCmpSpec`), taken only when both are `Hidl` participants with
the same flag, because only those paths call them.
Intent: the derived `Ord` of `SharedSecretParticipant` (shared_secret_negotiation.rs:57): the
fields are compared in order, the flag first. -/
@[step]
theorem cmp_spec (self other : SharedSecretParticipant)
    (hs : ∀ s t, self = .Aidl s → other = .Aidl t → StringCmpSpec)
    (hb : ∀ b p c q, self = .Hidl b p → other = .Hidl c q → BoolCmpSpec)
    (hp : ∀ b p q, self = .Hidl b p → other = .Hidl b q → PairCmpSpec) :
    cmp self other ⦃ (result : Ordering) =>
      result = participantOrd self other ⦄ := by
  unfold cmp
  have hlt : compare (0 : Int) 1 = Ordering.lt := by decide
  have hgt : compare (1 : Int) 0 = Ordering.gt := by decide
  cases self with
  | Aidl a =>
    cases other with
    | Aidl c =>
      have h := hs a c rfl rfl a c
      simp [shared_secret_negotiation.SharedSecretParticipant.read_discriminant, lift, h,
        participantOrd]
    | Hidl c q =>
      simp [shared_secret_negotiation.SharedSecretParticipant.read_discriminant, lift,
        participantOrd, hlt]
  | Hidl b p =>
    cases other with
    | Aidl c =>
      simp [shared_secret_negotiation.SharedSecretParticipant.read_discriminant, lift,
        participantOrd, hgt]
    | Hidl c q =>
      have hbc := hb b p c q rfl rfl b c
      simp [shared_secret_negotiation.SharedSecretParticipant.read_discriminant, lift,
        participantOrd, hbc]
      generalize hc : compare b c = o
      cases o with
      | lt => exact Keystore2Verify.SpecStyle.spec_of_ok rfl rfl
      | gt => exact Keystore2Verify.SpecStyle.spec_of_ok rfl rfl
      | eq =>
        have hbc' : b = c := compare_eq_iff_eq.1 hc
        subst hbc'
        exact Keystore2Verify.SpecStyle.spec_of_ok (hp b p q rfl rfl p q) rfl

end keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCmpOrd

namespace keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCmpPartialOrdSharedSecretParticipant
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::shared_secret_negotiation::{impl core::cmp::PartialOrd<keystore2::shared_secret_negotiation::SharedSecretParticipant> for keystore2::shared_secret_negotiation::SharedSecretParticipant}::partial_cmp`**

conditional: if `cmp self other` returns `o`, `partial_cmp self other` returns `Some o`. With the
spec of `cmp` (`CoreCmpOrd.cmp_spec`) this is `Some` of the lexicographic order
(`participantOrd`). Hypothesis: the call of `cmp` returns. If `cmp` fails, so does
`partial_cmp`. -/
@[step]
theorem partial_cmp_spec (self other : SharedSecretParticipant)
    (h : CoreCmpOrd.cmp self other ⦃ fun _ => True ⦄) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      ∃ o, CoreCmpOrd.cmp self other = ok o ∧ result = some o ⦄ := by
  obtain ⟨o, ho, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.1 h
  refine Keystore2Verify.SpecStyle.spec_of_ok (v := some o) ?_ ⟨o, ho, rfl⟩
  unfold partial_cmp
  simp [ho]

end keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCmpPartialOrdSharedSecretParticipant

namespace Keystore2Verify.SharedSecretNegotiation
open Aeneas Aeneas.Std Result keystore2
open shared_secret_negotiation
open SharedSecretParticipant.Insts

/-- exact: for two `Aidl` participants, `eq` returns what `String::eq` returns for the names. -/
theorem participant_eq_aidl (s t : String) :
    CoreCmpPartialEqSharedSecretParticipant.eq (.Aidl s) (.Aidl t) =
      alloc.string.String.Insts.CoreCmpPartialEqString.eq s t := by
  unfold CoreCmpPartialEqSharedSecretParticipant.eq
  simp [shared_secret_negotiation.SharedSecretParticipant.read_discriminant]

/-- exact: for two `Hidl` participants with the same flag, `eq` returns what the equality of the
pairs `(major, minor)` returns. -/
theorem participant_eq_hidl_pair (b : Bool) (p q : Std.Usize × Std.Usize) :
    CoreCmpPartialEqSharedSecretParticipant.eq (.Hidl b p) (.Hidl b q) =
      Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize core.cmp.PartialEqUsize p q := by
  unfold CoreCmpPartialEqSharedSecretParticipant.eq
  simp [shared_secret_negotiation.SharedSecretParticipant.read_discriminant, core.cmp.impls.PartialEqBool.eq]

/-- exact: for two `Aidl` participants, `cmp` returns what `String::cmp` returns for the names. -/
theorem participant_cmp_aidl (s t : String) :
    CoreCmpOrd.cmp (.Aidl s) (.Aidl t) = alloc.string.String.Insts.CoreCmpOrd.cmp s t := by
  unfold CoreCmpOrd.cmp
  simp [shared_secret_negotiation.SharedSecretParticipant.read_discriminant, lift]

/-- conditional: for two `Hidl` participants, if the flags compare equal, `cmp` returns what the
lexicographic comparison of the pairs `(major, minor)` returns. Hypothesis: the outcome of
`bool::cmp` on the flags. -/
theorem participant_cmp_hidl_pair (b c : Bool) (p q : Std.Usize × Std.Usize)
    (h : Bool.Insts.CoreCmpOrd.cmp b c = ok Ordering.eq) :
    CoreCmpOrd.cmp (.Hidl b p) (.Hidl c q) =
      Pair.Insts.CoreCmpOrd.cmp core.cmp.OrdUsize core.cmp.OrdUsize p q := by
  unfold CoreCmpOrd.cmp
  simp [shared_secret_negotiation.SharedSecretParticipant.read_discriminant, lift, h]

end Keystore2Verify.SharedSecretNegotiation
