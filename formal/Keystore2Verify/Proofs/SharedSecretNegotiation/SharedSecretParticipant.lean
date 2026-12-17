/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.SharedSecretNegotiation
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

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

/-- **Spec theorem for `keystore2::shared_secret_negotiation::{impl core::clone::Clone for
keystore2::shared_secret_negotiation::SharedSecretParticipant}::clone`**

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
    unfold clone
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h as ⟨x, hx⟩
    subst hx
    rfl
  | Hidl b p =>
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := .Hidl b p) ?_ rfl
    unfold clone
    simp [lift, BuiltinClone, core.clone.impls.CloneBool.clone]

end keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCloneClone

namespace keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts
namespace CoreCmpPartialEqSharedSecretParticipant
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter Keystore2Verify.SharedSecretNegotiation

/-- **Spec theorem for `keystore2::shared_secret_negotiation::{impl
core::cmp::PartialEq<keystore2::shared_secret_negotiation::SharedSecretParticipant> for
keystore2::shared_secret_negotiation::SharedSecretParticipant}::eq`**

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
      simp only [shared_secret_negotiation.SharedSecretParticipant.read_discriminant, ↓reduceIte]
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h as ⟨x, hx⟩
      subst hx
      simp
    | Hidl c q => simp [shared_secret_negotiation.SharedSecretParticipant.read_discriminant]
  | Hidl b p =>
    cases other with
    | Aidl c => simp [shared_secret_negotiation.SharedSecretParticipant.read_discriminant]
    | Hidl c q =>
      by_cases hbc : b = c
      · subst hbc
        have hpe := hp b p q rfl rfl p q
        by_cases h1 : p.1 = q.1
        · simp [shared_secret_negotiation.SharedSecretParticipant.read_discriminant,
            core.cmp.impls.PartialEqBool.eq, hpe, core.cmp.PartialEqUsize, Prod.ext_iff, h1]
        · simp [shared_secret_negotiation.SharedSecretParticipant.read_discriminant,
            core.cmp.impls.PartialEqBool.eq, hpe, core.cmp.PartialEqUsize, Prod.ext_iff, h1]
      · simp [shared_secret_negotiation.SharedSecretParticipant.read_discriminant,
          core.cmp.impls.PartialEqBool.eq, hbc]

end CoreCmpPartialEqSharedSecretParticipant
end keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts

namespace keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyImporter Keystore2Verify.SharedSecretNegotiation

/-- **Spec theorem for `keystore2::shared_secret_negotiation::{impl core::cmp::Ord for
keystore2::shared_secret_negotiation::SharedSecretParticipant}::cmp`**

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
  have heq0 : compare (0#isize : Std.Isize).val (0#isize : Std.Isize).val = Ordering.eq :=
    Int.compare_eq_eq.mpr rfl
  have heq1 : compare (1#isize : Std.Isize).val (1#isize : Std.Isize).val = Ordering.eq :=
    Int.compare_eq_eq.mpr rfl
  cases self with
  | Aidl a =>
    cases other with
    | Aidl c =>
      have h := hs a c rfl rfl a c
      simp only [shared_secret_negotiation.SharedSecretParticipant.read_discriminant, lift,
        core.cmp.impls.OrdIsize.cmp, heq0, bind_ok]
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h as ⟨x, hx⟩
      subst hx
      simp [participantOrd]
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
      simp only [shared_secret_negotiation.SharedSecretParticipant.read_discriminant, lift,
        core.cmp.impls.OrdIsize.cmp, heq1, participantOrd, hbc, bind_ok]
      generalize hc : compare b c = o
      cases o with
      | lt => exact Keystore2Verify.SpecStyle.spec_of_ok rfl rfl
      | gt => exact Keystore2Verify.SpecStyle.spec_of_ok rfl rfl
      | eq =>
        have hbc' : b = c := compare_eq_iff_eq.1 hc
        subst hbc'
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hp b p q rfl rfl p q) as ⟨y, hy⟩
        subst hy
        rfl

end keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreCmpOrd

namespace keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts
namespace CoreCmpPartialOrdSharedSecretParticipant
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::shared_secret_negotiation::{impl
core::cmp::PartialOrd<keystore2::shared_secret_negotiation::SharedSecretParticipant> for
keystore2::shared_secret_negotiation::SharedSecretParticipant}::partial_cmp`**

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
  unfold partial_cmp
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr ho as ⟨x, hx⟩
  subst hx
  exact ⟨x, ho, rfl⟩

end CoreCmpPartialOrdSharedSecretParticipant
end keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts

namespace keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreFmtDisplay
open Aeneas Aeneas.Std Result
open Keystore2Verify.StepAdapters
open android_hardware_security_sharedsecret.aidl.android.hardware.security.sharedsecret

/-- **Spec theorem for `keystore2::shared_secret_negotiation::{impl core::fmt::Display for
keystore2::shared_secret_negotiation::SharedSecretParticipant}::fmt`**

termination only: `fmt` formats an `Aidl` participant as `"{descriptor}/{instance}"` and a
`Hidl` participant as `"{package}@V{ma}.{mi}::{interface}/{strongbox|default}"` into `f` without
panicking for any `SharedSecretParticipant` and `Formatter`.
dropped effect: in extraction, `core::fmt::Arguments` is erased to `Unit` (idealisation I10) and
`core::fmt::Formatter::write_fmt` drops written text, formatter state updates, and underlying
write errors (`Aeneas/Std/Core/Fmt.lean`), so neither the formatted output nor `fmt::Result` error
propagation is constrained here.
Intent: shared_secret_negotiation.rs:65-82. -/
@[step]
theorem fmt_spec (self : SharedSecretParticipant) (f : core.fmt.Formatter) :
    fmt self f ⦃ (_ : core.result.Result Unit core.fmt.Error × core.fmt.Formatter) =>
      True ⦄ := by
  unfold fmt
  cases self with
  | Aidl «instance» =>
    unfold ISharedSecret.ISharedSecret.get_descriptor.default
    step*
    unfold core.fmt.Formatter.write_fmt
    step*
  | Hidl is_strongbox p =>
    rcases p with ⟨ma, mi⟩
    cases is_strongbox
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step*
      unfold core.fmt.Formatter.write_fmt
      step*
    · simp only [↓reduceIte]
      step*
      unfold core.fmt.Formatter.write_fmt
      step*

end keystore2.shared_secret_negotiation.SharedSecretParticipant.Insts.CoreFmtDisplay
