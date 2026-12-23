/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.KeyParameter.ParamTraits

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

private lemma vecClone_spec (v : alloc.vec.Vec key_parameter.KeyParameter)
    (hkp : ∀ x ∈ v.val, kpClone x = ok x) :
    alloc.vec.CloneVec.clone key_parameter.KeyParameter.Insts.CoreCloneClone v
      ⦃ (r : alloc.vec.Vec key_parameter.KeyParameter) => r = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  step with Slice.clone_spec (clone := kpClone) (s := v.slice) hkp
  rw [← s_post]

/-- **Spec theorem for
`keystore2::legacy_blob::{impl core::clone::Clone
for keystore2::legacy_blob::LegacyKeyCharacteristics}::clone`**

conditional: if cloning each `KeyParameter` present in `lkcList self` returns an equal value,
the clone of `self` returns `self`. Hypothesis: `kpClone x = ok x` for each `x ∈ lkcList self`
(vacuous when the vector is empty). -/
@[step]
theorem clone_spec (self : legacy_blob.LegacyKeyCharacteristics)
    (hkp : ∀ x ∈ lkcList self, kpClone x = ok x) :
    clone self ⦃ (result : legacy_blob.LegacyKeyCharacteristics) =>
      result = self ⦄ := by
  unfold clone
  split
  · step with vecClone_spec _ hkp
    rw [v_post]
  · step with vecClone_spec _ hkp
    rw [v_post]

end keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCloneClone

namespace keystore2.legacy_blob.LegacyKeyCharacteristics.Insts
namespace CoreCmpPartialEqLegacyKeyCharacteristics
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCmpPartialEqKeyParameter → kpEqInst

private lemma kpAllM
    (xs ys : List key_parameter.KeyParameter) (hlen : xs.length = ys.length)
    (h : ∀ i (h1 : i < xs.length) (h2 : i < ys.length),
      xs.take i = ys.take i →
      ∃ r, kpEqInst.eq (xs[i]) (ys[i]) = ok r ∧ (r = true ↔ xs[i] = ys[i])) :
    ∃ r, List.allM (fun (p : key_parameter.KeyParameter × key_parameter.KeyParameter) =>
      kpEqInst.eq p.1 p.2) (List.zip xs ys) = ok r ∧ (r = true ↔ xs = ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨true, by simp [pure_tc_eq], by simp⟩
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have ht : xs.length = ys.length := by simpa using hlen
      obtain ⟨r1, hr1, hiff⟩ := h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) rfl
      simp only [List.getElem_cons_zero] at hr1 hiff
      cases r1
      · refine ⟨false, ?_, ?_⟩
        · simp [List.zip_cons_cons, List.allM_cons, hr1, pure_tc_eq]
        · simp only [Bool.false_eq_true, false_iff, List.cons.injEq, not_and]
          intro hxy
          exact absurd (hiff.2 hxy) (by simp)
      · have hxy : x = y := hiff.1 rfl
        subst hxy
        have htail : ∀ i (h1 : i < xs.length) (h2 : i < ys.length),
            xs.take i = ys.take i →
            ∃ r, kpEqInst.eq (xs[i]) (ys[i]) = ok r ∧ (r = true ↔ xs[i] = ys[i]) := by
          intro i h1 h2 htake
          exact h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
            (by simp [List.take_succ_cons, htake])
        obtain ⟨r2, hr2, hiff2⟩ := ih ys ht htail
        refine ⟨r2, ?_, ?_⟩
        · simp [List.zip_cons_cons, List.allM_cons, hr1, hr2, pure_tc_eq]
        · simp [hiff2]

private lemma vecEq_spec (a b : alloc.vec.Vec key_parameter.KeyParameter)
    (h : a.val.length = b.val.length →
      ∀ i (h1 : i < a.val.length) (h2 : i < b.val.length),
        a.val.take i = b.val.take i →
        ∃ r, kpEqInst.eq (a.val[i]) (b.val[i]) = ok r ∧ (r = true ↔ a.val[i] = b.val[i])) :
    alloc.vec.partial_eq.PartialEqVec.eq kpEqInst a b ⦃ (r : Bool) =>
      (r = true ↔ a.val = b.val) ⦄ := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  by_cases hl : a.length = b.length
  · have hl' : a.val.length = b.val.length := hl
    simp only [hl, ↓reduceIte]
    obtain ⟨r, hr, hiff⟩ := kpAllM a.val b.val hl' (h hl')
    rw [hr, Aeneas.Std.WP.spec_ok]
    exact hiff
  · have hl' : ¬ a.val.length = b.val.length := hl
    simp only [hl, ↓reduceIte, Aeneas.Std.WP.spec_ok]
    simp only [Bool.false_eq_true, false_iff]
    intro hab
    exact hl' (by rw [hab])

/-- **Spec theorem for
`keystore2::legacy_blob::{impl
core::cmp::PartialEq<keystore2::legacy_blob::LegacyKeyCharacteristics>
for keystore2::legacy_blob::LegacyKeyCharacteristics}::eq`**

exact: a `Cache` and a `File` are never equal: the comparison returns `false` and looks at no
element.
conditional: two values of the same variant are equal exactly when their vectors are equal.
Hypothesis: when both values have the same variant and equal length, for each index `i` whose
preceding elements agree (`take i`), `kpEqInst.eq` on the `i`-th pair returns `true` iff those
two elements are equal (short-circuiting at the first mismatch). -/
@[step]
theorem eq_spec (self other : legacy_blob.LegacyKeyCharacteristics)
    (hkp : characteristicsIndex self = characteristicsIndex other →
      (lkcList self).length = (lkcList other).length →
      ∀ i (h1 : i < (lkcList self).length) (h2 : i < (lkcList other).length),
        (lkcList self).take i = (lkcList other).take i →
        ∃ r, kpEqInst.eq ((lkcList self)[i]) ((lkcList other)[i]) = ok r ∧
          (r = true ↔ (lkcList self)[i] = (lkcList other)[i])) :
    eq self other ⦃ (result : Bool) =>
      (characteristicsIndex self ≠ characteristicsIndex other → result = false) ∧
      (characteristicsIndex self = characteristicsIndex other →
        (result = true ↔ lkcList self = lkcList other)) ⦄ := by
  unfold eq
  cases self with
  | Cache a =>
    cases other with
    | Cache b =>
      simp only [legacy_blob.LegacyKeyCharacteristics.read_discriminant, ↓reduceIte]
      step with vecEq_spec a b (hkp rfl)
      exact ⟨fun h => absurd rfl h, fun _ => ‹_›⟩
    | File b =>
      simp only [legacy_blob.LegacyKeyCharacteristics.read_discriminant]
      step*
      exact ⟨fun _ => trivial, fun h => absurd h (by simp only [characteristicsIndex]; decide)⟩
  | File a =>
    cases other with
    | Cache b =>
      simp only [legacy_blob.LegacyKeyCharacteristics.read_discriminant]
      step*
      exact ⟨fun _ => trivial, fun h => absurd h (by simp only [characteristicsIndex]; decide)⟩
    | File b =>
      simp only [legacy_blob.LegacyKeyCharacteristics.read_discriminant, ↓reduceIte]
      step with vecEq_spec a b (hkp rfl)
      exact ⟨fun h => absurd rfl h, fun _ => ‹_›⟩

end CoreCmpPartialEqLegacyKeyCharacteristics
end keystore2.legacy_blob.LegacyKeyCharacteristics.Insts

namespace keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCmpOrd → kpOrdInst

/-- **Spec theorem for
`keystore2::legacy_blob::{impl core::cmp::Ord
for keystore2::legacy_blob::LegacyKeyCharacteristics}::cmp`**

exact: a `Cache` is smaller than a `File`, and a `File` is greater than a `Cache`. The
comparison looks at no element.
conditional: the comparison of two values is `lkcOrder c`: `Cache` before `File`, and two
values of one variant ordered as their vectors (`lexOrd c`). Hypothesis: when `self` and `other`
hold vectors `a` and `b` of the same variant, the opaque `alloc::vec::Vec::cmp` call on `(a, b)`
returns `lexOrd c a.val b.val`. -/
@[step]
theorem cmp_spec (self other : legacy_blob.LegacyKeyCharacteristics)
    (c : key_parameter.KeyParameter → key_parameter.KeyParameter → Ordering)
    (hcmp : ∀ a b,
      (self = .Cache a ∧ other = .Cache b ∨ self = .File a ∧ other = .File b) →
      alloc.vec.Vec.Insts.CoreCmpOrd.cmp alloc.alloc.Global kpOrdInst a b =
        ok (lexOrd c a.val b.val)) :
    cmp self other ⦃ (result : Ordering) =>
      result = lkcOrder c self other ⦄ := by
  unfold cmp
  cases self with
  | Cache a =>
    cases other with
    | Cache b =>
      have hk := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr
        (hcmp a b (Or.inl ⟨rfl, rfl⟩))
      have ho : core.cmp.impls.OrdIsize.cmp 0#isize 0#isize = Ordering.eq := by
        simp only [core.cmp.impls.OrdIsize.cmp, compare, compareOfLessAndEq]
        split_ifs <;> first | rfl | scalar_tac
      simp only [legacy_blob.LegacyKeyCharacteristics.read_discriminant, ho, Std.lift]
      step*
      exact ‹_›
    | File b =>
      have ho : core.cmp.impls.OrdIsize.cmp 0#isize 1#isize = Ordering.lt := by
        simp only [core.cmp.impls.OrdIsize.cmp, compare, compareOfLessAndEq]
        split_ifs <;> first | rfl | scalar_tac
      simp only [legacy_blob.LegacyKeyCharacteristics.read_discriminant, ho, Std.lift]
      step*
      rfl
  | File a =>
    cases other with
    | Cache b =>
      have ho : core.cmp.impls.OrdIsize.cmp 1#isize 0#isize = Ordering.gt := by
        simp only [core.cmp.impls.OrdIsize.cmp, compare, compareOfLessAndEq]
        split_ifs <;> first | rfl | scalar_tac
      simp only [legacy_blob.LegacyKeyCharacteristics.read_discriminant, ho, Std.lift]
      step*
      rfl
    | File b =>
      have hk := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr
        (hcmp a b (Or.inr ⟨rfl, rfl⟩))
      have ho : core.cmp.impls.OrdIsize.cmp 1#isize 1#isize = Ordering.eq := by
        simp only [core.cmp.impls.OrdIsize.cmp, compare, compareOfLessAndEq]
        split_ifs <;> first | rfl | scalar_tac
      simp only [legacy_blob.LegacyKeyCharacteristics.read_discriminant, ho, Std.lift]
      step*
      exact ‹_›

end keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpOrd

namespace keystore2.legacy_blob.LegacyKeyCharacteristics.Insts
namespace CoreCmpPartialOrdLegacyKeyCharacteristics
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCmpOrd → kpOrdInst

/-- **Spec theorem for
`keystore2::legacy_blob::{impl
core::cmp::PartialOrd<keystore2::legacy_blob::LegacyKeyCharacteristics>
for keystore2::legacy_blob::LegacyKeyCharacteristics}::partial_cmp`**

conditional: `partial_cmp` returns `Some` of `lkcOrder c`, delegating to `CoreCmpOrd.cmp_spec`.
Hypothesis: `hcmp` from `CoreCmpOrd.cmp_spec`. -/
@[step]
theorem partial_cmp_spec (self other : legacy_blob.LegacyKeyCharacteristics)
    (c : key_parameter.KeyParameter → key_parameter.KeyParameter → Ordering)
    (hcmp : ∀ a b,
      (self = .Cache a ∧ other = .Cache b ∨ self = .File a ∧ other = .File b) →
      alloc.vec.Vec.Insts.CoreCmpOrd.cmp alloc.alloc.Global kpOrdInst a b =
        ok (lexOrd c a.val b.val)) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (lkcOrder c self other) ⦄ := by
  unfold partial_cmp
  step with keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpOrd.cmp_spec
    self other c hcmp
  rw [o_post]

end CoreCmpPartialOrdLegacyKeyCharacteristics
end keystore2.legacy_blob.LegacyKeyCharacteristics.Insts

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open legacy_blob.LegacyKeyCharacteristics.Insts
open CoreCmpOrd renaming cmp → lkcCmp
open CoreCmpPartialOrdLegacyKeyCharacteristics renaming partial_cmp → lkcPartialCmp

/-- exact: `partial_cmp` never returns `None`. It returns `Some o` exactly when `cmp` returns
`o`, and it fails exactly when `cmp` fails. -/
theorem lkc_partial_cmp (a b : legacy_blob.LegacyKeyCharacteristics)
    (r : Option Ordering) :
    lkcPartialCmp a b = ok r ↔ ∃ o, lkcCmp a b = ok o ∧ r = some o := by
  unfold lkcPartialCmp
  cases lkcCmp a b <;> simp [eq_comm]

end Keystore2Verify.LegacyBlob
