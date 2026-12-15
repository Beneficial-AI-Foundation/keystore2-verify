import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.SpecStyle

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

private lemma vecClone_id (v : alloc.vec.Vec key_parameter.KeyParameter)
    (hkp : v.val ≠ [] → ∀ x, kpClone x = ok x) :
    alloc.vec.CloneVec.clone key_parameter.KeyParameter.Insts.CoreCloneClone v = ok v := by
  unfold alloc.vec.CloneVec.clone
  have h := Slice.clone_spec (clone := kpClone) (s := v.slice) (by
    intro x hx
    exact hkp (List.ne_nil_of_mem hx) x)
  obtain ⟨s', hs', hs'e⟩ := (Keystore2Verify.SpecStyle.spec_iff_ok).1 h
  change Slice.clone kpClone v.slice = ok s' at hs'
  have : v.slice = s' := hs'e
  rw [hs', ← this]
  simp [Aeneas.Std.bind_tc_ok]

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
  cases self with
  | Cache v =>
    unfold clone
    dsimp only
    rw [vecClone_id v hkp]
    simp [Aeneas.Std.WP.spec_ok]
  | File v =>
    unfold clone
    dsimp only
    rw [vecClone_id v hkp]
    simp [Aeneas.Std.WP.spec_ok]

end keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCloneClone

namespace keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpPartialEqLegacyKeyCharacteristics
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCmpPartialEqKeyParameter → kpEqInst

private lemma kpAllM (h : ∀ x y, ∃ r, kpEqInst.eq x y = ok r ∧ (r = true ↔ x = y))
    (xs ys : List key_parameter.KeyParameter) (hlen : xs.length = ys.length) :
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
      obtain ⟨r1, hr1, hiff⟩ := h x y
      obtain ⟨r2, hr2, hiff2⟩ := ih ys ht
      cases r1
      · refine ⟨false, ?_, ?_⟩
        · simp [hr1, pure_tc_eq]
        · simp only [Bool.false_eq_true, false_iff, List.cons.injEq, not_and]
          intro hxy
          exact absurd (hiff.2 hxy) (by simp)
      · have hxy : x = y := hiff.1 rfl
        subst hxy
        refine ⟨r2, ?_, ?_⟩
        · simp [hr1, hr2, pure_tc_eq]
        · simp [hiff2]

private lemma vecEq_spec (a b : alloc.vec.Vec key_parameter.KeyParameter)
    (h : a.val.length = b.val.length → a.val ≠ [] →
      ∀ x y, ∃ r, kpEqInst.eq x y = ok r ∧ (r = true ↔ x = y)) :
    alloc.vec.partial_eq.PartialEqVec.eq kpEqInst a b ⦃ (r : Bool) =>
      (r = true ↔ a.val = b.val) ⦄ := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  by_cases hl : a.length = b.length
  · have hl' : a.val.length = b.val.length := hl
    simp only [hl, ↓reduceIte]
    by_cases hne : a.val = []
    · have hb : b.val = [] := List.length_eq_zero_iff.1 (by rw [← hl', hne]; rfl)
      rw [hne, hb]
      simp [pure_tc_eq, Aeneas.Std.WP.spec_ok]
    · obtain ⟨r, hr, hiff⟩ := kpAllM (h hl' hne) a.val b.val hl'
      rw [hr, Aeneas.Std.WP.spec_ok]
      exact hiff
  · have hl' : ¬ a.val.length = b.val.length := hl
    simp only [hl, ↓reduceIte, Aeneas.Std.WP.spec_ok]
    simp only [Bool.false_eq_true, false_iff]
    intro hab
    exact hl' (by rw [hab])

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
  cases self with
  | Cache a =>
    cases other with
    | Cache b =>
      unfold eq
      simp only [legacy_blob.LegacyKeyCharacteristics.read_discriminant]
      simp only [characteristicsIndex, lkcList, ↓reduceIte]
      have := vecEq_spec a b (hkp rfl)
      refine Aeneas.Std.WP.spec_mono this ?_
      intro r hr
      exact ⟨by simp, fun _ => hr⟩
    | File b =>
      unfold eq
      simp [legacy_blob.LegacyKeyCharacteristics.read_discriminant, characteristicsIndex,
        Aeneas.Std.WP.spec_ok]
  | File a =>
    cases other with
    | Cache b =>
      unfold eq
      simp [legacy_blob.LegacyKeyCharacteristics.read_discriminant, characteristicsIndex,
        Aeneas.Std.WP.spec_ok]
    | File b =>
      unfold eq
      simp only [legacy_blob.LegacyKeyCharacteristics.read_discriminant]
      simp only [characteristicsIndex, lkcList, ↓reduceIte]
      have := vecEq_spec a b (hkp rfl)
      refine Aeneas.Std.WP.spec_mono this ?_
      intro r hr
      exact ⟨by simp, fun _ => hr⟩

end keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpPartialEqLegacyKeyCharacteristics

namespace keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob
open key_parameter.KeyParameter.Insts renaming CoreCmpOrd → kpOrdInst

private lemma vecCmp_ok
    (c : key_parameter.KeyParameter → key_parameter.KeyParameter → Ordering)
    (a b : alloc.vec.Vec key_parameter.KeyParameter)
    (hc : a.val ≠ [] → b.val ≠ [] → ∀ x y, kpOrdInst.cmp x y = ok (c x y))
    (hv : a.val ≠ [] → b.val ≠ [] → VecCmpSpec c)
    (hnil : a.val = [] ∨ b.val = [] →
      alloc.vec.Vec.Insts.CoreCmpOrd.cmp alloc.alloc.Global kpOrdInst a b =
        ok (lexOrd c a.val b.val)) :
    alloc.vec.Vec.Insts.CoreCmpOrd.cmp alloc.alloc.Global kpOrdInst a b =
      ok (lexOrd c a.val b.val) := by
  by_cases hne : a.val = [] ∨ b.val = []
  · exact hnil hne
  · push Not at hne
    exact hv hne.1 hne.2 (hc hne.1 hne.2) a b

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
  cases self with
  | Cache a =>
    cases other with
    | Cache b =>
      have hk := vecCmp_ok c a b (fun h1 h2 => hc rfl h1 h2) (fun h1 h2 => hv rfl h1 h2)
        (fun h => hnil a b (Or.inl ⟨rfl, rfl⟩) h)
      unfold cmp
      simp [legacy_blob.LegacyKeyCharacteristics.read_discriminant,
        core.cmp.impls.OrdIsize.cmp, Std.lift, hk, lkcOrder, characteristicsIndex, lkcList,
        Aeneas.Std.WP.spec_ok]
    | File b =>
      unfold cmp
      simp [legacy_blob.LegacyKeyCharacteristics.read_discriminant,
        core.cmp.impls.OrdIsize.cmp, Std.lift, lkcOrder, characteristicsIndex, compare,
        compareOfLessAndEq]
  | File a =>
    cases other with
    | Cache b =>
      unfold cmp
      simp [legacy_blob.LegacyKeyCharacteristics.read_discriminant,
        core.cmp.impls.OrdIsize.cmp, Std.lift, lkcOrder, characteristicsIndex, compare,
        compareOfLessAndEq]
    | File b =>
      have hk := vecCmp_ok c a b (fun h1 h2 => hc rfl h1 h2) (fun h1 h2 => hv rfl h1 h2)
        (fun h => hnil a b (Or.inr ⟨rfl, rfl⟩) h)
      unfold cmp
      simp [legacy_blob.LegacyKeyCharacteristics.read_discriminant,
        core.cmp.impls.OrdIsize.cmp, Std.lift, hk, lkcOrder, characteristicsIndex, lkcList,
        Aeneas.Std.WP.spec_ok]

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
  obtain ⟨o, ho, hoe⟩ := (Keystore2Verify.SpecStyle.spec_iff_ok).1
    (keystore2.legacy_blob.LegacyKeyCharacteristics.Insts.CoreCmpOrd.cmp_spec self other c hc
      hv hnil)
  unfold partial_cmp
  rw [ho]
  simp only [bind_ok]
  rw [Aeneas.Std.WP.spec_ok, hoe]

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
  unfold lkcClone
  cases h : vecClone kpCloneInst v <;> simp [h, eq_comm]

/-- exact: the clone of `File v` is a `File` of the element-wise clone of `v`, and it returns
exactly when that clone does. -/
theorem lkc_clone_file (v : alloc.vec.Vec key_parameter.KeyParameter)
    (r : legacy_blob.LegacyKeyCharacteristics) :
    lkcClone (.File v) = ok r ↔ ∃ v', vecClone kpCloneInst v = ok v' ∧
      r = .File v' := by
  unfold lkcClone
  cases h : vecClone kpCloneInst v <;> simp [h, eq_comm]

/-- exact: two `Cache` values are equal when the two vectors are: the vectors have the same
length and the elements are equal pairwise, as the generated comparison of `KeyParameter` says. -/
theorem lkc_eq_cache (a b : alloc.vec.Vec key_parameter.KeyParameter) :
    lkcEq (.Cache a) (.Cache b) =
      vecEq kpEqInst a b := by
  unfold lkcEq
  simp [legacy_blob.LegacyKeyCharacteristics.read_discriminant]

/-- exact: two `File` values are equal when the two vectors are, as for `Cache`. -/
theorem lkc_eq_file (a b : alloc.vec.Vec key_parameter.KeyParameter) :
    lkcEq (.File a) (.File b) =
      vecEq kpEqInst a b := by
  unfold lkcEq
  simp [legacy_blob.LegacyKeyCharacteristics.read_discriminant]

/-- exact: two `Cache` values are compared as their vectors: element by element, a shorter
prefix being smaller. The comparison of vectors is an external function, so this statement says
nothing about its result. -/
theorem lkc_cmp_cache (a b : alloc.vec.Vec key_parameter.KeyParameter) :
    lkcCmp (.Cache a) (.Cache b) =
      vecCmp alloc.alloc.Global kpOrdInst a b := by
  unfold lkcCmp
  simp [legacy_blob.LegacyKeyCharacteristics.read_discriminant, core.cmp.impls.OrdIsize.cmp,
    Std.lift]

/-- exact: two `File` values are compared as their vectors, as for `Cache`. -/
theorem lkc_cmp_file (a b : alloc.vec.Vec key_parameter.KeyParameter) :
    lkcCmp (.File a) (.File b) =
      vecCmp alloc.alloc.Global kpOrdInst a b := by
  unfold lkcCmp
  simp [legacy_blob.LegacyKeyCharacteristics.read_discriminant, core.cmp.impls.OrdIsize.cmp,
    Std.lift]

/-- exact: `partial_cmp` never returns `None`. It returns `Some o` exactly when `cmp` returns
`o`, and it fails exactly when `cmp` fails. -/
theorem lkc_partial_cmp (a b : legacy_blob.LegacyKeyCharacteristics)
    (r : Option Ordering) :
    lkcPartialCmp a b = ok r ↔ ∃ o, lkcCmp a b = ok o ∧ r = some o := by
  unfold lkcPartialCmp
  cases lkcCmp a b <;> simp [eq_comm]

end Keystore2Verify.LegacyBlob
