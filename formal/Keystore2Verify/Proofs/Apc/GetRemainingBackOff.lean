/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::apc::{keystore2::apc::RateInfo}`

`RateInfo::ONE_DAY` is 86400 seconds. `RateInfo::get_remaining_back_off` returns `None` with at
most 2 failed attempts, and otherwise the time left of a back-off of 30 seconds (3 to 5 failed
attempts), 60 seconds times `2 ^ (counter - 6)` (6 to 16) or one day (17 or more), or `None` when
elapsed time exceeds the back-off.

Source: "keystore2/src/apc.rs"
-/

namespace keystore2.apc.RateInfo
open Aeneas Aeneas.Std Result
open Keystore2Verify

/-- `ONE_DAY` is `Duration::from_secs 86400`, given a triple for `from_secs`. -/
private theorem one_day_spec {dnanos : core.time.Duration → Nat}
    (hfs : ∀ s : Std.U64,
      core.time.Duration.from_secs s ⦃ v => dnanos v = s.val * 1000000000 ⦄) :
    apc.RateInfo.ONE_DAY ⦃ d => dnanos d = 86400 * 1000000000 ⦄ := by
  unfold apc.RateInfo.ONE_DAY
  step*

/-- **Spec theorem for
`keystore2::apc::{keystore2::apc::RateInfo}::get_remaining_back_off`**

boundary(std::time::Instant::elapsed): the statement pins the start `self.timestamp` and the
outcome `elapsed` of the clock read (one read per statement, idealisation I3); the clock is ambient
state.
conditional: with at most 2 failed attempts there is no back-off: the result is `None`. In the Rust
source this path returns before the clock is read. With 3 or more failed attempts the back-off
`back_off`, in seconds, is 30 (3 to 5 failed attempts), 60 times `2 ^ (counter - 6)` (6 to 16: from
60 seconds up to 1024 minutes; the product never overflows, so the fallback to `ONE_DAY` in the
Rust source is not taken) or `ONE_DAY`, 86400 (17 or more). While at most the back-off has elapsed
since `self.timestamp`, the result is `Some d` with `d` the remaining time (`d + elapsed` is the
back-off; `d` is zero when exactly the back-off has elapsed); once more has elapsed, it is `None`.
Hypotheses, only on the path with 3 or more failed attempts: the assumptions about
`Duration::from_secs` and `Duration::checked_sub`, with the observation `dnanos` of a duration in
nanoseconds, and that the clock read `Instant::elapsed` returns; only with 6 to 16 failed attempts:
the assumption about `Duration::checked_mul`. The path with at most 2 failed attempts calls none of
them.
Intent: the doc comment of `RateInfo` (apc.rs:96-103: 30 seconds after the third failed attempt,
then doubling with every attempt from the sixth, saturating at 24 hours) and the comment
apc.rs:129-132 (`back_off.checked_sub(elapsed)` is the remaining back-off, or `None` once `elapsed`
exceeds it). -/
@[step]
theorem get_remaining_back_off_spec (dnanos : core.time.Duration → Nat) (self : RateInfo)
    (hfs : 3 ≤ self.counter.val → ExternalsMore.DurationFromSecsSpec dnanos)
    (hcm : 6 ≤ self.counter.val → self.counter.val ≤ 16 →
      ExternalsMore.DurationCheckedMulSpec dnanos)
    (hcs : 3 ≤ self.counter.val → Database.DurationCheckedSubSpec dnanos)
    (he : 3 ≤ self.counter.val → std.time.Instant.elapsed self.timestamp ⦃ fun _ => True ⦄) :
    get_remaining_back_off self ⦃ (result : Option core.time.Duration) =>
      (self.counter.val ≤ 2 → result = none) ∧
      (3 ≤ self.counter.val → ∃ elapsed,
        std.time.Instant.elapsed self.timestamp = ok elapsed ∧
        let back_off :=
          if self.counter.val ≤ 5 then 30
          else if self.counter.val ≤ 16 then 60 * 2 ^ (self.counter.val - 6)
          else 86400
        (dnanos elapsed ≤ back_off * 1000000000 →
          ∃ d, result = some d ∧ dnanos d + dnanos elapsed = back_off * 1000000000) ∧
        (back_off * 1000000000 < dnanos elapsed → result = none)) ⦄ := by
  unfold get_remaining_back_off
  have h0 : (0#u32 ≤ self.counter) := by scalar_tac
  simp only [h0, ite_true]
  split
  · step*
  · rename_i c2
    have h3 : 3 ≤ self.counter.val := by scalar_tac
    have h3' : (3#u32 ≤ self.counter) := by scalar_tac
    have hfs3 := fun s => Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hfs h3 s)
    have hsub := hcs h3
    have hsub' : ∀ a b, core.time.Duration.checked_sub a b ⦃ r =>
        (dnanos b ≤ dnanos a → ∃ d, r = some d ∧ dnanos d + dnanos b = dnanos a) ∧
        (dnanos a < dnanos b → r = none) ⦄ := by
      intro a b
      obtain ⟨h1, h2⟩ := hsub a b
      by_cases hle : dnanos b ≤ dnanos a
      · obtain ⟨d, hd, hdn⟩ := h1 hle
        exact Keystore2Verify.SpecStyle.spec_of_ok hd
          ⟨fun _ => ⟨d, rfl, hdn⟩, fun h => by omega⟩
      · exact Keystore2Verify.SpecStyle.spec_of_ok (h2 (by omega))
          ⟨fun h => by omega, fun _ => rfl⟩
    have hel := Keystore2Verify.StepAdapters.spec_with_eq (he h3)
    have hod := one_day_spec hfs3
    have hcm' : ∀ (d : core.time.Duration) (m : Std.U32),
        dnanos d * m.val ≤ ExternalsMore.durationNanosMax → 6 ≤ self.counter.val →
        self.counter.val ≤ 16 → core.time.Duration.checked_mul d m
          ⦃ r => ∃ d', r = some d' ∧ dnanos d' = dnanos d * m.val ⦄ := by
      intro d m hlim h6 h16
      obtain ⟨hm, -⟩ := hcm h6 h16 d m
      obtain ⟨d', hd', hdn⟩ := hm hlim
      exact Keystore2Verify.SpecStyle.spec_of_ok hd' ⟨d', rfl, hdn⟩
    simp only [h3', ite_true]
    split
    · rename_i c5
      step*
      have h5 : self.counter.val ≤ 5 := by scalar_tac
      simp only [h5, ite_true]
      exact ⟨fun h => by scalar_tac, fun _ => ⟨elapsed, elapsed_post,
        fun h => (result_post (by omega)).imp fun d hd => ⟨hd.1, by omega⟩,
        fun h => result_post1 (by omega)⟩⟩
    · rename_i c5
      split
      · rename_i c6
        split
        · rename_i c16
          have c5' : ¬ self.counter.val ≤ 5 := by scalar_tac
          have c16' : self.counter.val ≤ 16 := by scalar_tac
          step as ⟨d60, h60⟩
          step as ⟨i, hi, hi6⟩
          step as ⟨i1, hi1, hi1b⟩
          have hi1n : i1.val = 2 ^ (self.counter.val - 6) := by
            rw [hi1, hi, Nat.shiftLeft_eq]
            have : 2 ^ (self.counter.val - 6) < 2 ^ 32 :=
              Nat.pow_lt_pow_right (by omega) (by omega)
            simp only [U32.size, U32.numBits, Nat.one_mul]
            exact Nat.mod_eq_of_lt this
          step as ⟨o, d', ho, hdn⟩
          · refine le_trans ?_ (show 60 * 1000000000 * 2 ^ 10 ≤ ExternalsMore.durationNanosMax by
              norm_num [ExternalsMore.durationNanosMax])
            rw [h60, hi1n]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
          subst ho
          step as ⟨d1, hd1⟩
          step as ⟨elapsed, helapsed⟩
          step as ⟨result, hr1, hr2⟩
          simp only [core.option.Option.unwrap_or] at hr1 hr2
          simp only [c5', c16', ite_true, ite_false, ← hi1n]
          rw [h60] at hdn
          exact ⟨fun h => by scalar_tac, fun _ => ⟨elapsed, helapsed,
            fun h => (hr1 (by omega)).imp fun d hd => ⟨hd.1, by omega⟩,
            fun h => hr2 (by omega)⟩⟩
        · rename_i c16
          have c5' : ¬ self.counter.val ≤ 5 := by scalar_tac
          have c16' : ¬ self.counter.val ≤ 16 := by scalar_tac
          step*
          simp only [c5', c16', ite_false]
          exact ⟨fun h => by scalar_tac, fun _ => ⟨elapsed, elapsed_post,
            fun h => (result_post (by omega)).imp fun d hd => ⟨hd.1, by omega⟩,
            fun h => result_post1 (by omega)⟩⟩
      · exfalso
        scalar_tac
end keystore2.apc.RateInfo

namespace Keystore2Verify.Apc
open Aeneas Aeneas.Std Result keystore2
open keystore2.android_security_apc.aidl.android.security.apc
open keystore2.std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault
  renaming default → hashMapDefault
open keystore2.core.time.Duration
  renaming from_secs → durationFromSecs, checked_sub → durationCheckedSub,
    checked_mul → durationCheckedMul
open keystore2.std.time.Instant renaming elapsed → instantElapsed
open Aeneas.Std.core.option.Option renaming unwrap_or → optionUnwrapOr
open keystore2.std.sync.mpsc (Sender)
open keystore2.std.collections.hash.map (HashMap)
open keystore2.std.hash.random (RandomState)
open keystore2.std.hash.random.RandomState.Insts renaming CoreDefaultDefault → randomStateDefault

/-- exact: `ONE_DAY` is the duration of `60 * 60 * 24 = 86400` seconds: the products do not
overflow, and the value is `Duration::from_secs 86400`. -/
theorem rate_info_one_day_eq :
    apc.RateInfo.ONE_DAY = durationFromSecs 86400#u64 := by
  unfold apc.RateInfo.ONE_DAY
  have e1 : (60#u64 * 60#u64 : Result Std.U64) = ok 3600#u64 := by rfl
  have e2 : (3600#u64 * 24#u64 : Result Std.U64) = ok 86400#u64 := by rfl
  simp only [e1, e2, bind_ok]

end Keystore2Verify.Apc
