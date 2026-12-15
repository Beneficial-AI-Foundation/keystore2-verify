import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Proofs.Lemmas.SpecStyle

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
  by_cases c2 : self.counter.val ≤ 2
  · have h1 : (0#u32 ≤ self.counter) := by scalar_tac
    have h2 : self.counter ≤ 2#u32 := by scalar_tac
    simp only [h1, h2, ite_true]
    refine Keystore2Verify.SpecStyle.spec_of_ok rfl ⟨fun _ => rfl, fun h => by omega⟩
  · have h3 : 3 ≤ self.counter.val := by omega
    have h0 : (0#u32 ≤ self.counter) := by scalar_tac
    have h2 : ¬ self.counter ≤ 2#u32 := by scalar_tac
    have h3' : (3#u32 ≤ self.counter) := by scalar_tac
    obtain ⟨el, hel, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.1 (he h3)
    have hod : apc.RateInfo.ONE_DAY = core.time.Duration.from_secs 86400#u64 := by
      unfold apc.RateInfo.ONE_DAY
      have e1 : (60#u64 * 60#u64 : Result Std.U64) = ok 3600#u64 := by rfl
      have e2 : (3600#u64 * 24#u64 : Result Std.U64) = ok 86400#u64 := by rfl
      simp only [e1, e2, bind_ok]
    have fin : ∀ (B : Nat) (bo : core.time.Duration), dnanos bo = B * 1000000000 →
        (if self.counter.val ≤ 5 then 30
          else if self.counter.val ≤ 16 then 60 * 2 ^ (self.counter.val - 6) else 86400) = B →
        (do let elapsed ← std.time.Instant.elapsed self.timestamp
            core.time.Duration.checked_sub bo elapsed) ⦃ (result : Option core.time.Duration) =>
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
      intro B bo hb hB
      rw [hel]
      simp only [bind_ok]
      have hsub := hcs h3 bo el
      by_cases hle : dnanos el ≤ B * 1000000000
      · obtain ⟨d, hd, hdn⟩ := hsub.1 (by omega)
        refine Keystore2Verify.SpecStyle.spec_of_ok hd
          ⟨fun h => by omega, fun _ => ⟨el, rfl, ?_⟩⟩
        simp only [hB]
        exact ⟨fun _ => ⟨d, rfl, by omega⟩, fun h => by omega⟩
      · rw [Nat.not_le] at hle
        refine Keystore2Verify.SpecStyle.spec_of_ok (hsub.2 (by omega))
          ⟨fun h => rfl, fun _ => ⟨el, rfl, ?_⟩⟩
        simp only [hB]
        exact ⟨fun h => by omega, fun _ => by simp⟩
    have hfs3 := hfs h3
    have hdn : ∀ s : Std.U64, ∃ d, core.time.Duration.from_secs s = ok d ∧
        dnanos d = s.val * 1000000000 := hfs3
    obtain ⟨dod, hdod, hdodn⟩ := hdn 86400#u64
    by_cases c5 : self.counter.val ≤ 5
    · have h5 : self.counter ≤ 5#u32 := by scalar_tac
      obtain ⟨d30, hd30, hd30n⟩ := hdn 30#u64
      simp only [h0, h2, h3', h5, ite_true, ite_false, hd30, bind_ok]
      exact fin 30 d30 (by simpa using hd30n) (by simp [c5])
    · have h5 : ¬ self.counter ≤ 5#u32 := by scalar_tac
      have h6 : (6#u32 ≤ self.counter) := by scalar_tac
      by_cases c16 : self.counter.val ≤ 16
      · have h16 : self.counter ≤ 16#u32 := by scalar_tac
        obtain ⟨d60, hd60, hd60n⟩ := hdn 60#u64
        obtain ⟨i, hi, hiv, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.1
          (Aeneas.Std.UScalar.sub_spec (x := self.counter) (y := 6#u32) (by scalar_tac))
        obtain ⟨i1, hi1, hi1v, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.1
          (Aeneas.Std.U32.ShiftLeft_spec 1#u32 i (by scalar_tac))
        have hi1n : i1.val = 2 ^ (self.counter.val - 6) := by
          rw [hi1v, hiv, Nat.shiftLeft_eq]
          simp only [Aeneas.Std.U32.size, Aeneas.Std.U32.numBits]
          have : 2 ^ (self.counter.val - 6) < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
          simp
          omega
        have hlt : 2 ^ (self.counter.val - 6) ≤ 2 ^ 10 :=
          Nat.pow_le_pow_right (by omega) (by omega)
        obtain ⟨hm, -⟩ := hcm (by omega) (by omega) d60 i1
        have h60v : (60#u64).val = 60 := rfl
        obtain ⟨dm, hdm, hdmn⟩ := hm (by
          refine le_trans ?_ (show 60 * 1000000000 * 2 ^ 10 ≤ ExternalsMore.durationNanosMax by
            norm_num [ExternalsMore.durationNanosMax])
          rw [hd60n, hi1n, h60v]
          exact Nat.mul_le_mul_left _ hlt)
        simp only [h0, h2, h3', h5, h6, h16, ite_true, ite_false, hd60, hi, bind_ok, hi1,
          hdm, hod, hdod, Aeneas.Std.core.option.Option.unwrap_or]
        refine fin (60 * 2 ^ (self.counter.val - 6)) dm ?_ (by simp [c5, c16])
        rw [hdmn, hd60n, hi1n, h60v]
        ring
      · have h16 : ¬ self.counter ≤ 16#u32 := by scalar_tac
        simp only [h0, h2, h3', h5, h6, h16, ite_true, ite_false, hod, hdod, bind_ok]
        exact fin 86400 dod (by simpa using hdodn) (by simp [c5, c16])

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
