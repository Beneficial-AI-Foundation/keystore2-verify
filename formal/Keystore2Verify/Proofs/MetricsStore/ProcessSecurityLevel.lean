/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.MetricsStore
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Statement for `keystore2::metrics_store::process_security_level`

`process_security_level` maps a KeyMint security level to the security level of the metrics
atoms. The translation returns the metrics constant itself, so the statement is an equation.

Source: "keystore2/src/metrics_store.rs"
-/

namespace Keystore2Verify.MetricsStore
open Aeneas Aeneas.Std Result keystore2
open android_security_metrics.aidl.android.security.metrics.SecurityLevel.SecurityLevel

/-- exact: `process_security_level` maps the KeyMint level 0 (SOFTWARE), 1 (TRUSTED_ENVIRONMENT),
2 (STRONGBOX) and 100 (KEYSTORE) to the metrics constants `SECURITY_LEVEL_SOFTWARE`,
`SECURITY_LEVEL_TRUSTED_ENVIRONMENT`, `SECURITY_LEVEL_STRONGBOX` and `SECURITY_LEVEL_KEYSTORE`,
and every other `i32` to `SECURITY_LEVEL_UNSPECIFIED`. The result is the constant itself, which
is a `Result` in the translation: the function fails exactly when the constant does. -/
theorem process_security_level_cases (sec_level : Std.I32) :
    metrics_store.process_security_level sec_level =
      if sec_level.val = 0 then SECURITY_LEVEL_SOFTWARE
      else if sec_level.val = 1 then SECURITY_LEVEL_TRUSTED_ENVIRONMENT
      else if sec_level.val = 2 then SECURITY_LEVEL_STRONGBOX
      else if sec_level.val = 100 then SECURITY_LEVEL_KEYSTORE
      else SECURITY_LEVEL_UNSPECIFIED := by
  unfold metrics_store.process_security_level
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i h0 h1 h2 h100
    have h0' : sec_level.val ≠ 0 := fun h => h0 (IScalar.val_eq_imp _ _ h)
    have h1' : sec_level.val ≠ 1 := fun h => h1 (IScalar.val_eq_imp _ _ h)
    have h2' : sec_level.val ≠ 2 := fun h => h2 (IScalar.val_eq_imp _ _ h)
    have h100' : sec_level.val ≠ 100 := fun h => h100 (IScalar.val_eq_imp _ _ h)
    simp [h0', h1', h2', h100']

end Keystore2Verify.MetricsStore

namespace keystore2.metrics_store
open Aeneas Aeneas.Std Result
open Keystore2Verify.ExternalsMore
open android_security_metrics.aidl.android.security.metrics.SecurityLevel.SecurityLevel

/-- **Spec theorem for `keystore2::metrics_store::process_security_level`**

Maps a KeyMint `SecurityLevel` integer to the corresponding Android metrics `SecurityLevel`
constant: 0 (`SOFTWARE`) to 1 (`SECURITY_LEVEL_SOFTWARE`), 1 (`TRUSTED_ENVIRONMENT`) to 2
(`SECURITY_LEVEL_TRUSTED_ENVIRONMENT`), 2 (`STRONGBOX`) to 3 (`SECURITY_LEVEL_STRONGBOX`),
100 (`KEYSTORE`) to 4 (`SECURITY_LEVEL_KEYSTORE`), and every other `i32` to 0
(`SECURITY_LEVEL_UNSPECIFIED`). Because the five metrics `SecurityLevel` AIDL constants are
opaque in extraction, each branch takes `ExternalsMore.AidlConstAssumption` pinning the constant
reached on that branch to its AIDL numeric value
(`fvs-harness/aidl/android_security_metrics/src/lib.rs:439-447`).
Intent: metrics_store.rs:492-502. -/
@[step]
theorem process_security_level_spec (sec_level : Std.I32)
    (h_sw : sec_level.val = 0 → AidlConstAssumption SECURITY_LEVEL_SOFTWARE 1#i32)
    (h_tee : sec_level.val = 1 → AidlConstAssumption SECURITY_LEVEL_TRUSTED_ENVIRONMENT 2#i32)
    (h_sb : sec_level.val = 2 → AidlConstAssumption SECURITY_LEVEL_STRONGBOX 3#i32)
    (h_ks : sec_level.val = 100 → AidlConstAssumption SECURITY_LEVEL_KEYSTORE 4#i32)
    (h_unspec : sec_level.val ≠ 0 → sec_level.val ≠ 1 → sec_level.val ≠ 2 →
      sec_level.val ≠ 100 → AidlConstAssumption SECURITY_LEVEL_UNSPECIFIED 0#i32) :
    process_security_level sec_level
      ⦃ (result :
          android_security_metrics.aidl.android.security.metrics.SecurityLevel.SecurityLevel) =>
      (sec_level.val = 0 → result = 1#i32) ∧
      (sec_level.val = 1 → result = 2#i32) ∧
      (sec_level.val = 2 → result = 3#i32) ∧
      (sec_level.val = 100 → result = 4#i32) ∧
      (sec_level.val ≠ 0 → sec_level.val ≠ 1 → sec_level.val ≠ 2 → sec_level.val ≠ 100 →
        result = 0#i32) ⦄ := by
  unfold process_security_level
  split
  · step with Keystore2Verify.SpecStyle.spec_of_ok (h_sw rfl) rfl as ⟨r, hr⟩
    subst hr
    exact ⟨fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h0 _ _ _ => absurd rfl h0⟩
  · step with Keystore2Verify.SpecStyle.spec_of_ok (h_tee rfl) rfl as ⟨r, hr⟩
    subst hr
    exact ⟨fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun _ h1 _ _ => absurd rfl h1⟩
  · step with Keystore2Verify.SpecStyle.spec_of_ok (h_sb rfl) rfl as ⟨r, hr⟩
    subst hr
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => rfl,
      fun h => absurd h (by decide), fun _ _ h2 _ => absurd rfl h2⟩
  · step with Keystore2Verify.SpecStyle.spec_of_ok (h_ks rfl) rfl as ⟨r, hr⟩
    subst hr
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun _ => rfl, fun _ _ _ h100 => absurd rfl h100⟩
  · rename_i h0 h1 h2 h100
    have h0' : sec_level.val ≠ 0 := fun h => h0 (IScalar.val_eq_imp _ _ h)
    have h1' : sec_level.val ≠ 1 := fun h => h1 (IScalar.val_eq_imp _ _ h)
    have h2' : sec_level.val ≠ 2 := fun h => h2 (IScalar.val_eq_imp _ _ h)
    have h100' : sec_level.val ≠ 100 := fun h => h100 (IScalar.val_eq_imp _ _ h)
    step with Keystore2Verify.SpecStyle.spec_of_ok (h_unspec h0' h1' h2' h100') rfl as ⟨r, hr⟩
    subst hr
    exact ⟨fun h => absurd h h0', fun h => absurd h h1', fun h => absurd h h2',
      fun h => absurd h h100', fun _ _ _ _ => rfl⟩

end keystore2.metrics_store
