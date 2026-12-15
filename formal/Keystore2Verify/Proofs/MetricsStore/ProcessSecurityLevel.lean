import Keystore2Verify.Specs.Defs.MetricsStore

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
