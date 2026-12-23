/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.BootLevelKeysMore

/-!
# Regression test: `LookupLevelZeroAssumption` return converse

The previous `LookupLevelZeroAssumption` only constrained runs where
`system_properties::read(PROPERTY_NAME)` returned `ok x`, leaving runs where the read failed
unconstrained even if `lookup_level_zero_km_and_strategy` returned `ok r`.

This file checks:
1. The previous one-way contract admits a bogus pair where `read` fails with `.panic` while `f`
   returns `ok (.Ok none)`.
2. The updated `LookupLevelZeroAssumption` rejects that bogus pair.
3. Under the updated contract, any returning run `f = ok r` implies `read PROPERTY_NAME` returned
   some `x`.
4. The updated contract is satisfiable for every property-read function.
-/

namespace Keystore2Verify.Tests.BootLevelKeysLookupConverse
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.BootLevelKeysMore
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open rustutils.android.system_properties renaming PropertyWatcherError → PropWatchErr

/-- The previous one-way `LookupLevelZeroAssumption` without the return-implies-read converse. -/
private def OldLookupLevelZeroAssumption {Err : Type} (root : Err → ErrRoot)
    (read : Str → Result (core.result.Result (Option String) PropWatchErr))
    (f : Result (core.result.Result
      (Option (SecurityLevel.SecurityLevel × boot_level_keys.DenyLaterStrategy)) Err)) : Prop :=
  ∀ x, read boot_level_keys.PROPERTY_NAME = ok x → ∃ r, f = ok r ∧
    match x with
    | .Ok p => r = .Ok (p.bind levelStrategyOf)
    | .Err _ => ∃ e, r = .Err e ∧ root e = ErrRoot.other

/-- Against the previous contract: a panicking property read paired with a returning lookup
(`ok (.Ok none)`) satisfies the one-way assumption vacuously. -/
theorem old_assumption_admits_nonreturning_read :
    OldLookupLevelZeroAssumption (Err := ErrRoot) id
      (fun _ => fail .panic) (ok (.Ok none)) :=
  fun _ hx => by simp at hx

/-- Against the updated contract: the same bogus pair is rejected. -/
theorem new_assumption_rejects_nonreturning_read :
    ¬ LookupLevelZeroAssumption (Err := ErrRoot) id
      (fun _ => fail .panic) (ok (.Ok none)) := by
  intro h
  obtain ⟨_, hx⟩ := h.2 (.Ok none) rfl
  simp at hx

/-- Coverage: under the updated `LookupLevelZeroAssumption`, whenever the lookup returns `ok r`,
the underlying property read returned some `x`. -/
theorem new_assumption_implies_read_returns {Err : Type} (root : Err → ErrRoot)
    (read : Str → Result (core.result.Result (Option String) PropWatchErr))
    (f : Result (core.result.Result
      (Option (SecurityLevel.SecurityLevel × boot_level_keys.DenyLaterStrategy)) Err))
    (h : LookupLevelZeroAssumption root read f)
    {r : core.result.Result
      (Option (SecurityLevel.SecurityLevel × boot_level_keys.DenyLaterStrategy)) Err}
    (hf : f = ok r) :
    ∃ x, read boot_level_keys.PROPERTY_NAME = ok x :=
  h.2 r hf

/-- Consistency: the updated `LookupLevelZeroAssumption` is satisfiable for any `read`. -/
theorem premises_consistent
    (read : Str → Result (core.result.Result (Option String) PropWatchErr)) :
    ∃ f, LookupLevelZeroAssumption (Err := ErrRoot) id read f := by
  refine ⟨do
    let x ← read boot_level_keys.PROPERTY_NAME
    match x with
    | .Ok p => ok (.Ok (p.bind levelStrategyOf))
    | .Err _ => ok (.Err .other), ?_, ?_⟩
  · intro x hx
    cases x <;> simp [hx]
  · intro r hr
    cases h : read boot_level_keys.PROPERTY_NAME with
    | ret x => exact ⟨x, rfl⟩
    | vis _ _ => simp [h] at hr
    | div => simp [h] at hr

end Keystore2Verify.Tests.BootLevelKeysLookupConverse
