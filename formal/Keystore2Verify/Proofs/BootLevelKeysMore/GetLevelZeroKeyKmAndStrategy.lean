/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.BootLevelKeysMore
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::boot_level_keys::get_level_zero_key_km_and_strategy`

`get_level_zero_key_km_and_strategy` picks the KeyMint device that protects the level 0 boot key
and the strategy that keeps later boot stages from using it: the system property fixes both, and
otherwise the TEE device and then the StrongBox device are probed by version. One spec theorem
gives the outcome of the function; a panic of `KeyMintDevice::get` or `get_or_none` is a separate
statement.

Source: "keystore2/src/boot_level_keys.rs"
-/

namespace keystore2.boot_level_keys
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.SpecStyle
open Keystore2Verify.BootLevelKeysMore (levelStrategyOf LookupLevelZeroContract
  LevelZeroFromProperty LevelZeroTeeProbed LevelZeroStrongBoxAsked)
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open SecurityLevel.SecurityLevel renaming TRUSTED_ENVIRONMENT → teeLevel,
  STRONGBOX → strongboxLevel
open raw_device.KeyMintDevice renaming get → kmGet, get_or_none → kmGetOrNone,
  version → kmVersion
open rustutils.android.system_properties renaming read → readProperty,
  PropertyWatcherError → PropWatchErr

/-- On an error `x` that `ctx` keeps, `ctx (.Err x) c` is a triple that also gives the equation. -/
private theorem ctx_err_spec {T C : Type}
    {ctx : core.result.Result T anyhow.Error → C → Result (core.result.Result T anyhow.Error)}
    {root : anyhow.Error → ErrRoot} {x : anyhow.Error} (h : CtxKeeps ctx root (.Err x)) (c : C) :
    ctx (.Err x) c
      ⦃ r1 => ctx (.Err x) c = ok r1 ∧ ∃ e, r1 = .Err e ∧ root e = root x ⦄ :=
  (h c).elim fun e he => spec_of_ok he.1 ⟨he.1, e, rfl, he.2⟩

/-! `get_level_zero_key_km_and_strategy` picks the KeyMint device that protects the level 0 key
and the strategy that keeps later boot stages from using it. The property
`ro.keystore.boot_level_key.strategy` fixes both when it holds one of four texts
(`levelStrategyOf`, through `LookupLevelZeroContract`); otherwise the code probes the TEE device and
then the StrongBox device by version (KeyMaster 4.1, version 41, is the first to support
`EARLY_BOOT_ONLY`). The statement reads the property once (`readProperty PROPERTY_NAME = ok
property`, idealisation I3). Under `KmVersionContract storedVersion`, the observed version
`kmVersion d = ok i` reads the stored field. For an acquired device this field equals the
`versionNumber` of its hardware information. The StrongBox device is asked through
`KeyMintDevice::get_or_none`; `KmGetOrNoneContract` relates its outcome to `KeyMintDevice::get`:
`HARDWARE_TYPE_UNAVAILABLE` means that there is no StrongBox device. -/

/-- **Spec theorem for `keystore2::boot_level_keys::get_level_zero_key_km_and_strategy`**

boundary(system_properties::read, KeyMintDevice::get, KeyMintDevice::get_or_none): the
statement pins the property that is read and the outcome `property` of the read (contract for
`lookup_level_zero_km_and_strategy`), and the outcomes of `KeyMintDevice::get`, `get_or_none` and
`version` for the levels; the property store is ambient state, and which devices and versions the
Binder service manager gives is ambient state, not stated.
dropped effect: a device that the function does not return is dropped unused, which releases its
Binder handle (`Strong<dyn IKeyMintDevice>`, raw_device.rs:51): the TEE device `tee` when the
StrongBox step returns an error or a device of version at least 41, and the StrongBox device when
it is older than 41; the model does not represent the drop (idealisation I1).
conditional: if the read of the property fails, the result is an error whose root cause is the
error of the read (`other`); in the Rust source this path returns before any device is asked. If
the property holds one of the four accepted texts `p`, with the level `level` and the strategy
`strategy` (`levelStrategyOf p`), `KeyMintDevice::get level` is asked: on `Ok dev` the result is
`(dev, strategy)`, and on an error `x` the result is an error that is `x` with a context added
("Get KM instance failed.", `WithStringContext`) and has the root cause of `x`; in the Rust source
this path returns before any version is probed. If the property is absent or holds none of the
four accepted texts, `KeyMintDevice::get` of the TEE level is asked: an error `x` gives an error
that is `x` with a context added ("Get TEE instance failed.") and has the root cause of `x`. If it
gives the device `tee` with a version of at least 41 (KeyMaster 4.1), the result is
`(tee, EarlyBootOnly)`, and the StrongBox device is not asked. If `tee` is older than 41,
`get_or_none` of the StrongBox level is asked: an error `x` gives an error that is `x` with a
context added ("Get Strongbox instance failed.") and has the root cause of `x`; a StrongBox device
`sb` with a version of at least 41 gives `(sb, EarlyBootOnly)`; no device (`Ok None`), or a
StrongBox device older than 41, gives `(tee, MaxUsesPerBoot)`. The context messages are not stated
(message text not specified, idealisation I6).
Hypotheses: `LookupLevelZeroContract root`; the read returns `property`. Each further call or
assumption is only assumed on the path that reaches it. If the read returns `Ok`:
`AllocFmtFormatSpec` and `CoreFmtArgumentsFromStrNonconstSpec` (the code builds the message before
`context` runs). If the property gives a level: `KeyMintDevice::get level` returns (it does not
panic, see `get_level_zero_key_km_and_strategy_from_property_get_fails`), and the `context` call
after it keeps its result (`StringCtxKeeps root`: an `Ok` stays the same, an `Err x` gets the root
cause of `x`). If it gives none: `SecurityLevel::TRUSTED_ENVIRONMENT` evaluates to a level `sl`,
`KeyMintDevice::get sl` returns (see `get_level_zero_key_km_and_strategy_tee_get_fails`) and the
`context` call after it keeps its result, and `version` of the TEE device returns. If that version
is below 41: `SecurityLevel::STRONGBOX` evaluates to a level `sl2`, `get_or_none sl2` returns (see
`get_level_zero_key_km_and_strategy_strongbox_get_fails`) and the `context` call after it keeps its
result, and `version` of the StrongBox device returns.
Walked errors: `StringCtxKeeps root` follows from `AnyWalkedCtxSpec` on an `Ok`, and on an error
whose cause chain can be walked; `KmGetOrNoneContract walks root` gives the outcome of
`get_or_none` from the outcome of `KeyMintDevice::get`.
Intent: the `?` at boot_level_keys.rs:92 and the doc comment of `PROPERTY_NAME`
(boot_level_keys.rs:48-52).
Intent: the doc comment of `PROPERTY_NAME` (boot_level_keys.rs:48-52: the property fixes the
KeyMint device and the strategy whatever the versions are).
Intent: boot_level_keys.rs:48-52 (the property fixes the device: no fallback to another one) and
the `?` at boot_level_keys.rs:94.
Intent: the doc comment boot_level_keys.rs:48 (without the property the device is chosen by
probing) and the `?` at boot_level_keys.rs:99.
Intent: the doc comment of `DenyLaterStrategy::EarlyBootOnly` (boot_level_keys.rs:43-45: only
KeyMint from 4.1 on supports it, and it is the more secure strategy).
Intent: the doc comment of `get_or_none` (raw_device.rs:82-83: only `HARDWARE_TYPE_UNAVAILABLE`
means that there is no device) and the `?` at boot_level_keys.rs:104.
Intent: the doc comment of `get_or_none` (raw_device.rs:82-83) and the doc comment of
`DenyLaterStrategy::MaxUsesPerBoot` (boot_level_keys.rs:39-41: the less secure fallback).
Intent: the doc comment of `DenyLaterStrategy::EarlyBootOnly` (boot_level_keys.rs:43-45: the more
secure strategy, supported from KeyMaster 4.1 on).
Intent: the doc comment of `DenyLaterStrategy::MaxUsesPerBoot` (boot_level_keys.rs:39-41: the
fallback when no device supports `EARLY_BOOT_ONLY`). -/
@[step]
theorem get_level_zero_key_km_and_strategy_spec (root : anyhow.Error → ErrRoot)
    (hlk : LookupLevelZeroContract root)
    (property : core.result.Result (Option String) PropWatchErr)
    (hp : readProperty PROPERTY_NAME = ok property)
    (hfmt : ∀ p : Option String, property = .Ok p → AllocFmtFormatSpec)
    (hstr : ∀ p : Option String, property = .Ok p → CoreFmtArgumentsFromStrNonconstSpec)
    (hget : ∀ (p : String) level strategy, property = .Ok (some p) →
      levelStrategyOf p = some (level, strategy) →
      kmGet level ⦃ (r : core.result.Result raw_device.KeyMintDevice anyhow.Error) =>
        StringCtxKeeps root r ⦄)
    (htee : ∀ p : Option String, property = .Ok p → p.bind levelStrategyOf = none →
      teeLevel ⦃ (sl : SecurityLevel.SecurityLevel) =>
        kmGet sl ⦃ (r : core.result.Result raw_device.KeyMintDevice anyhow.Error) =>
          StringCtxKeeps root r ∧
          ∀ tee, r = .Ok tee → kmVersion tee ⦃ fun _ => True ⦄ ⦄ ⦄)
    (hstrongbox : ∀ tee (i : Std.I32), LevelZeroTeeProbed property tee i → i.val < 41 →
      strongboxLevel ⦃ (sl2 : SecurityLevel.SecurityLevel) =>
        kmGetOrNone sl2 ⦃ (r : core.result.Result (Option raw_device.KeyMintDevice)
            anyhow.Error) =>
          StringCtxKeeps root r ∧
          ∀ sb, r = .Ok (some sb) → kmVersion sb ⦃ fun _ => True ⦄ ⦄ ⦄) :
    get_level_zero_key_km_and_strategy ⦃ (result : core.result.Result
        (raw_device.KeyMintDevice × DenyLaterStrategy) anyhow.Error) =>
      match result with
      | .Ok (device, strategy) =>
          LevelZeroFromProperty property device strategy ∨
          (∃ i, LevelZeroTeeProbed property device i ∧ 41 ≤ i.val ∧
            strategy = .EarlyBootOnly) ∨
          (∃ tee sl2 j, LevelZeroStrongBoxAsked property tee sl2 ∧
            kmGetOrNone sl2 = ok (.Ok (some device)) ∧ kmVersion device = ok j ∧
            41 ≤ j.val ∧ strategy = .EarlyBootOnly) ∨
          (∃ sl2, LevelZeroStrongBoxAsked property device sl2 ∧
            (kmGetOrNone sl2 = ok (.Ok none) ∨
              ∃ sb j, kmGetOrNone sl2 = ok (.Ok (some sb)) ∧
                kmVersion sb = ok j ∧ j.val < 41) ∧
            strategy = .MaxUsesPerBoot)
      | .Err e =>
          ((∃ pe, property = .Err pe) ∧ root e = ErrRoot.other) ∨
          (∃ p level strategy x, property = .Ok (some p) ∧
            levelStrategyOf p = some (level, strategy) ∧ kmGet level = ok (.Err x) ∧
            WithStringContext raw_device.KeyMintDevice x e ∧ root e = root x) ∨
          (∃ p sl x, property = .Ok p ∧ p.bind levelStrategyOf = none ∧
            teeLevel = ok sl ∧ kmGet sl = ok (.Err x) ∧
            WithStringContext raw_device.KeyMintDevice x e ∧ root e = root x) ∨
          (∃ tee sl2 x, LevelZeroStrongBoxAsked property tee sl2 ∧
            kmGetOrNone sl2 = ok (.Err x) ∧
            WithStringContext (Option raw_device.KeyMintDevice) x e ∧ root e = root x) ⦄ := by
  obtain ⟨r, hlookup, hr⟩ := hlk property hp
  unfold get_level_zero_key_km_and_strategy
  step with spec_eq_iff_ok.mpr hlookup as ⟨r', hr'⟩
  subst hr'
  cases property with
  | Err pe =>
    obtain ⟨e, rfl, hroot⟩ := hr
    step as ⟨cf, hcf⟩
    subst hcf
    have hfrom : (core.convert.FromSame anyhow.Error).from e = ok e := rfl
    step*
  | Ok p =>
    subst hr
    have := hfmt p rfl
    have := hstr p rfl
    cases hbind : p.bind levelStrategyOf with
    | some ls =>
      obtain ⟨level, strategy⟩ := ls
      cases p with
      | none => simp at hbind
      | some p0 =>
        simp only [Option.bind_some] at hbind
        obtain ⟨r1, hr1, hkeep1⟩ := spec_iff_ok.mp (hget p0 level strategy rfl hbind)
        step as ⟨cf, hcf⟩
        subst hcf
        dsimp only
        step with spec_eq_iff_ok.mpr hr1 as ⟨r1, h1⟩
        subst h1
        step; step
        step as ⟨s1, hs1⟩
        subst hs1
        cases r1 with
        | Ok dev =>
          have := fun c => spec_eq_iff_ok.mpr (hkeep1 c)
          step as ⟨r2, hr2⟩
          subst hr2
          step as ⟨cf1, hcf1⟩
          subst hcf1
          step*
          exact Or.inl ⟨p0, level, rfl, hbind, hr1⟩
        | Err x =>
          have := ctx_err_spec hkeep1
          step as ⟨r2, hce, e, hr2, hroot⟩
          subst hr2
          step as ⟨cf1, hcf1⟩
          subst hcf1
          have hfrom : (core.convert.FromSame anyhow.Error).from e = ok e := rfl
          step*
          subst result_post
          exact Or.inr (Or.inl ⟨p0, level, strategy, x, rfl, hbind, hr1, ⟨_, hce⟩, hroot⟩)
    | none =>
      obtain ⟨sl, hsl, htee_get⟩ := spec_iff_ok.mp (htee p rfl hbind)
      obtain ⟨r1, hr1, hkeep1, hver1⟩ := spec_iff_ok.mp htee_get
      step as ⟨cf, hcf⟩
      subst hcf
      dsimp only
      step with spec_eq_iff_ok.mpr hsl as ⟨sl, hsl'⟩
      subst hsl'
      step with spec_eq_iff_ok.mpr hr1 as ⟨r1, h1⟩
      subst h1
      step; step
      step as ⟨s1, hs1⟩
      subst hs1
      cases r1 with
      | Err x =>
        have := ctx_err_spec hkeep1
        step as ⟨r2, hce, e, hr2, hroot⟩
        subst hr2
        step as ⟨cf1, hcf1⟩
        subst hcf1
        have hfrom : (core.convert.FromSame anyhow.Error).from e = ok e := rfl
        step*
        subst result_post
        exact Or.inr (Or.inr (Or.inl ⟨p, sl, x, rfl, hbind, hsl, hr1, ⟨_, hce⟩, hroot⟩))
      | Ok tee =>
        have := fun c => spec_eq_iff_ok.mpr (hkeep1 c)
        step as ⟨r2, hr2⟩
        subst hr2
        step as ⟨cf1, hcf1⟩
        subst hcf1
        obtain ⟨i, hi, _⟩ := spec_iff_ok.mp (hver1 tee rfl)
        have hprobed : LevelZeroTeeProbed (.Ok p) tee i := ⟨p, sl, rfl, hbind, hsl, hr1, hi⟩
        have hkm41 : raw_device.KeyMintDevice.KEY_MASTER_V4_1 = 41#i32 := by
          unfold raw_device.KeyMintDevice.KEY_MASTER_V4_1; rfl
        step with spec_eq_iff_ok.mpr hi as ⟨i, hi'⟩
        subst hi'
        by_cases h41 : 41 ≤ i.val
        · have h41' : i ≥ raw_device.KeyMintDevice.KEY_MASTER_V4_1 := by
            rw [hkm41]; scalar_tac
          simp only [h41', ite_true]
          exact spec_of_ok rfl (Or.inr (Or.inl ⟨i, hprobed, h41, rfl⟩))
        · have hlt : i.val < 41 := by omega
          have h41' : ¬ i ≥ raw_device.KeyMintDevice.KEY_MASTER_V4_1 := by
            rw [hkm41]; scalar_tac
          simp only [h41', ite_false]
          obtain ⟨sl2, hsl2, hsb_get⟩ := spec_iff_ok.mp (hstrongbox tee i hprobed hlt)
          obtain ⟨r3, hr3, hkeep3, hver3⟩ := spec_iff_ok.mp hsb_get
          have hsb_asked : LevelZeroStrongBoxAsked (.Ok p) tee sl2 := ⟨i, hprobed, hlt, hsl2⟩
          step with spec_eq_iff_ok.mpr hsl2 as ⟨sl2, h2⟩
          subst h2
          step with spec_eq_iff_ok.mpr hr3 as ⟨r3, h3⟩
          subst h3
          step; step
          step as ⟨s3, hs3⟩
          subst hs3
          cases r3 with
          | Err x =>
            have := ctx_err_spec hkeep3
            step as ⟨r4, hce, e, hr4, hroot⟩
            subst hr4
            step as ⟨cf2, hcf2⟩
            subst hcf2
            have hfrom : (core.convert.FromSame anyhow.Error).from e = ok e := rfl
            step*
            subst result_post
            exact Or.inr (Or.inr (Or.inr ⟨tee, sl2, x, hsb_asked, hr3, ⟨_, hce⟩, hroot⟩))
          | Ok opt_sb =>
            have := fun c => spec_eq_iff_ok.mpr (hkeep3 c)
            step as ⟨r4, hr4⟩
            subst hr4
            step as ⟨cf2, hcf2⟩
            subst hcf2
            dsimp only
            cases opt_sb with
            | none =>
              exact spec_of_ok rfl
                (Or.inr (Or.inr (Or.inr ⟨sl2, hsb_asked, Or.inl hr3, rfl⟩)))
            | some sb =>
              obtain ⟨j, hj, _⟩ := spec_iff_ok.mp (hver3 sb rfl)
              step with spec_eq_iff_ok.mpr hj as ⟨j, hj'⟩
              subst hj'
              by_cases hj41 : 41 ≤ j.val
              · have hj' : j ≥ raw_device.KeyMintDevice.KEY_MASTER_V4_1 := by
                  rw [hkm41]; scalar_tac
                simp only [hj', ite_true]
                exact spec_of_ok rfl
                  (Or.inr (Or.inr (Or.inl ⟨tee, sl2, j, hsb_asked, hr3, hj, hj41, rfl⟩)))
              · have hj' : ¬ j ≥ raw_device.KeyMintDevice.KEY_MASTER_V4_1 := by
                  rw [hkm41]; scalar_tac
                simp only [hj', ite_false]
                exact spec_of_ok rfl (Or.inr (Or.inr (Or.inr ⟨sl2, hsb_asked,
                  Or.inr ⟨sb, j, hr3, hj, by omega⟩, rfl⟩)))
end keystore2.boot_level_keys

namespace Keystore2Verify.BootLevelKeysMore
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open SecurityLevel.SecurityLevel renaming TRUSTED_ENVIRONMENT → teeLevel,
  STRONGBOX → strongboxLevel
open boot_level_keys renaming get_level_zero_key_km_and_strategy → levelZero,
  lookup_level_zero_km_and_strategy → lookupLevel
open raw_device.KeyMintDevice renaming get → kmGet, get_or_none → kmGetOrNone,
  version → kmVersion
open rustutils.android.system_properties renaming read → readProperty,
  PropertyWatcherError → PropWatchErr

/-- boundary(system_properties::read, KeyMintDevice::get): the statement pins the property and the
outcome of its read, and the outcome of `KeyMintDevice::get` for the level; which device and which
version the Binder service manager gives is ambient state, not stated.
conditional: if the property holds one of the four accepted texts `p`, with the level `level`
(`levelStrategyOf p`), and `KeyMintDevice::get level` fails with `x`, the result fails with `x`.
Hypotheses: `LookupLevelZeroContract root`; the read returns `Ok (Some p)`; `get level` returns
`fail x`.
Intent: the code boot_level_keys.rs:92-97 (the device of the property is the one asked). -/
theorem get_level_zero_key_km_and_strategy_from_property_get_fails
    (root : anyhow.Error → ErrRoot) (hlk : LookupLevelZeroContract root)
    (p : String) (hp : readProperty boot_level_keys.PROPERTY_NAME = ok (ROk (some p)))
    (level : SecurityLevel.SecurityLevel) (strategy : boot_level_keys.DenyLaterStrategy)
    (hs : levelStrategyOf p = some (level, strategy)) (x : Error) (hg : kmGet level = fail x) :
    levelZero = fail x := by
  obtain ⟨r, hlookup, rfl⟩ := hlk _ hp
  unfold boot_level_keys.get_level_zero_key_km_and_strategy
  simp [hlookup, hs, hg, core.result.Result.Insts.CoreOpsTry.branch]

/-- boundary(system_properties::read, KeyMintDevice::get): the statement pins the property and the
outcome of its read, and the outcome of `KeyMintDevice::get` for the level; which device and which
version the Binder service manager gives is ambient state, not stated.
conditional: if the property is absent or holds none of the four accepted texts, and
`KeyMintDevice::get` of the TEE level fails with `x`, the result fails with `x`. Hypotheses:
`LookupLevelZeroContract root`; the read returns `Ok p` with `p.bind levelStrategyOf = none`;
`SecurityLevel::TRUSTED_ENVIRONMENT` evaluates to `ok sl`; `get sl` returns `fail x`.
Intent: the code boot_level_keys.rs:98-99 (the TEE device is asked first). -/
theorem get_level_zero_key_km_and_strategy_tee_get_fails
    (root : anyhow.Error → ErrRoot) (hlk : LookupLevelZeroContract root)
    (p : Option String) (hp : readProperty boot_level_keys.PROPERTY_NAME = ok (ROk p))
    (hn : p.bind levelStrategyOf = none)
    (sl : SecurityLevel.SecurityLevel) (x : Error) (hT : teeLevel = ok sl)
    (hg : kmGet sl = fail x) :
    levelZero = fail x := by
  obtain ⟨r, hlookup, rfl⟩ := hlk _ hp
  unfold boot_level_keys.get_level_zero_key_km_and_strategy
  simp [hlookup, hn, hT, hg, core.result.Result.Insts.CoreOpsTry.branch]

/-- boundary(system_properties::read, KeyMintDevice::get, KeyMintDevice::get_or_none): the
statement pins the property and the outcome of its read, and the outcomes of `KeyMintDevice::get`
and `get_or_none` for the levels; which devices and versions the Binder service manager gives is
ambient state, not stated.
dropped effect: the device `tee` is dropped unused while the panic unwinds, which releases its
Binder handle (`Strong<dyn IKeyMintDevice>`, raw_device.rs:51); the model does not represent the
drop (idealisation I1).
conditional: if the TEE device is older than 41 and `get_or_none` of the StrongBox level fails
with `x`, the result fails with `x`. Hypotheses: `AllocFmtFormatSpec` and
`CoreFmtArgumentsFromStrNonconstSpec` (the code builds the message before `context` runs); the
assumption about `context` for an `anyhow::Error` whose cause chain can be walked;
`LookupLevelZeroContract root`; `KmGetOrNoneContract walks root` (the contract of `get_or_none`, as
in the other StrongBox statements; it says nothing about a panic, which is passed on); the read
returns `Ok p` with `p.bind levelStrategyOf = none`; `SecurityLevel::TRUSTED_ENVIRONMENT`
evaluates to `ok sl`; `get sl` returns `Ok tee`; `version tee` returns `i` with `i < 41`;
`STRONGBOX` evaluates to `ok sl2`; `get_or_none sl2` returns `fail x`.
Intent: the code boot_level_keys.rs:100-104 (StrongBox is asked when the TEE device is older than
KeyMaster 4.1). -/
theorem get_level_zero_key_km_and_strategy_strongbox_get_fails
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop) (hFmt : AllocFmtFormatSpec)
    (hArg : CoreFmtArgumentsFromStrNonconstSpec)
    (hCtx : ExternalsMore.AnyWalkedCtxSpec walks root KM) (hlk : LookupLevelZeroContract root)
    (hgon : KmGetOrNoneContract walks root)
    (p : Option String) (hp : readProperty boot_level_keys.PROPERTY_NAME = ok (ROk p))
    (hn : p.bind levelStrategyOf = none)
    (sl : SecurityLevel.SecurityLevel) (tee : KM) (hT : teeLevel = ok sl)
    (hg : kmGet sl = ok (ROk tee)) (i : Std.I32) (hv : kmVersion tee = ok i) (hi : i.val < 41)
    (sl2 : SecurityLevel.SecurityLevel) (hS : strongboxLevel = ok sl2) (x : Error)
    (hs : kmGetOrNone sl2 = fail x) :
    levelZero = fail x := by
  let _ := hgon
  obtain ⟨r, hlookup, rfl⟩ := hlk _ hp
  choose fstr hfstr using hArg
  choose ffmt hffmt using hFmt
  have hctx := fun s => hCtx.1 (Or.inl rfl) tee s
  have hkm41 : raw_device.KeyMintDevice.KEY_MASTER_V4_1 = 41#i32 := by
    unfold raw_device.KeyMintDevice.KEY_MASTER_V4_1; rfl
  unfold boot_level_keys.get_level_zero_key_km_and_strategy
  simp [hlookup, hn, hT, hg, hfstr, hffmt, hctx, hv, hkm41, hS, hs, hi,
    core.hint.must_use, core.result.Result.Insts.CoreOpsTry.branch]

end Keystore2Verify.BootLevelKeysMore
