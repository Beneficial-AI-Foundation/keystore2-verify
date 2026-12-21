/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.BootLevelKeysMore.DenyLaterStrategy
import Keystore2Verify.Proofs.BootLevelKeysMore.GetLevelZeroKeyKmAndStrategy

/-!
# Exported statements for `BootLevelKeysMore`

The statements of `Proofs/BootLevelKeysMore/`, restated with `recall`.
-/

namespace keystore2.boot_level_keys.DenyLaterStrategy.Insts.CoreCmpPartialEqDenyLaterStrategy
open Aeneas Aeneas.Std Result

recall eq_spec (self other : DenyLaterStrategy) :
    eq self other ⦃ (result : Bool) => result = true ↔ self = other ⦄

/-- info: 'keystore2.boot_level_keys.DenyLaterStrategy.Insts.CoreCmpPartialEqDenyLaterStrategy.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.boot_level_keys.DenyLaterStrategy.Insts.CoreCmpPartialEqDenyLaterStrategy

namespace keystore2.boot_level_keys.DenyLaterStrategy.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : DenyLaterStrategy) :
    clone self ⦃ (result : DenyLaterStrategy) => result = self ⦄

/-- info: 'keystore2.boot_level_keys.DenyLaterStrategy.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.boot_level_keys.DenyLaterStrategy.Insts.CoreCloneClone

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

recall get_level_zero_key_km_and_strategy_spec (root : anyhow.Error → ErrRoot)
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
            WithStringContext (Option raw_device.KeyMintDevice) x e ∧ root e = root x) ⦄

/-- info: 'keystore2.boot_level_keys.get_level_zero_key_km_and_strategy_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 lookup_level_zero_km_and_strategy,
 raw_device.KeyMintDevice,
 alloc.fmt.format,
 raw_device.KeyMintDevice.get,
 raw_device.KeyMintDevice.get_or_none,
 raw_device.KeyMintDevice.version,
 core.fmt.Arguments.from_str_nonconst,
 rustutils.android.system_properties.read,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.result.Result.Insts.AnyhowContext.context,
 SecurityLevel.SecurityLevel.STRONGBOX,
 SecurityLevel.SecurityLevel.TRUSTED_ENVIRONMENT] -/
#guard_msgs (whitespace := lax) in
#print axioms get_level_zero_key_km_and_strategy_spec

end keystore2.boot_level_keys

namespace Keystore2Verify.BootLevelKeysMore

section GetLevelZeroKeyKmAndStrategy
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

recall get_level_zero_key_km_and_strategy_from_property_get_fails
    (root : anyhow.Error → ErrRoot) (hlk : LookupLevelZeroContract root)
    (p : String) (hp : readProperty boot_level_keys.PROPERTY_NAME = ok (ROk (some p)))
    (level : SecurityLevel.SecurityLevel) (strategy : boot_level_keys.DenyLaterStrategy)
    (hs : levelStrategyOf p = some (level, strategy)) (x : Error) (hg : kmGet level = fail x) :
    levelZero = fail x

/-- info: 'Keystore2Verify.BootLevelKeysMore.get_level_zero_key_km_and_strategy_from_property_get_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 boot_level_keys.lookup_level_zero_km_and_strategy,
 raw_device.KeyMintDevice,
 alloc.fmt.format,
 raw_device.KeyMintDevice.get,
 raw_device.KeyMintDevice.get_or_none,
 raw_device.KeyMintDevice.version,
 core.fmt.Arguments.from_str_nonconst,
 rustutils.android.system_properties.read,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.result.Result.Insts.AnyhowContext.context,
 SecurityLevel.SecurityLevel.STRONGBOX,
 SecurityLevel.SecurityLevel.TRUSTED_ENVIRONMENT] -/
#guard_msgs (whitespace := lax) in
#print axioms get_level_zero_key_km_and_strategy_from_property_get_fails

recall get_level_zero_key_km_and_strategy_tee_get_fails
    (root : anyhow.Error → ErrRoot) (hlk : LookupLevelZeroContract root)
    (p : Option String) (hp : readProperty boot_level_keys.PROPERTY_NAME = ok (ROk p))
    (hn : p.bind levelStrategyOf = none)
    (sl : SecurityLevel.SecurityLevel) (x : Error) (hT : teeLevel = ok sl)
    (hg : kmGet sl = fail x) :
    levelZero = fail x

/-- info: 'Keystore2Verify.BootLevelKeysMore.get_level_zero_key_km_and_strategy_tee_get_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 boot_level_keys.lookup_level_zero_km_and_strategy,
 raw_device.KeyMintDevice,
 alloc.fmt.format,
 raw_device.KeyMintDevice.get,
 raw_device.KeyMintDevice.get_or_none,
 raw_device.KeyMintDevice.version,
 core.fmt.Arguments.from_str_nonconst,
 rustutils.android.system_properties.read,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.result.Result.Insts.AnyhowContext.context,
 SecurityLevel.SecurityLevel.STRONGBOX,
 SecurityLevel.SecurityLevel.TRUSTED_ENVIRONMENT] -/
#guard_msgs (whitespace := lax) in
#print axioms get_level_zero_key_km_and_strategy_tee_get_fails

recall get_level_zero_key_km_and_strategy_strongbox_get_fails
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
    levelZero = fail x

/-- info: 'Keystore2Verify.BootLevelKeysMore.get_level_zero_key_km_and_strategy_strongbox_get_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 boot_level_keys.lookup_level_zero_km_and_strategy,
 raw_device.KeyMintDevice,
 alloc.fmt.format,
 raw_device.KeyMintDevice.get,
 raw_device.KeyMintDevice.get_or_none,
 raw_device.KeyMintDevice.version,
 core.fmt.Arguments.from_str_nonconst,
 rustutils.android.system_properties.read,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.result.Result.Insts.AnyhowContext.context,
 SecurityLevel.SecurityLevel.STRONGBOX,
 SecurityLevel.SecurityLevel.TRUSTED_ENVIRONMENT] -/
#guard_msgs (whitespace := lax) in
#print axioms get_level_zero_key_km_and_strategy_strongbox_get_fails

end GetLevelZeroKeyKmAndStrategy

end Keystore2Verify.BootLevelKeysMore
