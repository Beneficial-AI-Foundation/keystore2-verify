import Keystore2Verify.Specs.Defs.BootLevelKeysMore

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

/-! `get_level_zero_key_km_and_strategy` picks the KeyMint device that protects the level 0 key
and the strategy that keeps later boot stages from using it. The property
`ro.keystore.boot_level_key.strategy` fixes both when it holds one of four texts
(`levelStrategyOf`, through `LookupLevelZeroContract`); otherwise the code probes the TEE device and
then the StrongBox device by version (KeyMaster 4.1, version 41, is the first to support
`EARLY_BOOT_ONLY`). The statements read the property once (`readProperty PROPERTY_NAME = ok x`,
idealisation I3). `KeyMintDevice::version` returns for every device (`KmVersionContract`), so the
observed version `kmVersion d = ok i` exists for every device `d`, and the statements cover both
sides of each version test. A StrongBox error is stated through `KeyMintDevice::get`
(`KmGetOrNoneContract`): `HARDWARE_TYPE_UNAVAILABLE` means that there is no StrongBox device. -/

/-- boundary(system_properties::read): the statement pins the property that is read
and the outcome of the read (contract for `lookup_level_zero_km_and_strategy`); the property
store is ambient state.
conditional: if the read of the property fails, `get_level_zero_key_km_and_strategy` returns
an error whose root cause is the error of the read (`other`). In the Rust source this path returns
before any device is asked. Hypotheses: `LookupLevelZeroContract root`; the read returns
`Err pe`.
Intent: the `?` at boot_level_keys.rs:92 and the doc comment of `PROPERTY_NAME`
(boot_level_keys.rs:48-52). -/
theorem get_level_zero_key_km_and_strategy_lookup_error
    (root : anyhow.Error → ErrRoot) (hlk : LookupLevelZeroContract root) (pe : PropWatchErr)
    (hp : readProperty boot_level_keys.PROPERTY_NAME = ok (RErr pe)) :
    ∃ e', levelZero = ok (RErr e') ∧ root e' = ErrRoot.other := by
  sorry

/-- conditional: if `lookup_level_zero_km_and_strategy` fails with `x`,
`get_level_zero_key_km_and_strategy` fails with `x`. Hypothesis: that call returns `fail x`. -/
theorem get_level_zero_key_km_and_strategy_lookup_fails
    (x : Error) (hl : lookupLevel = fail x) :
    levelZero = fail x := by
  sorry

/-- boundary(system_properties::read, KeyMintDevice::get): the statement pins the property and the
outcome of its read, and the outcome of `KeyMintDevice::get` for the level; which device and which
version the Binder service manager gives is ambient state, not stated.
conditional: if the property holds one of the four accepted texts `p`, with the level `level`
and the strategy `strategy` (`levelStrategyOf p`), and `KeyMintDevice::get level` returns the
device `dev`, the result is `(dev, strategy)`. In the Rust source this path returns before any
version is probed. Hypotheses: `AllocFmtFormatSpec` and `CoreFmtArgumentsFromStrNonconstSpec` (the
code builds the message before `context` runs); the assumption about `context` for an
`anyhow::Error` whose cause chain can be walked; `LookupLevelZeroContract root`; the read returns
`Ok (Some p)`; `get level` returns `Ok dev`.
Intent: the doc comment of `PROPERTY_NAME` (boot_level_keys.rs:48-52: the property fixes the
KeyMint device and the strategy whatever the versions are). -/
theorem get_level_zero_key_km_and_strategy_from_property
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop) (hFmt : AllocFmtFormatSpec)
    (hArg : CoreFmtArgumentsFromStrNonconstSpec)
    (hCtx : ExternalsMore.AnyWalkedCtxLaw walks root KM) (hlk : LookupLevelZeroContract root)
    (p : String) (hp : readProperty boot_level_keys.PROPERTY_NAME = ok (ROk (some p)))
    (level : SecurityLevel.SecurityLevel) (strategy : boot_level_keys.DenyLaterStrategy)
    (hs : levelStrategyOf p = some (level, strategy)) (dev : KM)
    (hg : kmGet level = ok (ROk dev)) :
    levelZero = ok (ROk (dev, strategy)) := by
  sorry

/-- boundary(system_properties::read, KeyMintDevice::get): the statement pins the property and the
outcome of its read, and the outcome of `KeyMintDevice::get` for the level; which device and which
version the Binder service manager gives is ambient state, not stated.
conditional: if the property holds one of the four accepted texts `p`, with the level `level`
(`levelStrategyOf p`), and `KeyMintDevice::get level` returns an error `e` whose cause chain can be
walked, the result is an error with the context "Get KM instance failed." and the root cause of
`e`. Hypotheses: `AllocFmtFormatSpec` and `CoreFmtArgumentsFromStrNonconstSpec` (the code builds
the message before `context` runs); the assumption about `context` for an `anyhow::Error` whose
cause chain can be walked; `LookupLevelZeroContract root`; the read returns `Ok (Some p)`; `get
level` returns `Err e`, and `walks e`.
Intent: boot_level_keys.rs:48-52 (the property fixes the device: no fallback to another one) and
the `?` at boot_level_keys.rs:94. -/
theorem get_level_zero_key_km_and_strategy_from_property_get_error
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop) (hFmt : AllocFmtFormatSpec)
    (hArg : CoreFmtArgumentsFromStrNonconstSpec)
    (hCtx : ExternalsMore.AnyWalkedCtxLaw walks root KM) (hlk : LookupLevelZeroContract root)
    (p : String) (hp : readProperty boot_level_keys.PROPERTY_NAME = ok (ROk (some p)))
    (level : SecurityLevel.SecurityLevel) (strategy : boot_level_keys.DenyLaterStrategy)
    (hs : levelStrategyOf p = some (level, strategy)) (e : anyhow.Error)
    (hg : kmGet level = ok (RErr e)) (hwk : walks e) :
    ∃ e', levelZero = ok (RErr e') ∧ root e' = root e := by
  sorry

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
  sorry

/-- boundary(system_properties::read, KeyMintDevice::get): the statement pins the property and the
outcome of its read, and the outcome of `KeyMintDevice::get` for the level; which device and which
version the Binder service manager gives is ambient state, not stated.
conditional: if the property is absent or holds none of the four accepted texts, and
`KeyMintDevice::get` of the TEE level returns an error `e` whose cause chain can be walked, the
result is an error with the context "Get TEE instance failed." and the root cause of `e`.
Hypotheses: `AllocFmtFormatSpec` and `CoreFmtArgumentsFromStrNonconstSpec` (the code builds the
message before `context` runs); the assumption about `context` for an `anyhow::Error` whose cause
chain can be walked; `LookupLevelZeroContract root`; the read returns `Ok p` with
`p.bind levelStrategyOf = none`; `SecurityLevel::TRUSTED_ENVIRONMENT` evaluates to `ok sl`;
`get sl` returns `Err e`, and `walks e`.
Intent: the doc comment boot_level_keys.rs:48 (without the property the device is chosen by
probing) and the `?` at boot_level_keys.rs:99. -/
theorem get_level_zero_key_km_and_strategy_tee_get_error
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop) (hFmt : AllocFmtFormatSpec)
    (hArg : CoreFmtArgumentsFromStrNonconstSpec)
    (hCtx : ExternalsMore.AnyWalkedCtxLaw walks root KM) (hlk : LookupLevelZeroContract root)
    (p : Option String) (hp : readProperty boot_level_keys.PROPERTY_NAME = ok (ROk p))
    (hn : p.bind levelStrategyOf = none)
    (sl : SecurityLevel.SecurityLevel) (hT : teeLevel = ok sl) (e : anyhow.Error)
    (hg : kmGet sl = ok (RErr e)) (hwk : walks e) :
    ∃ e', levelZero = ok (RErr e') ∧ root e' = root e := by
  sorry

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
  sorry

/-- boundary(system_properties::read, KeyMintDevice::get): the statement pins the property and the
outcome of its read, and the outcome of `KeyMintDevice::get` for the level; which device and which
version the Binder service manager gives is ambient state, not stated.
conditional: if the property is absent or holds none of the four accepted texts, and the TEE
device `tee` has a version of at least 41 (KeyMaster 4.1), the result is `(tee, EarlyBootOnly)`.
In the Rust source the StrongBox device is not asked on this path. Hypotheses:
`AllocFmtFormatSpec` and `CoreFmtArgumentsFromStrNonconstSpec` (the code builds the message before
`context` runs); the assumption about `context` for an `anyhow::Error` whose cause chain can be
walked; `LookupLevelZeroContract root`; the read returns `Ok p` with
`p.bind levelStrategyOf = none`; `SecurityLevel::TRUSTED_ENVIRONMENT` evaluates to `ok sl`;
`get sl` returns `Ok tee`; `version tee` returns `i` with `41 ≤ i`.
Intent: the doc comment of `DenyLaterStrategy::EarlyBootOnly` (boot_level_keys.rs:43-45: only
KeyMint from 4.1 on supports it, and it is the more secure strategy). -/
theorem get_level_zero_key_km_and_strategy_tee_new_enough
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop) (hFmt : AllocFmtFormatSpec)
    (hArg : CoreFmtArgumentsFromStrNonconstSpec)
    (hCtx : ExternalsMore.AnyWalkedCtxLaw walks root KM) (hlk : LookupLevelZeroContract root)
    (p : Option String) (hp : readProperty boot_level_keys.PROPERTY_NAME = ok (ROk p))
    (hn : p.bind levelStrategyOf = none)
    (sl : SecurityLevel.SecurityLevel) (tee : KM) (hT : teeLevel = ok sl)
    (hg : kmGet sl = ok (ROk tee)) (i : Std.I32) (hv : kmVersion tee = ok i) (hi : 41 ≤ i.val) :
    levelZero = ok (ROk (tee, boot_level_keys.DenyLaterStrategy.EarlyBootOnly)) := by
  sorry

/-- boundary(system_properties::read, KeyMintDevice::get, KeyMintDevice::get_or_none): the
statement pins the property and the outcome of its read, and the outcomes of `KeyMintDevice::get`
and `get_or_none` for the levels; which devices and versions the Binder service manager gives is
ambient state, not stated.
dropped effect: the device `tee` is dropped unused, which releases its Binder handle
(`Strong<dyn IKeyMintDevice>`, raw_device.rs:51); the model does not represent the drop
(idealisation I1).
conditional: if the TEE device is older than 41 and `KeyMintDevice::get` of the StrongBox level
returns an error `e` whose cause chain can be walked and whose root cause is not
`HARDWARE_TYPE_UNAVAILABLE`, the result is an error with the context "Get Strongbox instance
failed." and the root cause of `e`. Hypotheses: `AllocFmtFormatSpec` and
`CoreFmtArgumentsFromStrNonconstSpec` (the code builds the message before `context` runs); the
assumption about `context` for an `anyhow::Error` whose cause chain can be walked, for a device
and for an optional device; `LookupLevelZeroContract root`; `KmGetOrNoneContract walks root`; the
read returns `Ok p` with `p.bind levelStrategyOf = none`; `SecurityLevel::TRUSTED_ENVIRONMENT`
evaluates to `ok sl`; `get sl` returns `Ok tee`; `version tee` returns `i` with `i < 41`;
`STRONGBOX` evaluates to `ok sl2`; `get sl2` returns `Err e`, and `walks e`.
Intent: the doc comment of `get_or_none` (raw_device.rs:82-83: only `HARDWARE_TYPE_UNAVAILABLE`
means that there is no device) and the `?` at boot_level_keys.rs:104. -/
theorem get_level_zero_key_km_and_strategy_strongbox_error
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop) (hFmt : AllocFmtFormatSpec)
    (hArg : CoreFmtArgumentsFromStrNonconstSpec)
    (hCtx : ExternalsMore.AnyWalkedCtxLaw walks root KM)
    (hCtx2 : ExternalsMore.AnyWalkedCtxLaw walks root (Option KM))
    (hlk : LookupLevelZeroContract root) (hgon : KmGetOrNoneContract walks root)
    (p : Option String) (hp : readProperty boot_level_keys.PROPERTY_NAME = ok (ROk p))
    (hn : p.bind levelStrategyOf = none)
    (sl : SecurityLevel.SecurityLevel) (tee : KM) (hT : teeLevel = ok sl)
    (hg : kmGet sl = ok (ROk tee)) (i : Std.I32) (hv : kmVersion tee = ok i) (hi : i.val < 41)
    (sl2 : SecurityLevel.SecurityLevel) (hS : strongboxLevel = ok sl2) (e : anyhow.Error)
    (hs : kmGet sl2 = ok (RErr e)) (hwk : walks e) (hhw : root e ≠ hwUnavailable) :
    ∃ e', levelZero = ok (RErr e') ∧ root e' = root e := by
  sorry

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
    (hCtx : ExternalsMore.AnyWalkedCtxLaw walks root KM) (hlk : LookupLevelZeroContract root)
    (hgon : KmGetOrNoneContract walks root)
    (p : Option String) (hp : readProperty boot_level_keys.PROPERTY_NAME = ok (ROk p))
    (hn : p.bind levelStrategyOf = none)
    (sl : SecurityLevel.SecurityLevel) (tee : KM) (hT : teeLevel = ok sl)
    (hg : kmGet sl = ok (ROk tee)) (i : Std.I32) (hv : kmVersion tee = ok i) (hi : i.val < 41)
    (sl2 : SecurityLevel.SecurityLevel) (hS : strongboxLevel = ok sl2) (x : Error)
    (hs : kmGetOrNone sl2 = fail x) :
    levelZero = fail x := by
  sorry

/-- boundary(system_properties::read, KeyMintDevice::get, KeyMintDevice::get_or_none): the
statement pins the property and the outcome of its read, and the outcomes of `KeyMintDevice::get`
and `get_or_none` for the levels; which devices and versions the Binder service manager gives is
ambient state, not stated.
conditional: if the TEE device is older than 41 and `KeyMintDevice::get` of the StrongBox level
returns an error `e` whose cause chain can be walked and whose root cause is
`HARDWARE_TYPE_UNAVAILABLE` (there is no StrongBox device), the result is `(tee, MaxUsesPerBoot)`.
Hypotheses: `AllocFmtFormatSpec` and `CoreFmtArgumentsFromStrNonconstSpec` (the code builds the
message before `context` runs); the assumption about `context` for an `anyhow::Error` whose cause
chain can be walked, for a device and for an optional device; `LookupLevelZeroContract root`;
`KmGetOrNoneContract walks root`; the read returns `Ok p` with `p.bind levelStrategyOf = none`;
`SecurityLevel::TRUSTED_ENVIRONMENT` evaluates to `ok sl`; `get sl` returns `Ok tee`; `version
tee` returns `i` with `i < 41`; `STRONGBOX` evaluates to `ok sl2`; `get sl2` returns `Err e`, and
`walks e`.
Intent: the doc comment of `get_or_none` (raw_device.rs:82-83) and the doc comment of
`DenyLaterStrategy::MaxUsesPerBoot` (boot_level_keys.rs:39-41: the less secure fallback). -/
theorem get_level_zero_key_km_and_strategy_no_strongbox
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop) (hFmt : AllocFmtFormatSpec)
    (hArg : CoreFmtArgumentsFromStrNonconstSpec)
    (hCtx : ExternalsMore.AnyWalkedCtxLaw walks root KM)
    (hCtx2 : ExternalsMore.AnyWalkedCtxLaw walks root (Option KM))
    (hlk : LookupLevelZeroContract root) (hgon : KmGetOrNoneContract walks root)
    (p : Option String) (hp : readProperty boot_level_keys.PROPERTY_NAME = ok (ROk p))
    (hn : p.bind levelStrategyOf = none)
    (sl : SecurityLevel.SecurityLevel) (tee : KM) (hT : teeLevel = ok sl)
    (hg : kmGet sl = ok (ROk tee)) (i : Std.I32) (hv : kmVersion tee = ok i) (hi : i.val < 41)
    (sl2 : SecurityLevel.SecurityLevel) (hS : strongboxLevel = ok sl2) (e : anyhow.Error)
    (hs : kmGet sl2 = ok (RErr e)) (hwk : walks e) (hhw : root e = hwUnavailable) :
    levelZero = ok (ROk (tee, boot_level_keys.DenyLaterStrategy.MaxUsesPerBoot)) := by
  sorry

/-- boundary(system_properties::read, KeyMintDevice::get, KeyMintDevice::get_or_none): the
statement pins the property and the outcome of its read, and the outcomes of `KeyMintDevice::get`
and `get_or_none` for the levels; which devices and versions the Binder service manager gives is
ambient state, not stated.
dropped effect: the device `tee` is dropped unused, which releases its Binder handle
(`Strong<dyn IKeyMintDevice>`, raw_device.rs:51); the model does not represent the drop
(idealisation I1).
conditional: if the TEE device is older than 41 and the StrongBox device `sb` has a version of
at least 41, the result is `(sb, EarlyBootOnly)`: the TEE device is dropped. Hypotheses:
`AllocFmtFormatSpec` and `CoreFmtArgumentsFromStrNonconstSpec` (the code builds the message before
`context` runs); the assumption about `context` for an `anyhow::Error` whose cause chain can be
walked, for a device and for an optional device; `LookupLevelZeroContract root`;
`KmGetOrNoneContract walks root`; the read returns `Ok p` with `p.bind levelStrategyOf = none`;
`SecurityLevel::TRUSTED_ENVIRONMENT` evaluates to `ok sl`; `get sl` returns `Ok tee`; `version
tee` returns `i` with `i < 41`; `STRONGBOX` evaluates to `ok sl2`; `get sl2` returns `Ok sb`;
`version sb` returns `j` with `41 ≤ j`.
Intent: the doc comment of `DenyLaterStrategy::EarlyBootOnly` (boot_level_keys.rs:43-45: the more
secure strategy, supported from KeyMaster 4.1 on). -/
theorem get_level_zero_key_km_and_strategy_strongbox_new_enough
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop) (hFmt : AllocFmtFormatSpec)
    (hArg : CoreFmtArgumentsFromStrNonconstSpec)
    (hCtx : ExternalsMore.AnyWalkedCtxLaw walks root KM)
    (hCtx2 : ExternalsMore.AnyWalkedCtxLaw walks root (Option KM))
    (hlk : LookupLevelZeroContract root) (hgon : KmGetOrNoneContract walks root)
    (p : Option String) (hp : readProperty boot_level_keys.PROPERTY_NAME = ok (ROk p))
    (hn : p.bind levelStrategyOf = none)
    (sl : SecurityLevel.SecurityLevel) (tee : KM) (hT : teeLevel = ok sl)
    (hg : kmGet sl = ok (ROk tee)) (i : Std.I32) (hv : kmVersion tee = ok i) (hi : i.val < 41)
    (sl2 : SecurityLevel.SecurityLevel) (hS : strongboxLevel = ok sl2) (sb : KM)
    (hs : kmGet sl2 = ok (ROk sb)) (j : Std.I32) (hv2 : kmVersion sb = ok j)
    (hj : 41 ≤ j.val) :
    levelZero = ok (ROk (sb, boot_level_keys.DenyLaterStrategy.EarlyBootOnly)) := by
  sorry

/-- boundary(system_properties::read, KeyMintDevice::get, KeyMintDevice::get_or_none): the
statement pins the property and the outcome of its read, and the outcomes of `KeyMintDevice::get`
and `get_or_none` for the levels; which devices and versions the Binder service manager gives is
ambient state, not stated.
dropped effect: the device `sb` is dropped unused, which releases its Binder handle
(`Strong<dyn IKeyMintDevice>`, raw_device.rs:51); the model does not represent the drop
(idealisation I1).
conditional: if the TEE device is older than 41 and the StrongBox device `sb` is older than 41
too, the result is `(tee, MaxUsesPerBoot)`. Hypotheses: `AllocFmtFormatSpec` and
`CoreFmtArgumentsFromStrNonconstSpec` (the code builds the message before `context` runs); the
assumption about `context` for an `anyhow::Error` whose cause chain can be walked, for a device
and for an optional device; `LookupLevelZeroContract root`; `KmGetOrNoneContract walks root`; the
read returns `Ok p` with `p.bind levelStrategyOf = none`; `SecurityLevel::TRUSTED_ENVIRONMENT`
evaluates to `ok sl`; `get sl` returns `Ok tee`; `version tee` returns `i` with `i < 41`;
`STRONGBOX` evaluates to `ok sl2`; `get sl2` returns `Ok sb`; `version sb` returns `j` with
`j < 41`.
Intent: the doc comment of `DenyLaterStrategy::MaxUsesPerBoot` (boot_level_keys.rs:39-41: the
fallback when no device supports `EARLY_BOOT_ONLY`). -/
theorem get_level_zero_key_km_and_strategy_strongbox_too_old
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop) (hFmt : AllocFmtFormatSpec)
    (hArg : CoreFmtArgumentsFromStrNonconstSpec)
    (hCtx : ExternalsMore.AnyWalkedCtxLaw walks root KM)
    (hCtx2 : ExternalsMore.AnyWalkedCtxLaw walks root (Option KM))
    (hlk : LookupLevelZeroContract root) (hgon : KmGetOrNoneContract walks root)
    (p : Option String) (hp : readProperty boot_level_keys.PROPERTY_NAME = ok (ROk p))
    (hn : p.bind levelStrategyOf = none)
    (sl : SecurityLevel.SecurityLevel) (tee : KM) (hT : teeLevel = ok sl)
    (hg : kmGet sl = ok (ROk tee)) (i : Std.I32) (hv : kmVersion tee = ok i) (hi : i.val < 41)
    (sl2 : SecurityLevel.SecurityLevel) (hS : strongboxLevel = ok sl2) (sb : KM)
    (hs : kmGet sl2 = ok (ROk sb)) (j : Std.I32) (hv2 : kmVersion sb = ok j)
    (hj : j.val < 41) :
    levelZero = ok (ROk (tee, boot_level_keys.DenyLaterStrategy.MaxUsesPerBoot)) := by
  sorry

end Keystore2Verify.BootLevelKeysMore
